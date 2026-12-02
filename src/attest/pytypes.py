"""The supported Python value types, their Lean counterparts, and value generation.

Supported: ints, bools, Unicode scalar strings, lists, tuples, ordered dictionaries, and frozen records.
"""

from __future__ import annotations

import ast
import itertools
import math
import random
from dataclasses import dataclass, fields as record_fields, is_dataclass
from typing import Any, Callable, Iterator


class UnsupportedType(Exception):
    pass


@dataclass(frozen=True)
class PyType:
    kind: str  # "int" | "bool" | "str" | "list" | "tuple" | "dict" | "record"
    args: tuple["PyType", ...] = ()
    name: str = ""
    fields: tuple[str, ...] = ()

    def __str__(self) -> str:
        if self.kind in ("int", "bool", "str"):
            return self.kind
        if self.kind == "list":
            return f"list[{self.args[0]}]"
        if self.kind == "record":
            return self.name
        return f"{self.kind}[{', '.join(map(str, self.args))}]"

    def annotation(self) -> str:
        """A self-contained signature wire type, independent of the caller's Python module."""
        if self.kind == "record":
            fields = ", ".join(f"({name!r}, {t.annotation()})" for name, t in zip(self.fields, self.args))
            return f"AttestRecord[{self.name!r}, {fields}]"
        if not self.args:
            return self.kind
        return f"{self.kind}[{', '.join(t.annotation() for t in self.args)}]"

    @property
    def contains_dict(self) -> bool:
        return self.has_kind("dict")

    @property
    def contains_record(self) -> bool:
        return self.has_kind("record")

    def has_kind(self, kind: str) -> bool:
        return self.kind == kind or any(t.has_kind(kind) for t in self.args)

    @property
    def needs_product_codec(self) -> bool:
        return ((self.kind in ("tuple", "record") and len(self.args) != 2)
                or any(t.needs_product_codec for t in self.args))

    def lean(self) -> str:
        if self.kind == "int":
            return "Int"
        if self.kind == "bool":
            return "Bool"
        if self.kind == "str":
            return "String"
        if self.kind == "list":
            inner = self.args[0].lean()
            return f"List {inner}" if " " not in inner else f"List ({inner})"
        parts = [a.lean() for a in self.args]
        if self.kind == "record" and len(parts) == 1:
            return parts[0]
        product = "(" + " × ".join(parts) + ")"
        return f"List {product}" if self.kind == "dict" else product


INT = PyType("int")
BOOL = PyType("bool")
STR = PyType("str")


def parse_type(src: str | ast.expr, aliases: dict[str, PyType] | None = None) -> PyType:
    node = ast.parse(src, mode="eval").body if isinstance(src, str) else src
    if isinstance(node, ast.Name):
        if node.id == "int":
            return INT
        if node.id == "bool":
            return BOOL
        if node.id == "str":
            return STR
        if aliases and node.id in aliases:
            return aliases[node.id]
        raise UnsupportedType(f"type `{node.id}` is outside the supported subset")
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        head = node.value.id.lower()
        sl = node.slice
        elts = sl.elts if isinstance(sl, ast.Tuple) else [sl]
        if head in ("list",) and len(elts) == 1:
            return PyType("list", (parse_type(elts[0], aliases),))
        if head == "tuple" and len(elts) >= 2 and not any(isinstance(e, ast.Constant) for e in elts):
            return PyType("tuple", tuple(parse_type(e, aliases) for e in elts))
        if head == "dict" and len(elts) == 2:
            key, value = (parse_type(e, aliases) for e in elts)
            if key not in (INT, STR, BOOL) or value not in (INT, STR, BOOL):
                raise UnsupportedType("dictionary keys and values must be int, bool, or str")
            return PyType("dict", (key, value))
        if node.value.id == "AttestRecord" and len(elts) >= 2:
            name = _identifier(elts[0])
            fields, values = [], []
            for field in elts[1:]:
                if not isinstance(field, ast.Tuple) or len(field.elts) != 2:
                    raise UnsupportedType("a record field needs a name and type")
                fields.append(_identifier(field.elts[0]))
                values.append(parse_type(field.elts[1], aliases))
            if len(set(fields)) != len(fields):
                raise UnsupportedType("record fields must have unique names")
            return PyType("record", tuple(values), name, tuple(fields))
    raise UnsupportedType(f"type `{ast.unparse(node)}` is outside the supported subset")


def _identifier(node: ast.expr) -> str:
    if isinstance(node, ast.Constant) and isinstance(node.value, str) and node.value.isidentifier():
        return node.value
    raise UnsupportedType("record and field names must be Python identifiers")

# --------------------------------------------------------------------------- conversion

def to_python(t: PyType, v: Any, record_factory: Callable[[PyType, tuple], Any] | None = None) -> Any:
    """JSON value -> Python value of type t."""
    if t.kind == "int":
        if isinstance(v, bool) or not isinstance(v, int):
            raise ValueError(f"expected int, got {v!r}")
        return v
    if t.kind == "bool":
        if not isinstance(v, bool):
            raise ValueError(f"expected bool, got {v!r}")
        return v
    if t.kind == "str":
        if not isinstance(v, str) or has_surrogate(v):
            raise ValueError("expected a string of Unicode scalar values")
        return v
    if t.kind == "list":
        if not isinstance(v, list):
            raise ValueError("expected a list")
        return [to_python(t.args[0], x, record_factory) for x in v]
    if t.kind == "dict":
        if not isinstance(v, list):
            raise ValueError("expected an ordered array of dictionary pairs")
        mapping = {}
        for pair in v:
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError("expected a dictionary pair [key, value]")
            key = to_python(t.args[0], pair[0])
            if key in mapping:
                raise ValueError("dictionary wire values must have unique keys")
            mapping[key] = to_python(t.args[1], pair[1])
        return mapping
    if not isinstance(v, list):
        raise ValueError(f"expected a field array for {t.name}" if t.kind == "record" else "expected a tuple array")
    items = tuple(to_python(a, x, record_factory) for a, x in zip(t.args, v, strict=True))
    return record_factory(t, items) if t.kind == "record" and record_factory is not None else items


def to_json(v: Any) -> Any:
    if not isinstance(v, type) and is_dataclass(v):
        return [to_json(getattr(v, field.name)) for field in record_fields(v)]
    if isinstance(v, dict):
        return [[to_json(key), to_json(value)] for key, value in v.items()]
    if isinstance(v, tuple):
        return [to_json(x) for x in v]
    if isinstance(v, list):
        return [to_json(x) for x in v]
    return v


def to_lean_json(t: PyType, v: Any) -> Any:
    """Encode flat Python tuple arrays as Lean's right-nested products."""
    if t.kind == "list":
        return [to_lean_json(t.args[0], item) for item in v]
    if t.kind not in ("tuple", "record"):
        return v
    items = [to_lean_json(item_type, item) for item_type, item in zip(t.args, v, strict=True)]
    pair = items[-1]
    for item in reversed(items[:-1]):
        pair = [item, pair]
    return pair


def from_lean_json(t: PyType, v: Any) -> Any:
    """Decode Lean's products into the tuple arrays used by Python runners and reports."""
    if t.kind == "list":
        return [from_lean_json(t.args[0], item) for item in v]
    if t.kind not in ("tuple", "record"):
        return v
    items = []
    for item_type in t.args[:-1]:
        item, v = v
        items.append(from_lean_json(item_type, item))
    items.append(from_lean_json(t.args[-1], v))
    return items


def show(v: Any) -> str:
    """Python-style rendering of a JSON value for reports."""
    if isinstance(v, bool):
        return "True" if v else "False"
    if isinstance(v, list):
        return "[" + ", ".join(show(x) for x in v) + "]"
    return repr(v)


def show_args(fn: str, args: list[Any], types: list[PyType] | None = None) -> str:
    parts = []
    for i, a in enumerate(args):
        if types and types[i].kind == "record" and isinstance(a, list) and len(a) == len(types[i].fields):
            parts.append(types[i].name + "(" + ", ".join(f"{n}={show(v)}" for n, v in zip(types[i].fields, a)) + ")")
        elif types and types[i].contains_dict:
            try:
                parts.append(repr(to_python(types[i], a)))
            except (TypeError, ValueError):
                parts.append(show(a))
        elif types and types[i].kind == "tuple":
            parts.append("(" + ", ".join(show(x) for x in a) + ")")
        elif types and types[i].kind == "list" and types[i].args[0].kind == "tuple":
            parts.append("[" + ", ".join("(" + ", ".join(show(y) for y in x) + ")" for x in a) + "]")
        else:
            parts.append(show(a))
    return f"{fn}({', '.join(parts)})"


# --------------------------------------------------------------------------- generation

STRING_ALPHABET = "abé😀"


def has_surrogate(value: str) -> bool:
    return any(0xD800 <= ord(ch) <= 0xDFFF for ch in value)

@dataclass
class Domain:
    int_lo: int = -4
    int_hi: int = 4
    max_len: int = 4
    elem_lo: int = -3   # ints inside lists and tuples
    elem_hi: int = 3

    def describe(self, types: list[PyType]) -> str:
        bits = [f"ints in [{self.int_lo}, {self.int_hi}]"]
        if any(t.has_kind("list") or t.has_kind("tuple") or t.contains_dict or t.contains_record for t in types):
            bits.append(f"elements in [{self.elem_lo}, {self.elem_hi}]")
        if any(t.has_kind("list") for t in types):
            bits.append(f"lists of length ≤ {self.max_len}")
        if any(t.has_kind("str") for t in types):
            bits.append(f"strings over {STRING_ALPHABET!r} of length ≤ {self.max_len}")
        if any(t.contains_dict for t in types):
            bits.append(f"ordered dictionaries with ≤ {self.max_len} entries")
        return ", ".join(bits)


def enumerate_values(t: PyType, d: Domain, nested: bool = False) -> Iterator[Any]:
    if t.kind == "int":
        yield from (range(d.elem_lo, d.elem_hi + 1) if nested else range(d.int_lo, d.int_hi + 1))
    elif t.kind == "bool":
        yield from (False, True)
    elif t.kind == "str":
        for n in range(d.max_len + 1):
            for chars in itertools.product(STRING_ALPHABET, repeat=n):
                yield "".join(chars)
    elif t.kind == "list":
        elems = list(enumerate_values(t.args[0], d, True))
        for n in range(d.max_len + 1):
            for combo in itertools.product(elems, repeat=n):
                yield list(combo)
    elif t.kind == "dict":
        keys, values = (list(enumerate_values(a, d, True)) for a in t.args)
        for n in range(min(d.max_len, len(keys)) + 1):
            for order in itertools.permutations(keys, n):
                for entries in itertools.product(values, repeat=n):
                    yield dict(zip(order, entries))
    else:
        for combo in itertools.product(*(list(enumerate_values(a, d, True)) for a in t.args)):
            yield tuple(combo)


def exhaustive(types: list[PyType], d: Domain, cap: int = 60000) -> tuple[list[list[Any]], bool]:
    """All argument tuples over the finite domain. Returns (cases, complete)."""
    pools = [itertools.islice(enumerate_values(t, d), cap) for t in types]
    out: list[list[Any]] = []
    for combo in itertools.product(*[list(p) for p in pools]):
        out.append([to_json(v) for v in combo])
        if len(out) >= cap:
            return out, False
    return out, True


def count_values(t: PyType, d: Domain, nested: bool = False) -> int:
    if t.kind == "int":
        return (d.elem_hi - d.elem_lo + 1) if nested else (d.int_hi - d.int_lo + 1)
    if t.kind == "bool":
        return 2
    if t.kind == "str":
        return sum(len(STRING_ALPHABET) ** n for n in range(d.max_len + 1))
    if t.kind == "list":
        e = count_values(t.args[0], d, True)
        return sum(e ** n for n in range(d.max_len + 1))
    if t.kind == "dict":
        keys, values = (count_values(a, d, True) for a in t.args)
        return sum(math.perm(keys, n) * values ** n for n in range(min(d.max_len, keys) + 1))
    total = 1
    for a in t.args:
        total *= count_values(a, d, True)
    return total


def domain_size(types: list[PyType], d: Domain) -> int:
    total = 1
    for t in types:
        total *= count_values(t, d)
    return total


def fit_domain(types: list[PyType], d: Domain, cap: int) -> Domain:
    """Shrink list lengths (then element ranges) until exhaustive enumeration fits under `cap`."""
    from dataclasses import replace
    while domain_size(types, d) > cap and d.max_len > 3:
        d = replace(d, max_len=d.max_len - 1)
    while domain_size(types, d) > cap and d.elem_hi - d.elem_lo > 3:
        d = replace(d, elem_lo=d.elem_lo + 1) if (d.elem_hi - d.elem_lo) % 2 else replace(d, elem_hi=d.elem_hi - 1)
    while domain_size(types, d) > cap and d.max_len > 1:
        d = replace(d, max_len=d.max_len - 1)
    while domain_size(types, d) > cap and d.int_hi - d.int_lo > 2:
        d = replace(d, int_lo=d.int_lo + 1, int_hi=d.int_hi - 1)
    return d


EDGE_INTS = [0, 1, -1, 2, -2, 3, 7, -7, 10, -10, 100, -100, 2**31 - 1, -(2**31), 2**63, -(2**63) - 1]


def random_value(t: PyType, rng: random.Random, size: int, max_abs: int = 10**6) -> Any:
    if t.kind == "int":
        r = rng.random()
        if r < 0.25:
            return rng.choice([e for e in EDGE_INTS if abs(e) <= max(max_abs, 10)] or [0])
        if r < 0.75:
            return rng.randint(-size, size)
        return rng.randint(-max_abs, max_abs)
    if t.kind == "bool":
        return rng.random() < 0.5
    if t.kind == "str":
        return "".join(rng.choices(STRING_ALPHABET, k=rng.randint(0, max(0, size))))
    if t.kind == "dict":
        return {random_value(t.args[0], rng, size, max_abs): random_value(t.args[1], rng, size, max_abs)
                for _ in range(rng.randint(0, max(0, size)))}
    if t.kind == "list":
        n = rng.randint(0, max(0, size))
        xs = [random_value(t.args[0], rng, size, max_abs) for _ in range(n)]
        mode = rng.random()
        # Structured lists: many contracts require sorted or distinct inputs.
        if t.args[0].kind == "int" and mode < 0.35:
            xs.sort()
        elif t.args[0].kind == "int" and mode < 0.45:
            xs = sorted(set(xs))
        elif t.args[0].kind == "tuple" and mode < 0.5:
            xs.sort()
        return xs
    vals = [random_value(a, rng, size, max_abs) for a in t.args]
    if len(vals) == 2 and all(a.kind == "int" for a in t.args) and rng.random() < 0.7:
        a, b = vals
        if a == b:
            b = a + rng.randint(1, 3)
        vals = [min(a, b), max(a, b)]  # range-like pairs
    return tuple(vals)


def random_cases(types: list[PyType], n: int, seed: int, max_abs: int = 10**6) -> list[list[Any]]:
    rng = random.Random(seed)
    out = []
    for i in range(n):
        size = 2 + (i * 30) // max(1, n)
        out.append([to_json(random_value(t, rng, size, max_abs)) for t in types])
    return out


def shrink_candidates(t: PyType, v: Any) -> Iterator[Any]:
    """Smaller variants of a JSON value, simplest first."""
    if t.kind == "int":
        if v != 0:
            yield 0
            if abs(v) > 1:
                yield v // 2 if v > 0 else -((-v) // 2)
                yield v - 1 if v > 0 else v + 1
    elif t.kind == "bool":
        if v:
            yield False
    elif t.kind == "str":
        for i in range(len(v)):
            yield v[:i] + v[i + 1:]
    elif t.kind == "list":
        for i in range(len(v)):
            yield v[:i] + v[i + 1:]
        for i in range(len(v)):
            for s in shrink_candidates(t.args[0], v[i]):
                yield v[:i] + [s] + v[i + 1:]
    elif t.kind == "dict":
        for i, (key, value) in enumerate(v):
            yield v[:i] + v[i + 1:]
            for s in shrink_candidates(t.args[1], value):
                yield v[:i] + [[key, s]] + v[i + 1:]
    else:
        for i in range(len(v)):
            for s in shrink_candidates(t.args[i], v[i]):
                yield v[:i] + [s] + v[i + 1:]


def nearby_values(t: PyType, v: Any, rng: random.Random) -> Iterator[Any]:
    """Try small edits and a few seeded alternatives to a value in its JSON representation."""
    if t.kind == "int":
        yield v - 1
        yield v + 1
    elif t.kind == "bool":
        yield not v
    elif t.kind == "list" and v:
        yield v[::-1]
        yield v + v[:1]
    yield from itertools.islice(shrink_candidates(t, v), 4)
    for _ in range(3):
        yield to_json(random_value(t, rng, 3, max_abs=20))
