"""py2lean: a deterministic translator from a Python subset to Lean 4 models.

The model of `f(params) -> T` is a Lean `Except` computation. Most models use
the historical `PyError` type. Dictionaries that need `KeyError` use error names.
Python exceptions the subset can raise (IndexError, ZeroDivisionError, ValueError)
become `.error`. Loops become tail-recursive helpers defined with
`partial_fixpoint`, so no termination proof is needed to *define* the model;
total-correctness proofs establish termination themselves.

Supported (v0.2):
  parameters/returns: int, bool, str (Unicode scalar values), list[T], tuple[...] (nested)
  statements: assignment (incl. tuple unpacking, annotated), augmented assignment,
    if/elif/else, return, while, for over range(...) or over a list, break, continue,
    pass, raise ValueError(...), list.append on local lists, docstrings
  expressions: int/bool literals, + - * (ints), // and % (Python floor semantics),
    unary -, not, and/or (bools), comparisons (chained), conditional expressions,
    len, abs, min/max (2 args), sum, xs[i] (Python indexing incl. negative), tuple
    indexing, tuple and list literals, list concatenation, `in` on lists, calls
    to typed module functions, direct recursion in functions without loops,
    string literals, concatenation, comparisons, length, indexing and stepped slices.
    Dictionaries with scalar keys and values, including ordered iteration, equality, and writes
    to local dictionaries that cannot be aliased.
    Simple frozen dataclasses as named fields of Lean products.
    List comprehensions preserve short-circuit filters and propagate Python errors.
    Stable sorted() on supported lists, with a Boolean reverse literal or an integer tuple field key.
    Python's recursion-depth limit is checked by CPython, not modeled in Lean.
Anything else is rejected with its line number.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass, field
from symtable import symtable

from ..pytypes import BOOL, INT, STR, PyType, UnsupportedType, has_surrogate, parse_type
from ..pysource import record_types
from ..records import NAMED_ERRORS_HEADER, LeanModel, Signature, Snapshot
from ..lean.gate import lean_ident

VERSION = "0.2"

# Included only in models that use stepped slicing so existing models and proof recordings stay valid.
STEPPED_SLICE = """def attestSteppedSlice {α : Type} (xs : List α) (start stop : Option Int)
    (step : Int) : Except PyError (List α) :=
  if step = 0 then .error .valueError else
    let n : Int := xs.length
    let backwards := step < 0
    let low : Int := if backwards then -1 else 0
    let high : Int := if backwards then n - 1 else n
    let bound := fun i : Int => min high (max low (if i < 0 then n + i else i))
    let first := (start.map bound).getD (if backwards then high else low)
    let last := (stop.map bound).getD (if backwards then low else high)
    let offset := if backwards then n - 1 - first else first
    let length := if backwards then first - last else last - first
    let ordered := if backwards then xs.reverse else xs
    let window := (ordered.drop offset.toNat).take length.toNat
    .ok ((window.zipIdx.filter (fun p => p.2 % step.natAbs == 0)).map Prod.fst)"""

DICT_INSERT = """def attestDictInsert {κ ν : Type} [BEq κ] (key : κ) (value : ν) :
    List (κ × ν) → List (κ × ν)
  | [] => [(key, value)]
  | (k, v) :: rest =>
    if k == key then (k, value) :: rest else (k, v) :: attestDictInsert key value rest"""

# Inputs and dictionary literals have unique keys. Pair membership therefore compares the mappings.
DICT_EQUAL = """def attestDictEqual {κ ν : Type} [BEq κ] [BEq ν] (a b : List (κ × ν)) : Bool :=
  a.length == b.length && a.all (fun entry => b.contains entry)"""

RANGE_COMPREHENSION = """def attestRangeFilterMap {α ε : Type} (f : Int → Except ε (Option α)) (step : Int) :
    Nat → Int → List α → Except ε (List α)
  | 0, _, acc => .ok acc.reverse
  | n + 1, i, acc =>
    match f i with
    | .error err => .error err
    | .ok none => attestRangeFilterMap f step n (i + step) acc
    | .ok (some x) => attestRangeFilterMap f step n (i + step) (x :: acc)

def attestRangeComprehension {α ε : Type} (zeroError : ε) (start stop step : Int)
    (f : Int → Except ε (Option α)) : Except ε (List α) :=
  if step = 0 then .error zeroError else
    let distance := (if step > 0 then stop - start else start - stop).toNat
    let stride := step.natAbs
    let count := (distance + stride - 1) / stride
    attestRangeFilterMap f step count start []"""

NAMED_ERRORS = '''def attestModelSat {α : Type} (outcome : Except String α) (p : α → Bool) : Bool :=
  match outcome with
  | .ok value => p value
  | .error _ => false

def attestDictGet {κ ν : Type} [BEq κ] (d : List (κ × ν)) (key : κ) : Except String ν :=
  match d.find? (fun entry => entry.1 == key) with
  | some entry => .ok entry.2
  | none => .error "KeyError"'''

ERROR_NAMES = {"indexError": "IndexError", "zeroDivisionError": "ZeroDivisionError", "valueError": "ValueError",
               "assertionError": "AssertionError", "keyError": "KeyError"}


class Unsupported(Exception):
    pass


class _NeedsNamedErrors(Exception):
    pass


def _bad(node: ast.AST, what: str) -> Unsupported:
    line = getattr(node, "lineno", "?")
    return Unsupported(f"line {line}: {what}")


def ind(text: str, n: int = 2) -> str:
    pad = " " * n
    return "\n".join(pad + l if l.strip() else l for l in text.splitlines())


@dataclass
class Binding:
    """A fallible computation to bind before the expression that uses it."""
    var: str
    expr: str  # Lean term of type Except error_type T
    recursive: bool = False


@dataclass
class Ctx:
    env: dict[str, PyType]
    params: set[str]
    mode: str  # "fun" or "loop"
    ret: PyType
    # loop context: builders produce the recursive call (continue / end of body) and the exit (break)
    loop_call_builder: object = None
    loop_exit_builder: object = None
    fresh: set = field(default_factory=set)  # locally constructed containers

    def child(self, **kw) -> "Ctx":
        d = dict(self.__dict__)
        d["env"] = dict(self.env)
        d["fresh"] = set(self.fresh)
        d.update(kw)
        return Ctx(**d)


class Translator:
    def __init__(self, fn: ast.FunctionDef, sig: Signature, functions: dict | None = None, counter: list | None = None,
                 name: str = "model", named_errors: bool = False, records: dict[str, PyType] | None = None,
                 range_shadowed: bool = False, sorted_shadowed: bool = False,
                 function_keys: dict[str, str] | None = None, function_key: str | None = None):
        self.fn = fn
        self.sig = sig
        self.helpers: list[str] = []
        self._counter = counter if counter is not None else [0]
        self.functions = functions or {}
        self.function_keys = function_keys or {}
        self.function_key = function_key or fn.name
        self.records = records or {}
        self.called: set[str] = set()
        self.name = name
        self.named_errors = named_errors
        self.error_type = "String" if named_errors else "PyError"
        self.ret = parse_type(sig.returns)
        self.used_names: set[str] = set()
        self.local_names = set(self.assigned_in(fn.body)) | {p.name for p in sig.params}
        self.recursive_name: str | None = None
        self.uses_stepped_slice = False
        self.uses_dict_insert = False
        self.uses_dict_equal = False
        self.uses_range_comprehension = False
        self.range_shadowed = range_shadowed
        self.sorted_shadowed = sorted_shadowed
        self.checked_container_writes: set[tuple[str, str]] = set()

    def fresh(self, base: str) -> str:
        self._counter[0] += 1
        return f"{base}_{self._counter[0]}"

    def call_name(self, callee: ast.expr, ctx: Ctx) -> str:
        if isinstance(callee, ast.Name):
            return callee.id
        if self.function_keys and isinstance(callee, ast.Attribute):
            root = callee.value
            while isinstance(root, ast.Attribute):
                root = root.value
            if isinstance(root, ast.Name) and root.id not in self.local_names and root.id not in ctx.env:
                name = ast.unparse(callee)
                if name in self.functions:
                    return name
        return ""

    # ------------------------------------------------------------------ types

    def type_of(self, e: ast.expr, ctx: Ctx) -> PyType:
        if isinstance(e, ast.Constant):
            if isinstance(e.value, bool):
                return BOOL
            if isinstance(e.value, int):
                return INT
            if isinstance(e.value, str):
                return STR
            raise _bad(e, f"constant {e.value!r} is outside the supported subset")
        if isinstance(e, ast.Name):
            if e.id not in ctx.env:
                raise _bad(e, f"`{e.id}` is not defined on every path (or is a global)")
            return ctx.env[e.id]
        if isinstance(e, ast.BinOp):
            lt = self.type_of(e.left, ctx)
            if isinstance(e.op, ast.Add) and lt.kind in ("list", "str"):
                return lt
            return INT
        if isinstance(e, ast.UnaryOp):
            return BOOL if isinstance(e.op, ast.Not) else INT
        if isinstance(e, (ast.Compare, ast.BoolOp)):
            return BOOL
        if isinstance(e, ast.IfExp):
            return self.type_of(e.body, ctx)
        if isinstance(e, ast.Dict):
            if not e.keys or e.keys[0] is None:
                raise _bad(e, "an empty dictionary needs a type annotation and unpacking is unsupported")
            key, value = self.type_of(e.keys[0], ctx), self.type_of(e.values[0], ctx)
            if key not in (INT, STR, BOOL) or value not in (INT, STR, BOOL):
                raise _bad(e, "dictionary keys and values must be int, bool, or str")
            return PyType("dict", (key, value))
        call = self.call_name(e.func, ctx) if isinstance(e, ast.Call) else ""
        if isinstance(e, ast.Call) and not call and isinstance(e.func, ast.Attribute) and e.func.attr == "get":
            t = self.type_of(e.func.value, ctx)
            if t.kind == "dict":
                return t.args[1]
        if call:
            n = call
            if n in self.records:
                return self.records[n]
            if n in self.functions:
                return parse_type(self.functions[n][1].returns)
            if n in ("len", "abs", "sum"):
                return INT
            if n in ("min", "max"):
                return self.type_of(e.args[0], ctx)
            if n == "list" and len(e.args) == 1:
                return PyType("list", (self.iterable(e.args[0], ctx, [])[1],))
            if n in ("sorted", "reversed") and len(e.args) == 1:
                return self.type_of(e.args[0], ctx)
        if isinstance(e, ast.Attribute):
            t = self.type_of(e.value, ctx)
            if t.kind == "record" and e.attr in t.fields:
                return t.args[t.fields.index(e.attr)]
        if isinstance(e, ast.Subscript):
            bt = self.type_of(e.value, ctx)
            if bt.kind == "dict":
                return bt.args[1]
            if bt == STR:
                return STR
            if bt.kind == "list":
                if isinstance(e.slice, ast.Slice):
                    return bt
                return bt.args[0]
            if bt.kind == "tuple" and isinstance(e.slice, ast.Constant) and isinstance(e.slice.value, int):
                return bt.args[e.slice.value]
        if isinstance(e, ast.Tuple):
            return PyType("tuple", tuple(self.type_of(x, ctx) for x in e.elts))
        if isinstance(e, ast.ListComp):
            inner = self.comp_ctx(e, ctx)
            return PyType("list", (self.type_of(e.elt, inner),))
        if isinstance(e, ast.List):
            if not e.elts:
                raise _bad(e, "an empty list needs a type annotation (e.g. `out: list[int] = []`)")
            return PyType("list", (self.type_of(e.elts[0], ctx),))
        raise _bad(e, f"expression `{ast.unparse(e)}` is outside the supported subset")

    # ------------------------------------------------------------------ expressions

    def val(self, e: ast.expr, ctx: Ctx, binds: list[Binding], expected: PyType | None = None) -> str:
        """Lean term for the value of `e`; fallible parts are appended to `binds`."""
        if isinstance(e, ast.Constant):
            if isinstance(e.value, bool):
                return "true" if e.value else "false"
            if isinstance(e.value, int):
                return f"({e.value} : Int)" if e.value >= 0 else f"(({e.value}) : Int)"
            if isinstance(e.value, str):
                if has_surrogate(e.value):
                    raise _bad(e, "strings containing Unicode surrogate code points are not supported")
                chars = ", ".join(f"Char.ofNat {ord(ch)}" for ch in e.value)
                return f"(String.ofList [{chars}])" if chars else '""'
            raise _bad(e, f"constant {e.value!r} is outside the supported subset")
        if isinstance(e, ast.Name):
            self.type_of(e, ctx)
            return lean_ident(e.id)
        if isinstance(e, ast.BinOp):
            lt = self.type_of(e.left, ctx)
            rt = self.type_of(e.right, ctx)
            if isinstance(e.op, ast.Add) and lt.kind == rt.kind and lt.kind in ("list", "str"):
                return f"({self.val(e.left, ctx, binds)} ++ {self.val(e.right, ctx, binds)})"
            if lt != INT or rt != INT:
                raise _bad(e, f"operator on {lt} and {rt} is outside the supported subset")
            a = self.val(e.left, ctx, binds)
            if isinstance(e.op, (ast.FloorDiv, ast.Mod)):
                lit = e.right.value if isinstance(e.right, ast.Constant) and isinstance(e.right.value, int) \
                    and not isinstance(e.right.value, bool) else None
                if lit is not None and lit != 0:
                    fn = "Int.fdiv" if isinstance(e.op, ast.FloorDiv) else "Int.fmod"
                    return f"({fn} {a} {self.val(e.right, ctx, binds)})"
                b = self.val(e.right, ctx, binds)
                v = self.fresh("q")
                fn = "py_floordiv" if isinstance(e.op, ast.FloorDiv) else "py_mod"
                binds.append(Binding(v, self.library_effect(f"{fn} {a} {b}")))
                return v
            b = self.val(e.right, ctx, binds)
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(e.op))
            if op is None:
                raise _bad(e, f"operator `{ast.unparse(e)}` is outside the supported subset (true division and powers are not supported)")
            return f"({a} {op} {b})"
        if isinstance(e, ast.UnaryOp):
            if isinstance(e.op, ast.Not):
                if self.type_of(e.operand, ctx) == BOOL:
                    return f"(!{self.val(e.operand, ctx, binds)})"
                return f"(decide (¬ {self.prop(e.operand, ctx, binds)}))"
            if isinstance(e.op, ast.USub):
                if isinstance(e.operand, ast.Constant) and isinstance(e.operand.value, int):
                    return f"((-{e.operand.value}) : Int)"
                return f"(-{self.val(e.operand, ctx, binds)})"
            if isinstance(e.op, ast.UAdd):
                return self.val(e.operand, ctx, binds)
            raise _bad(e, "bitwise operators are outside the supported subset")
        if isinstance(e, (ast.Compare, ast.BoolOp)):
            if isinstance(e, ast.BoolOp) and any(self.type_of(v, ctx) != BOOL for v in e.values):
                raise _bad(e, "and/or as a value requires Bool operands")
            return f"(decide {self.prop(e, ctx, binds)})"
        if isinstance(e, ast.IfExp):
            c = self.prop(e.test, ctx, binds)
            b1, b2 = [], []
            x = self.val(e.body, ctx, b1)
            y = self.val(e.orelse, ctx, b2)
            if b1 or b2:
                raise _bad(e, "an operation that can raise inside a conditional expression is not supported yet")
            return f"(if {c} then {x} else {y})"
        if isinstance(e, ast.Call):
            return self.call(e, ctx, binds)
        if isinstance(e, ast.Attribute):
            t = self.type_of(e.value, ctx)
            if t.kind != "record" or e.attr not in t.fields:
                raise _bad(e, "attribute access requires a declared field of a frozen dataclass")
            k = t.fields.index(e.attr)
            path = ".2" * k + (".1" if k < len(t.fields) - 1 else "")
            return f"({self.val(e.value, ctx, binds)}){path}"
        if isinstance(e, ast.Dict):
            return self.dict_literal(e, ctx, binds, expected)
        if isinstance(e, ast.Subscript):
            bt = self.type_of(e.value, ctx)
            base = self.val(e.value, ctx, binds)
            if bt.kind == "dict":
                if isinstance(e.slice, ast.Slice) or self.type_of(e.slice, ctx) != bt.args[0]:
                    raise _bad(e, "dictionary subscript must match the declared key type")
                if not self.named_errors:
                    raise _NeedsNamedErrors
                key = self.val(e.slice, ctx, binds)
                result = self.fresh("entry")
                binds.append(Binding(result, f"AttestTask.attestDictGet {base} {key}"))
                return result
            if bt.kind == "tuple":
                if not (isinstance(e.slice, ast.Constant) and isinstance(e.slice.value, int)):
                    raise _bad(e, "tuple indices must be literal integers")
                k, n = e.slice.value, len(bt.args)
                if k < 0:
                    k += n
                if not 0 <= k < n:
                    raise _bad(e, "tuple index out of range")
                path = ".2" * k + (".1" if k < n - 1 else "")
                return f"({base}){path}" if path else base
            if bt.kind not in ("list", "str"):
                raise _bad(e, f"indexing a {bt} is outside the supported subset")
            items = f"({base}).toList" if bt == STR else base
            if isinstance(e.slice, ast.Slice):
                part = self.slice_value(e.slice, items, ctx, binds)
                return f"(String.ofList {part})" if bt == STR else part
            idx = self.val(e.slice, ctx, binds)
            v = self.fresh("v")
            binds.append(Binding(v, self.library_effect(f"py_getitem {items} {idx}")))
            return f"(String.singleton {v})" if bt == STR else v
        if isinstance(e, ast.Tuple):
            parts = [self.val(x, ctx, binds) for x in e.elts]
            return "(" + ", ".join(parts) + ")"
        if isinstance(e, ast.ListComp):
            return self.listcomp(e, ctx, binds)
        if isinstance(e, ast.List):
            if not e.elts:
                if expected is None or expected.kind != "list":
                    raise _bad(e, "an empty list needs a type annotation (e.g. `out: list[int] = []`)")
                return f"([] : {expected.lean()})"
            return "[" + ", ".join(self.val(x, ctx, binds) for x in e.elts) + "]"
        raise _bad(e, f"expression `{ast.unparse(e)}` is outside the supported subset")

    def dict_literal(self, e: ast.Dict, ctx: Ctx, binds: list[Binding], expected: PyType | None) -> str:
        t = expected if expected is not None and expected.kind == "dict" else self.type_of(e, ctx)
        if not e.keys:
            return f"([] : {t.lean()})"
        pairs = []
        for key, value in zip(e.keys, e.values):
            if key is None:
                raise _bad(e, "dictionary unpacking is not supported")
            if (self.type_of(key, ctx), self.type_of(value, ctx)) != t.args:
                raise _bad(e, "dictionary entries must match the declared key and value types")
            pairs.append(f"({self.val(key, ctx, binds)}, {self.val(value, ctx, binds)})")
        self.uses_dict_insert = True
        return (f"([{', '.join(pairs)}].foldl (fun d p => AttestTask.attestDictInsert p.1 p.2 d) "
                f"([] : {t.lean()}))")

    def slice_value(self, sl: ast.Slice, items: str, ctx: Ctx, binds: list[Binding]) -> str:
        def bound(node: ast.expr | None) -> str | None:
            if node is None or (isinstance(node, ast.Constant) and node.value is None):
                return None
            kind = self.type_of(node, ctx)
            if kind not in (INT, BOOL):
                raise _bad(node, "slice bounds and steps must be integers, booleans, or None")
            value = self.val(node, ctx, binds)
            return f"(if {value} then (1 : Int) else 0)" if kind == BOOL else value

        start, stop, step = bound(sl.lower), bound(sl.upper), bound(sl.step)
        lo = f"(some {start})" if start is not None else "none"
        hi = f"(some {stop})" if stop is not None else "none"
        if step is None:
            return f"(py_slice {items} {lo} {hi})"
        self.uses_stepped_slice = True
        value = self.fresh("slice")
        binds.append(Binding(value, self.library_effect(f"AttestTask.attestSteppedSlice {items} {lo} {hi} {step}")))
        return value

    def call(self, e: ast.Call, ctx: Ctx, binds: list[Binding]) -> str:
        n = self.call_name(e.func, ctx)
        if not n and isinstance(e.func, ast.Attribute) and e.func.attr == "get":
            t = self.type_of(e.func.value, ctx)
            if t.kind != "dict" or e.keywords or len(e.args) != 2:
                raise _bad(e, "dictionary get needs a key and a typed default")
            key, default = e.args
            if (self.type_of(key, ctx), self.type_of(default, ctx)) != t.args:
                raise _bad(e, "dictionary get needs arguments matching its key and value types")
            d = self.val(e.func.value, ctx, binds)
            k = self.val(key, ctx, binds)
            fallback = self.val(default, ctx, binds)
            return f"((({d}).find? (fun p => p.1 == {k})).map Prod.snd |>.getD {fallback})"
        if not n:
            raise _bad(e, f"call `{ast.unparse(e)}` is outside the supported subset")
        args = e.args
        if e.keywords and (n != "sorted" or n in self.functions or n in self.records):
            raise _bad(e, f"call `{ast.unparse(e)}` is outside the supported subset")
        if n in self.local_names or n in ctx.env:
            raise _bad(e, f"calling a local variable `{n}` is not supported")
        if n in self.records:
            t = self.records[n]
            if tuple(self.type_of(a, ctx) for a in args) != t.args:
                raise _bad(e, "frozen dataclass construction needs all fields in order and with matching types")
            return "(" + ", ".join(self.val(a, ctx, binds, expected=field) for a, field in zip(args, t.args)) + ")"
        if n in self.functions:
            signature = self.functions[n][1]
            if len(args) != len(signature.params):
                raise _bad(e, f"call to `{n}` needs all {len(signature.params)} positional arguments")
            vals = [self.val(a, ctx, binds) for a in args]
            v = self.fresh("call")
            key = self.function_keys.get(n, n)
            recursive = key == self.function_key
            callee = self.recursive_name if recursive else f"fn_{key}"
            assert callee is not None
            binds.append(Binding(v, " ".join([callee, *vals]), recursive=recursive))
            self.called.add(key)
            return v
        if n == "len" and len(args) == 1:
            t = self.type_of(args[0], ctx)
            if t.kind not in ("list", "str", "dict"):
                raise _bad(e, "len() is supported on lists, strings, and dictionaries")
            return f"(({self.val(args[0], ctx, binds)}).length : Int)"
        if n == "abs" and len(args) == 1:
            return f"(py_abs {self.val(args[0], ctx, binds)})"
        if n in ("min", "max") and len(args) == 2:
            if self.type_of(args[0], ctx) != INT:
                raise _bad(e, f"{n}() is supported on two ints")
            return f"({n} {self.val(args[0], ctx, binds)} {self.val(args[1], ctx, binds)})"
        if n == "sum" and len(args) == 1 and self.type_of(args[0], ctx) == PyType("list", (INT,)):
            return f"(({self.val(args[0], ctx, binds)}).sum)"
        if n == "sorted":
            return self.sorted_call(e, ctx, binds)
        if n == "list" and len(args) == 1:
            return self.iterable(args[0], ctx, binds)[0]
        if n == "reversed":
            raise _bad(e, "reversed() is not supported yet")
        raise _bad(e, f"call to `{n}` is outside the supported subset (only len, abs, min, max, sum, sorted)")

    def sorted_call(self, e: ast.Call, ctx: Ctx, binds: list[Binding]) -> str:
        if self.sorted_shadowed:
            raise _bad(e, "shadowed sorted() is outside the supported subset")
        names = [keyword.arg for keyword in e.keywords]
        if len(e.args) != 1 or set(names) - {"key", "reverse"} or len(names) != len(set(names)):
            raise _bad(e, "sorted() needs one list and optional key and reverse keywords")
        keywords = {kw.arg: kw.value for kw in e.keywords}
        reverse = keywords.get("reverse", ast.Constant(False))
        if not isinstance(reverse, ast.Constant) or type(reverse.value) is not bool:
            raise _bad(e, "sorted() reverse must be a Boolean literal")
        left, right = ("b", "a") if reverse.value else ("a", "b")
        t = self.type_of(e.args[0], ctx)
        key = keywords.get("key", ast.Constant(None))
        if isinstance(key, ast.Constant) and key.value is None:
            if t == PyType("list", (INT,)):
                compare = f"(fun a b => decide ({left} ≤ {right}))"
            elif t == PyType("list", (PyType("tuple", (INT, INT)),)):
                compare = "(fun a b => py_le_pair b a)" if reverse.value else "py_le_pair"
            else:
                raise _bad(e, f"sorted() of {t} is not supported yet")
        else:
            index = _sort_key_index(key)
            if t.kind != "list" or t.args[0].kind != "tuple" or index is None:
                raise _bad(e, "sorted() key must select a literal field of a tuple")
            fields = t.args[0].args
            if index >= len(fields) or fields[index] != INT:
                raise _bad(e, "sorted() key must select an in-bounds integer tuple field")
            path = ".2" * index + (".1" if index < len(fields) - 1 else "")
            # Compare descending directly to preserve the order of equal-key items.
            compare = f"(fun a b => decide ({left}{path} ≤ {right}{path}))"
        return f"(({self.val(e.args[0], ctx, binds)}).mergeSort {compare})"

    def prop(self, e: ast.expr, ctx: Ctx, binds: list[Binding]) -> str:
        """Lean proposition (decidable) for a boolean expression, for use in `if`."""
        if isinstance(e, ast.Compare):
            parts = []
            left = e.left
            empty_left = isinstance(left, ast.Dict) and not left.keys
            lt = self.type_of(e.comparators[0] if empty_left else left, ctx)
            a = self.val(left, ctx, binds, expected=lt if empty_left else None)
            for op, right in zip(e.ops, e.comparators):
                empty_dict = isinstance(right, ast.Dict) and not right.keys and lt.kind == "dict"
                rt = lt if empty_dict else self.type_of(right, ctx)
                later_binds = []
                b = self.val(right, ctx, later_binds, expected=rt if empty_dict else None)
                if parts and later_binds:
                    raise _bad(right, "fallible operands after the first comparison in a chain are unsupported")
                binds.extend(later_binds)
                if isinstance(op, (ast.In, ast.NotIn)):
                    if rt.kind == "dict" and lt == rt.args[0]:
                        collection = f"(({b}).map Prod.fst)"
                    elif rt.kind == "list" and lt == rt.args[0] and not rt.contains_dict:
                        collection = b
                    else:
                        raise _bad(e, "membership requires a compatible list or dictionary key")
                    s = f"{a} ∈ {collection}"
                    parts.append(s if isinstance(op, ast.In) else f"¬ ({s})")
                else:
                    sym = {ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">", ast.GtE: "≥", ast.Eq: "=", ast.NotEq: "≠"}.get(type(op))
                    if sym is None:
                        raise _bad(e, f"comparison `{ast.unparse(e)}` is outside the supported subset")
                    if sym in ("<", "≤", ">", "≥") and (lt != rt or lt not in (INT, STR)):
                        raise _bad(e, "ordering comparisons require two ints or two strings")
                    if STR in (lt, rt) and lt != rt:
                        raise _bad(e, "comparing a string with another type is not supported")
                    if (lt.contains_record or rt.contains_record) and lt != rt:
                        raise _bad(e, "record equality requires matching types")
                    if lt.contains_dict or rt.contains_dict:
                        if lt.kind != "dict" or lt != rt or sym not in ("=", "≠"):
                            raise _bad(e, "dictionary equality requires two dictionaries with matching scalar types")
                        self.uses_dict_equal = True
                        parts.append(f"AttestTask.attestDictEqual ({a}) ({b}) {sym} true")
                    else:
                        parts.append(f"{a} {sym} {b}")
                a, lt = b, rt
            return "(" + " ∧ ".join(parts) + ")"
        if isinstance(e, ast.BoolOp):
            sym = " ∧ " if isinstance(e.op, ast.And) else " ∨ "
            first = self.prop(e.values[0], ctx, binds)
            rest = []
            for v in e.values[1:]:
                b2: list[Binding] = []
                rest.append(self.prop(v, ctx, b2))
                if b2:
                    raise _bad(e, "an operation that can raise after `and`/`or` is not supported yet "
                                  "(Python would short-circuit it)")
            return "(" + sym.join([first] + rest) + ")"
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Not):
            return f"(¬ {self.prop(e.operand, ctx, binds)})"
        if isinstance(e, ast.Constant) and isinstance(e.value, bool):
            return "True" if e.value else "False"
        t = self.type_of(e, ctx)
        if t.kind in ("list", "dict"):
            return f"({self.val(e, ctx, binds)} ≠ [])"
        if t == STR:
            return f'({self.val(e, ctx, binds)} ≠ "")'
        if t == INT:
            return f"({self.val(e, ctx, binds)} ≠ 0)"
        if t != BOOL:
            raise _bad(e, f"truthiness of {t} values is not supported yet; compare explicitly")
        return f"({self.val(e, ctx, binds)} = true)"

    # ------------------------------------------------------------------ statements

    def needs_short_circuit(self, test: ast.expr, ctx: Ctx) -> bool:
        """True if a later operand of `and`/`or` could raise (so Python's short-circuit matters)."""
        if not isinstance(test, ast.BoolOp):
            return False
        for v in test.values[1:]:
            scratch: list[Binding] = []
            saved = (self._counter[0], set(self.called))
            try:
                self.prop(v, ctx, scratch)
            except Unsupported:
                return True
            finally:
                self._counter[0], self.called = saved
            if scratch or self.needs_short_circuit(v, ctx):
                return True
        return False

    @staticmethod
    def split_boolop(s: ast.If) -> ast.If:
        """`if A and B: X else: Y` -> `if A: (if B: X else: Y) else: Y`; `or` likewise."""
        t = s.test
        first, rest_vals = t.values[0], t.values[1:]
        rest_test = rest_vals[0] if len(rest_vals) == 1 else ast.BoolOp(op=t.op, values=rest_vals)
        if isinstance(t.op, ast.And):
            inner = ast.If(test=rest_test, body=s.body, orelse=s.orelse)
            out = ast.If(test=first, body=[inner], orelse=s.orelse)
        else:
            inner = ast.If(test=rest_test, body=s.body, orelse=s.orelse)
            out = ast.If(test=first, body=s.body, orelse=[inner])
        ast.copy_location(inner, s)
        ast.copy_location(out, s)
        return ast.fix_missing_locations(out)

    def wrap(self, binds: list[Binding], body: str, *, ordinary_except: bool = False) -> str:
        for b in reversed(binds):
            if self.recursive_name and not ordinary_except:
                # ExceptT over Option gives recursive bind a monotone partiality semantics.
                call = b.expr if b.recursive else f"ExceptT.mk (some ({b.expr}))"
                body = f"({call}) >>= fun {b.var} =>\n{ind(body)}"
            else:
                body = f"match {b.expr} with\n| .error err => .error err\n| .ok {b.var} =>\n{ind(body)}"
        return body

    def ret_term(self, v: str, ctx: Ctx) -> str:
        if self.recursive_name:
            return f"pure {v}"
        return f".ok {v}" if ctx.mode == "fun" else f".ok (.inl {v})"

    def library_effect(self, term: str) -> str:
        return f"(({term}).mapError Attest.PyError.name)" if self.named_errors else term

    def error_value(self, name: str) -> str:
        return f'"{ERROR_NAMES[name]}"' if self.named_errors else f".{name}"

    def error_term(self, name: str) -> str:
        head = "throw" if self.recursive_name else ".error"
        return f"{head} {self.error_value(name)}"

    def block(self, stmts: list[ast.stmt], ctx: Ctx) -> str:
        """Translate statements; the result is a term of the context's result type."""
        if not stmts:
            if ctx.mode == "loop":
                return ctx.loop_call_builder(ctx)
            raise _bad(self.fn, "the function can reach its end without returning a value")
        s, rest = stmts[0], stmts[1:]
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str):
            return self.block(rest, ctx)
        if isinstance(s, ast.Pass):
            return self.block(rest, ctx)
        if isinstance(s, ast.Return):
            if s.value is None:
                raise _bad(s, "functions must return a value")
            binds: list[Binding] = []
            v = self.val(s.value, ctx, binds, expected=self.ret)
            return self.wrap(binds, self.ret_term(v, ctx))
        if isinstance(s, (ast.Assign, ast.AnnAssign, ast.AugAssign)):
            return self.assign(s, rest, ctx)
        if isinstance(s, ast.If) and self.needs_short_circuit(s.test, ctx):
            return self.block([self.split_boolop(s)] + rest, ctx)
        if isinstance(s, ast.While) and self.needs_short_circuit(s.test, ctx):
            loop = ast.While(test=ast.Constant(True), body=[ast.If(test=s.test, body=s.body, orelse=[ast.Break()])],
                             orelse=s.orelse)
            ast.copy_location(loop, s)
            ast.fix_missing_locations(loop)
            return self.block([loop] + rest, ctx)
        if isinstance(s, ast.If):
            binds: list[Binding] = []
            c = self.prop(s.test, ctx, binds)
            a = self.block(s.body + rest, ctx.child())
            b = self.block(s.orelse + rest, ctx.child())
            return self.wrap(binds, f"if {c} then (\n{ind(a)}\n) else (\n{ind(b)}\n)")
        if isinstance(s, ast.While):
            if s.orelse:
                raise _bad(s, "while/else is not supported")
            return self.loop_while(s, rest, ctx)
        if isinstance(s, ast.For):
            if s.orelse:
                raise _bad(s, "for/else is not supported")
            return self.loop_for(s, rest, ctx)
        if isinstance(s, ast.Break):
            if ctx.mode != "loop":
                raise _bad(s, "break outside a loop")
            return ctx.loop_exit_builder(ctx)
        if isinstance(s, ast.Continue):
            if ctx.mode != "loop":
                raise _bad(s, "continue outside a loop")
            return ctx.loop_call_builder(ctx)
        if isinstance(s, ast.Assert):
            binds = []
            c = self.prop(s.test, ctx, binds)
            return self.wrap(binds, f"if {c} then (\n{ind(self.block(rest, ctx))}\n) else {self.error_term('assertionError')}")
        if isinstance(s, ast.Raise):
            exc = s.exc
            name = exc.func.id if isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name) else \
                (exc.id if isinstance(exc, ast.Name) else "")
            mapping = {"ValueError": "valueError", "IndexError": "indexError", "ZeroDivisionError": "zeroDivisionError",
                       "KeyError": "keyError"}
            if name not in mapping:
                raise _bad(s, f"raising `{name or ast.unparse(exc)}` is outside the supported subset")
            if name in ctx.env or name in self.functions:
                raise _bad(s, f"built-in exception `{name}` is shadowed")
            if s.cause is not None or (isinstance(exc, ast.Call) and exc.keywords):
                raise _bad(s, "exception keyword arguments or explicit causes are unsupported")
            if name == "KeyError" and not self.named_errors:
                raise _NeedsNamedErrors
            binds = []
            if isinstance(exc, ast.Call):
                for arg in exc.args:
                    self.val(arg, ctx, binds)
            return self.wrap(binds, self.error_term(mapping[name]))
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Attribute) \
                and s.value.func.attr == "append" and isinstance(s.value.func.value, ast.Name):
            name = s.value.func.value.id
            if name in ctx.params:
                raise _bad(s, f"mutating the parameter `{name}` is a side effect the model cannot represent")
            if name not in ctx.fresh:
                raise _bad(s, f"`{name}` may share its list with another variable; mutating it is not supported")
            t = ctx.env.get(name)
            if t is None or t.kind != "list" or len(s.value.args) != 1:
                raise _bad(s, f"`{ast.unparse(s)}` is outside the supported subset")
            self.check_container_write(name, t.kind)
            binds = []
            v = self.val(s.value.args[0], ctx, binds)
            return self.wrap(binds, f"let {lean_ident(name)} : {t.lean()} := {lean_ident(name)} ++ [{v}]\n"
                                    + self.block(rest, ctx))
        raise _bad(s, f"statement `{ast.unparse(s).splitlines()[0]}` is outside the supported subset")

    def assign(self, s: ast.stmt, rest: list[ast.stmt], ctx: Ctx) -> str:
        binds: list[Binding] = []
        if isinstance(s, ast.AugAssign):
            if not isinstance(s.target, ast.Name):
                raise _bad(s, "augmented assignment to non-variables is not supported")
            e = ast.BinOp(left=ast.Name(s.target.id, ast.Load()), op=s.op, right=s.value)
            ast.copy_location(e, s)
            targets, value, ann = [s.target], e, None
        elif isinstance(s, ast.AnnAssign):
            if s.value is None:
                raise _bad(s, "declarations without a value are not supported")
            targets, value = [s.target], s.value
            try:
                ann = parse_type(s.annotation, self.records)
            except UnsupportedType as ex:
                raise _bad(s, str(ex))
        else:
            if len(s.targets) != 1:
                raise _bad(s, "chained assignment is not supported")
            targets, value, ann = s.targets, s.value, None
        tgt = targets[0]
        if isinstance(tgt, ast.Name):
            t = ann or self.type_of(value, ctx)
            list_update = isinstance(s, ast.AugAssign) and t.kind == "list"
            if list_update:
                if tgt.id not in ctx.fresh or tgt.id in ctx.params:
                    raise _bad(s, f"`{tgt.id} += ...` may mutate a shared list")
                self.check_container_write(tgt.id, t.kind)
            v = self.val(value, ctx, binds, expected=t)
            new = ctx.child()
            new.env[tgt.id] = t
            created = t.kind in ("list", "dict") and self.new_container(t.kind, value)
            if created and tgt.id not in ctx.params:
                new.fresh.add(tgt.id)
            elif isinstance(s, ast.AugAssign) and tgt.id in ctx.fresh:
                new.fresh.add(tgt.id)
            else:
                new.fresh.discard(tgt.id)
            body = f"let {lean_ident(tgt.id)} : {t.lean()} := {v}\n" + self.block(rest, new)
            return self.wrap(binds, body)
        if isinstance(tgt, ast.Tuple) and all(isinstance(x, ast.Name) for x in tgt.elts):
            if isinstance(value, ast.Tuple) and len(value.elts) == len(tgt.elts):
                vals = [(self.type_of(x, ctx), self.val(x, ctx, binds)) for x in value.elts]
            else:
                t = self.type_of(value, ctx)
                if t.kind != "tuple" or len(t.args) != len(tgt.elts):
                    raise _bad(s, "tuple unpacking needs a matching tuple")
                whole = self.val(value, ctx, binds)
                vals = []
                for k, et in enumerate(t.args):
                    path = ".2" * k + (".1" if k < len(t.args) - 1 else "")
                    vals.append((et, f"({whole}){path}"))
            new = ctx.child()
            temps = []
            lines = []
            for (t, v) in vals:
                tmp = self.fresh("t")
                temps.append(tmp)
                lines.append(f"let {tmp} : {t.lean()} := {v}")
            for x, tmp, (t, _) in zip(tgt.elts, temps, vals):
                new.env[x.id] = t
                lines.append(f"let {lean_ident(x.id)} : {t.lean()} := {tmp}")
            return self.wrap(binds, "\n".join(lines) + "\n" + self.block(rest, new))
        if (isinstance(tgt, ast.Subscript) and isinstance(tgt.value, ast.Name)
                and not isinstance(tgt.slice, ast.Slice) and not isinstance(s, ast.AugAssign)):
            name = tgt.value.id
            t = ctx.env.get(name)
            if t is None or t.kind not in ("list", "dict"):
                raise _bad(s, "item assignment is supported on local lists and dictionaries")
            if name in ctx.params or name not in ctx.fresh:
                raise _bad(s, f"`{name}` may be shared with the caller; mutating it is not supported")
            self.check_container_write(name, t.kind)
            if t.kind == "dict":
                kt, vt = t.args
                if self.type_of(tgt.slice, ctx) != kt or self.type_of(value, ctx) != vt:
                    raise _bad(s, "dictionary item assignment requires the declared key and value types")
                v = self.val(value, ctx, binds, expected=vt)
                key = self.val(tgt.slice, ctx, binds, expected=kt)
                self.uses_dict_insert = True
                nv = f"AttestTask.attestDictInsert {key} {v} {lean_ident(name)}"
            else:
                v = self.val(value, ctx, binds, expected=t.args[0])
                idx = self.val(tgt.slice, ctx, binds)
                nv = self.fresh("upd")
                binds.append(Binding(nv, self.library_effect(f"py_setitem {lean_ident(name)} {idx} {v}")))
            return self.wrap(binds, f"let {lean_ident(name)} : {t.lean()} := {nv}\n" + self.block(rest, ctx))
        raise _bad(s, "assignment to attributes or slices is not supported yet")

    def new_container(self, kind: str, value: ast.expr) -> bool:
        if kind == "dict":
            return isinstance(value, ast.Dict)
        if isinstance(value, (ast.List, ast.ListComp)):
            return True
        if isinstance(value, ast.Subscript):
            return isinstance(value.slice, ast.Slice)
        if isinstance(value, ast.BinOp):
            return isinstance(value.op, ast.Add)
        return (isinstance(value, ast.Call) and isinstance(value.func, ast.Name)
                and value.func.id in ("list", "sorted") and value.func.id not in self.functions)

    def check_container_write(self, name: str, kind: str) -> None:
        """Check that every write uses a local owner and that no alias can observe it."""
        if (name, kind) in self.checked_container_writes:
            return
        parents = {node: parent for parent in ast.walk(self.fn) for node in ast.iter_child_nodes(parent)}
        for node, parent in parents.items():
            if not isinstance(node, ast.Name) or node.id != name:
                continue
            if isinstance(node.ctx, ast.Store):
                if isinstance(parent, ast.AugAssign) and kind == "list" and isinstance(parent.op, ast.Add):
                    continue
                if not (isinstance(parent, (ast.Assign, ast.AnnAssign)) and parent.value is not None
                        and self.new_container(kind, parent.value)):
                    raise _bad(node, f"writes require `{name}` to be bound only to freshly constructed values")
                continue
            if (isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name)
                    and parent.func.id in ("len", "list", "sorted", "sum") and parent.func.id not in self.functions):
                continue
            if isinstance(parent, (ast.Attribute, ast.BoolOp, ast.Compare, ast.For, ast.If, ast.Return,
                                   ast.Subscript, ast.UnaryOp, ast.While)):
                continue
            if isinstance(parent, ast.BinOp) and isinstance(parent.op, ast.Add):
                continue
            owner = parent
            while not isinstance(owner, ast.stmt):
                owner = parents[owner]
            if not isinstance(owner, ast.Return):
                raise _bad(node, f"`{name}` may be aliased; {kind} writes require a local unshared value")
        self.checked_container_writes.add((name, kind))

    # ------------------------------------------------------------------ loops

    @staticmethod
    def item_assignment(node: ast.AST) -> str | None:
        if isinstance(node, ast.Subscript) and isinstance(node.ctx, ast.Store) and isinstance(node.value, ast.Name):
            return node.value.id
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and node.func.attr == "append" and isinstance(node.func.value, ast.Name)):
            return node.func.value.id
        return None

    def assigned_in(self, stmts: list[ast.stmt]) -> list[str]:
        names: list[str] = []
        for s in stmts:
            for n in ast.walk(s):
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                    names.append(n.id)
                elif changed := self.item_assignment(n):
                    names.append(changed)
        return list(dict.fromkeys(names))

    def _loop(self, ctx: Ctx, body: list[ast.stmt], rest: list[ast.stmt], node: ast.stmt,
              iter_params: list[tuple[str, str]], head: callable, step_args: callable, init_iter: list[str],
              local_bind: callable) -> str:
        name = self.fresh("loop")
        state = [v for v in self.assigned_in(body) if v in ctx.env]
        for v in state:
            if v in ctx.params and ctx.env[v].kind == "list":
                pass
        fixed = [v for v in ctx.env if v not in state]
        state_t = [ctx.env[v] for v in state]
        tuple_ty = "Unit" if not state else (state_t[0].lean() if len(state) == 1 else
                                              "(" + " × ".join(t.lean() for t in state_t) + ")")
        def state_tuple(names):
            if not state:
                return "()"
            return lean_ident(names[0]) if len(names) == 1 else "(" + ", ".join(lean_ident(n) for n in names) + ")"
        fixed_args = " ".join(lean_ident(v) for v in fixed)
        res_ty = f"Except {self.error_type} ({self.ret.lean()} ⊕ {tuple_ty})"

        def call_builder(c: Ctx, iter_next=None) -> str:
            args = [fixed_args] + step_args() + [lean_ident(v) for v in state]
            return f"{name} " + " ".join(a for a in args if a)

        def exit_builder(c: Ctx) -> str:
            return f".ok (.inr {state_tuple(state)})"

        inner = ctx.child(mode="loop")
        inner.loop_call_builder = call_builder
        inner.loop_exit_builder = exit_builder
        body_env_extra = local_bind(inner)
        body_term = self.block(body, inner)
        binders = " ".join(f"({lean_ident(v)} : {ctx.env[v].lean()})" for v in fixed)
        binders += " " + " ".join(f"({p} : {t})" for p, t in iter_params)
        binders += " " + " ".join(f"({lean_ident(v)} : {ctx.env[v].lean()})" for v in state)
        helper = (f"def {name} {binders.strip()} :\n    {res_ty} :=\n"
                  f"{ind(head(body_term, exit_builder(inner)))}\npartial_fixpoint")
        self.helpers.append(helper)
        # After the loop.
        call = f"{name} " + " ".join(a for a in [fixed_args] + init_iter + [lean_ident(v) for v in state] if a)
        after = ctx.child()
        cont = self.block(rest, after)
        ret_branch = self.ret_term("r", ctx)
        pat = state_tuple(state)
        return (f"match {call} with\n| .error err => .error err\n| .ok (.inl r) => {ret_branch}\n"
                f"| .ok (.inr {pat}) =>\n{ind(cont)}")

    def loop_while(self, s: ast.While, rest: list[ast.stmt], ctx: Ctx) -> str:
        def head(body_term, exit_term):
            binds: list[Binding] = []
            c = self.prop(s.test, ctx_for_cond[0], binds)
            return self.wrap(binds, f"if {c} then (\n{ind(body_term)}\n) else\n  {exit_term}")
        ctx_for_cond = [ctx]

        def local_bind(inner):
            ctx_for_cond[0] = inner
            return None
        return self._loop(ctx, s.body, rest, s, [], head, lambda: [], [], local_bind)

    def target_pattern(self, target: ast.expr, t: PyType, node: ast.AST) -> tuple[str, dict[str, PyType]]:
        """A Lean pattern for a loop/comprehension target, and the variables it binds."""
        if isinstance(target, ast.Name):
            return lean_ident(target.id), {target.id: t}
        if isinstance(target, ast.Tuple) and t.kind == "tuple" and len(target.elts) == len(t.args):
            pats, env = [], {}
            for x, xt in zip(target.elts, t.args):
                p_, e_ = self.target_pattern(x, xt, node)
                pats.append(p_)
                env.update(e_)
            return "(" + ", ".join(pats) + ")", env
        raise _bad(node, "loop targets must be names or tuples of names matching the elements")

    def iterable(self, it: ast.expr, ctx: Ctx, binds: list[Binding]) -> tuple[str, PyType]:
        """A list-valued iterable: a list expression or enumerate(list)."""
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "enumerate" and len(it.args) == 1:
            t = self.type_of(it.args[0], ctx)
            if t.kind != "list":
                raise _bad(it, "enumerate() is supported on lists")
            return f"(py_enumerate {self.val(it.args[0], ctx, binds)})", PyType("tuple", (INT, t.args[0]))
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Attribute) and not (it.args or it.keywords):
            t = self.type_of(it.func.value, ctx)
            if t.kind == "dict" and it.func.attr in ("items", "keys", "values"):
                d = self.val(it.func.value, ctx, binds)
                if it.func.attr == "items":
                    return d, PyType("tuple", t.args)
                if it.func.attr == "values":
                    return f"(({d}).map Prod.snd)", t.args[1]
                return f"(({d}).map Prod.fst)", t.args[0]
        t = self.type_of(it, ctx)
        if t.kind == "dict":
            return f"(({self.val(it, ctx, binds)}).map Prod.fst)", t.args[0]
        if t.kind != "list":
            raise _bad(it, "iteration is supported over range(...), lists, and enumerate(list)")
        return self.val(it, ctx, binds), t.args[0]

    def comp_ctx(self, e: ast.ListComp, ctx: Ctx) -> Ctx:
        if len(e.generators) != 1 or e.generators[0].is_async:
            raise _bad(e, "comprehensions with one `for` are supported")
        g = e.generators[0]
        iterable = g.iter
        if isinstance(iterable, ast.Call) and isinstance(iterable.func, ast.Name) and iterable.func.id == "range":
            elt = INT
        else:
            _, elt = self.iterable(iterable, ctx, [])
        _, env = self.target_pattern(g.target, elt, e)
        inner = ctx.child()
        inner.env.update(env)
        return inner

    def listcomp(self, e: ast.ListComp, ctx: Ctx, binds: list[Binding]) -> str:
        g = e.generators[0]
        inner = self.comp_ctx(e, ctx)
        iterable = g.iter
        range_args = None
        if isinstance(iterable, ast.Call) and isinstance(iterable.func, ast.Name) and iterable.func.id == "range":
            range_args = self.range_comprehension_args(iterable, ctx, binds)
            xs, elt = None, INT
        else:
            xs, elt = self.iterable(iterable, ctx, binds)
        pat, _ = self.target_pattern(g.target, elt, e)
        element_binds: list[Binding] = []
        body = self.val(e.elt, inner, element_binds)
        if xs is not None:
            filters = []
            for cond in g.ifs:
                if any(self.needs_short_circuit(n, inner) for n in ast.walk(cond) if isinstance(n, ast.BoolOp)):
                    break
                cond_binds: list[Binding] = []
                filters.append((self.prop(cond, inner, cond_binds), cond_binds))
            else:
                if not element_binds and not any(bs for _, bs in filters):
                    if filters:
                        conds = " ∧ ".join(term for term, _ in filters)
                        xs = f"({xs}.filter (fun {pat} => decide ({conds})))"
                    return f"({xs}.map (fun {pat} => {body}))"

        def wrap_local(bs: list[Binding], term: str) -> str:
            if any(b.recursive for b in bs):
                raise _bad(e, "recursive calls inside a comprehension are unsupported")
            return self.wrap(bs, term, ordinary_except=True)

        def condition(test: ast.expr, then: str, otherwise: str) -> str:
            if isinstance(test, ast.BoolOp):
                term = then if isinstance(test.op, ast.And) else otherwise
                for part in reversed(test.values):
                    term = (condition(part, term, otherwise) if isinstance(test.op, ast.And)
                            else condition(part, then, term))
                return term
            if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not):
                return condition(test.operand, otherwise, then)
            bs: list[Binding] = []
            pred = self.prop(test, inner, bs)
            return wrap_local(bs, f"if {pred} then (\n{ind(then)}\n) else (\n{ind(otherwise)}\n)")

        term = wrap_local(element_binds, f".ok (some {body})")
        for cond in reversed(g.ifs):
            term = condition(cond, term, ".ok none")
        value = self.fresh("comprehension")
        output = self.type_of(e.elt, inner).lean()
        if range_args is not None:
            callee = f"attestRangeComprehension {self.error_value('valueError')} {' '.join(range_args)}"
        else:
            callee = f"({xs}).filterMapM"
        binds.append(Binding(value, f"({callee} (fun {pat} =>\n{ind(term)}\n) : Except {self.error_type} (List ({output})))"))
        return value

    def range_comprehension_args(self, call: ast.Call, ctx: Ctx, binds: list[Binding]) -> list[str]:
        if self.range_shadowed or "range" in ctx.env:
            raise _bad(call, "a shadowed range() is outside the comprehension subset")
        if not 1 <= len(call.args) <= 3 or call.keywords:
            raise _bad(call, "range() takes 1 to 3 positional arguments")
        self.uses_range_comprehension = True
        args = []
        for arg in call.args:
            kind = self.type_of(arg, ctx)
            if kind not in (INT, BOOL):
                raise _bad(arg, "range() needs integer arguments")
            value = self.val(arg, ctx, binds)
            args.append(f"(if {value} then (1 : Int) else 0)" if kind == BOOL else f"({value})")
        if len(args) == 1:
            args.insert(0, "0")
        if len(args) == 2:
            args.append("1")
        return args

    def loop_for(self, s: ast.For, rest: list[ast.stmt], ctx: Ctx) -> str:
        it = s.iter
        binds: list[Binding] = []
        is_range = isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range"
        if is_range and not isinstance(s.target, ast.Name):
            raise _bad(s, "range() loops bind a single variable")
        var = s.target.id if isinstance(s.target, ast.Name) else ""
        if is_range:
            if self.range_shadowed or "range" in ctx.env:
                raise _bad(it, "a shadowed range() is outside the loop subset")
            a = it.args
            if not 1 <= len(a) <= 3 or it.keywords:
                raise _bad(s, "range() takes 1 to 3 arguments")
            start = self.val(a[0], ctx, binds) if len(a) >= 2 else "(0 : Int)"
            stop = self.val(a[-1] if len(a) == 1 else a[1], ctx, binds)
            cur, stp = self.fresh("i"), self.fresh("stop")
            iterator_params = [(stp, "Int"), (cur, "Int")]
            initial = [stop, start]
            direction_args = []
            dynamic_step = None
            step = 1
            if len(a) == 3:
                expr = a[2]
                literal = self.range_step_literal(expr)
                if literal is None or literal == 0:
                    t = self.type_of(expr, ctx)
                    if t not in (INT, BOOL):
                        raise _bad(expr, "range() needs an integer step")
                    step_value = self.val(expr, ctx, binds)
                    if t == BOOL:
                        step_value = f"(if {step_value} then (1 : Int) else 0)"
                    dynamic_step = self.fresh("step")
                    iterator_params.insert(0, (dynamic_step, "Int"))
                    initial.insert(0, dynamic_step)
                    direction_args.append(dynamic_step)
                else:
                    step = literal
            if dynamic_step is not None:
                cond = f"({dynamic_step} > 0 ∧ {cur} < {stp}) ∨ ({dynamic_step} < 0 ∧ {cur} > {stp})"
                nxt = f"({cur} + {dynamic_step})"
            else:
                cmp = "<" if step > 0 else ">"
                cond = f"{cur} {cmp} {stp}"
                nxt = f"({cur} + {step})" if step > 0 else f"({cur} - {-step})"

            def head(body_term, exit_term):
                inner_text = f"let {lean_ident(var)} : Int := {cur}\n{body_term}"
                return f"if {cond} then (\n{ind(inner_text)}\n) else\n  {exit_term}"

            def local_bind(inner):
                inner.env[var] = INT
            result = self._loop(ctx, s.body, rest, s, iterator_params, head,
                                lambda: [*direction_args, stp, nxt], initial, local_bind)
            if dynamic_step is not None:
                result = (f"let {dynamic_step} : Int := {step_value}\n"
                          f"if {dynamic_step} = 0 then {self.error_term('valueError')} else (\n{ind(result)}\n)")
            # `head` places the let at column 0 inside parens; fine for Lean.
            return self.wrap(binds, result)
        iterated = it
        if isinstance(it, ast.Call):
            if isinstance(it.func, ast.Attribute) and it.func.attr in ("items", "keys", "values"):
                iterated = it.func.value
            elif isinstance(it.func, ast.Name) and it.func.id == "enumerate" and it.args:
                iterated = it.args[0]
        if isinstance(iterated, ast.Name) and ctx.env.get(iterated.id, INT).kind in ("list", "dict"):
            for stmt in s.body:
                for node in ast.walk(stmt):
                    inplace_add = (isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name)
                                   and node.target.id == iterated.id and isinstance(node.op, ast.Add))
                    if self.item_assignment(node) == iterated.id or inplace_add:
                        raise _bad(s, "changing a container used by the active iterator is not supported")
        xs, elt = self.iterable(it, ctx, binds)
        t = PyType("list", (elt,))
        pat, bound = self.target_pattern(s.target, elt, s)
        rem, rest_name = self.fresh("rem"), self.fresh("tl")

        def head(body_term, exit_term):
            return (f"match {rem} with\n| [] => {exit_term}\n| {pat} :: {rest_name} =>\n{ind(body_term)}")

        def local_bind(inner):
            inner.env.update(bound)
            for k in bound:
                inner.fresh.discard(k)
        result = self._loop(ctx, s.body, rest, s, [(rem, t.lean())], head, lambda: [rest_name], [xs], local_bind)
        return self.wrap(binds, result)

    @staticmethod
    def range_step_literal(expr: ast.expr) -> int | None:
        if isinstance(expr, ast.Constant) and isinstance(expr.value, int):
            return int(expr.value)
        if (isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub)
                and isinstance(expr.operand, ast.Constant) and isinstance(expr.operand.value, int)):
            return -expr.operand.value
        return None

    # ------------------------------------------------------------------ entry

    def translate(self) -> str:
        nodes = list(ast.walk(self.fn))
        if any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == self.fn.name for n in nodes):
            if any(isinstance(n, (ast.For, ast.While)) for n in nodes):
                raise _bad(self.fn, "direct recursion combined with loops is not supported yet")
            self.recursive_name = self.fresh("recur")
            while self.recursive_name in self.local_names:
                self.recursive_name = self.fresh("recur")
        env = {}
        params = set()
        for p in self.sig.params:
            env[p.name] = parse_type(p.py_type)
            params.add(p.name)
        ctx = Ctx(env=env, params=params, mode="fun", ret=self.ret)
        body = self.block(self.fn.body, ctx)
        binders = " ".join(f"({lean_ident(p.name)} : {parse_type(p.py_type).lean()})" for p in self.sig.params)
        rt = self.ret.lean()
        rt = f"({rt})" if " " in rt and not rt.startswith("(") else rt
        helpers = self.helpers
        if self.recursive_name:
            helpers = [f"def {self.recursive_name} {binders} : ExceptT {self.error_type} Option {rt} :=\n"
                       f"{ind(body)}\npartial_fixpoint"]
            args = " ".join(lean_ident(p.name) for p in self.sig.params)
            # A bottom result can never establish a successful Python return.
            body = f"({self.recursive_name} {args}).run.getD (.error {self.error_value('assertionError')})"
        main = f"def {self.name} {binders} : Except {self.error_type} {rt} :=\n{ind(body)}"
        return "\n\n".join(helpers + [main]) + "\n"


def _sort_key_index(expr: ast.expr) -> int | None:
    match expr:
        case ast.Lambda(args=ast.arguments(posonlyargs=[], args=[ast.arg(arg=name)], vararg=None, kwonlyargs=[],
                                          kwarg=None, defaults=[]),
                        body=ast.Subscript(value=ast.Name(id=base), slice=ast.Constant(value=index))):
            if name == base and type(index) is int and index >= 0:
                return index
    return None


def check_subset(fn: ast.FunctionDef) -> None:
    nodes = list(ast.walk(fn))
    sort_keys = {kw.value for node in nodes if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                 and node.func.id == "sorted" for kw in node.keywords
                 if kw.arg == "key" and _sort_key_index(kw.value) is not None}
    for n in nodes:
        if isinstance(n, (ast.Lambda, ast.SetComp, ast.DictComp, ast.GeneratorExp)) and n not in sort_keys:
            raise _bad(n, "lambdas, set/dict comprehensions and generators are not supported yet")
        if isinstance(n, (ast.Global, ast.Nonlocal, ast.Try, ast.With, ast.Yield, ast.Await, ast.FunctionDef,
                          ast.ClassDef, ast.Import, ast.ImportFrom, ast.Delete)) and n is not fn:
            raise _bad(n, f"`{type(n).__name__}` statements are not supported yet")
        if isinstance(n, ast.Constant) and isinstance(n.value, (float, str, bytes, complex)) and not (
                isinstance(n.value, str)):
            raise _bad(n, f"{type(n.value).__name__} literals are not supported yet")


def translate_source(source: str, function: str, sig: Signature) -> str:
    text, _ = translate_with_components(source, function, sig)
    return text


def translate_with_components(source: str, function: str, sig: Signature) -> tuple[str, dict[str, str]]:
    """Return the complete model and its per-function definitions in dependency order."""
    text, parts = translate_snapshot_with_components(Snapshot(path="", source=source, function=function), sig)
    return text, {key: part[2] for key, part in parts.items()}


def translate_snapshot_with_components(snap: Snapshot, sig: Signature) -> tuple[str, dict[str, tuple[str, str, str]]]:
    """Return the model and a mapping from Lean function keys to source path, Python name, and definition."""
    try:
        return _translate_source(snap, sig, named_errors=False)
    except _NeedsNamedErrors:
        return _translate_source(snap, sig, named_errors=True)


def _translate_source(snap: Snapshot, sig: Signature, *, named_errors: bool) -> tuple[str, dict[str, tuple[str, str, str]]]:
    """Translate `function` and every module-level function it calls (callees first)."""
    from ..pysource import signature_of
    source, function = snap.source, snap.function
    tree = ast.parse(source)
    symbols = symtable(source, "<attest source>", "exec")
    star_import = any(isinstance(node, ast.ImportFrom) and any(alias.name == "*" for alias in node.names)
                      for node in ast.walk(tree))
    module_range = "range" in symbols.get_identifiers() or star_import
    module_sorted = "sorted" in symbols.get_identifiers() or star_import
    local_range = {(child.get_name(), child.get_lineno()) for child in symbols.get_children()
                   if "range" in child.get_identifiers() and child.lookup("range").is_local()}
    records = record_types(tree)

    def validate_layout(t: PyType) -> None:
        if t.kind == "record" and records.get(t.name) != t:
            raise Unsupported(f"the layout of frozen dataclass `{t.name}` differs from its contract")
        for child in t.args:
            validate_layout(child)

    for type_name in [*(p.py_type for p in sig.params), sig.returns]:
        validate_layout(parse_type(type_name))
    defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    if function not in defs:
        raise Unsupported(f"no top-level function `{function}`")
    functions: dict = {}
    paths = {}
    bindings = {}
    from .modules import is_package_marker, project_bindings

    if snap.entry and not all(is_package_marker(path, text) for path, text in snap.modules.items()):
        project, bindings = project_bindings(snap, sig, Unsupported)
        functions = {key: (part.node, part.signature) for key, part in project.items()}
        paths = {key: part.path for key, part in project.items()}
        if function not in functions:
            raise Unsupported(f"no supported signature for `{function}`")
    else:
        # An unresolved import cannot supply the meaning of a modeled built-in call.
        builtins_used = {n.func.id for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
        modeled_builtins = {"len", "abs", "min", "max", "sum", "list", "sorted", "range"} & builtins_used
        for node in tree.body:
            if isinstance(node, (ast.Import, ast.ImportFrom)) and any(
                (a.asname or a.name.split(".")[0]) in modeled_builtins or (a.name == "*" and modeled_builtins)
                for a in node.names
            ):
                raise _bad(node, "an unresolved import may shadow a modeled Python built-in")
        for name, node in defs.items():
            try:
                functions[name] = (node, sig if name == function else signature_of(source, name))
            except Exception:
                continue  # functions without full annotations cannot be called from translated code
        paths = dict.fromkeys(functions, snap.entry)
    counter = [0]
    done: dict[str, tuple[str, str, str]] = {}
    uses_stepped_slice = False
    uses_dict_insert = False
    uses_dict_equal = False
    uses_range_comprehension = False

    def visit(name: str, stack: tuple) -> None:
        nonlocal uses_stepped_slice, uses_dict_insert, uses_dict_equal, uses_range_comprehension
        if name in done:
            return
        if name in stack:
            raise Unsupported(f"mutual recursion between {', '.join(stack + (name,))} is not supported yet")
        fn, fsig = functions[name]
        if fn.decorator_list:
            raise _bad(fn, "decorators are not supported")
        check_subset(fn)
        path = paths.get(name, "")
        keys = bindings.get(path)
        visible = {local: functions[key] for local, key in keys.items() if key in functions} if keys is not None else functions
        active_range = module_range or (fn.name, fn.lineno) in local_range
        if keys is not None:
            active_range = any(isinstance(node, ast.Name) and node.id == "range" and isinstance(node.ctx, ast.Store)
                               for node in ast.walk(fn))
        tr = Translator(fn, fsig, visible, counter, name="model" if name == function else f"fn_{name}",
                        named_errors=named_errors, records=records,
                        range_shadowed=active_range, sorted_shadowed=module_sorted if keys is None else False,
                        function_keys=keys, function_key=name)
        text = tr.translate()
        uses_stepped_slice |= tr.uses_stepped_slice
        uses_dict_insert |= tr.uses_dict_insert
        uses_dict_equal |= tr.uses_dict_equal
        uses_range_comprehension |= tr.uses_range_comprehension
        for callee in sorted(tr.called - {name}):
            visit(callee, stack + (name,))
        done[name] = (path, fn.name, text)

    visit(function, ())
    helpers = [NAMED_ERRORS_HEADER + NAMED_ERRORS] if named_errors else []
    if uses_stepped_slice:
        helpers.append(STEPPED_SLICE)
    if uses_dict_insert:
        helpers.append(DICT_INSERT)
    if uses_dict_equal:
        helpers.append(DICT_EQUAL)
    if uses_range_comprehension:
        helpers.append(RANGE_COMPREHENSION)
    return "\n\n".join([*helpers, *(text for _, _, text in done.values())]), done


def translate_snapshot(snap: Snapshot, sig: Signature) -> LeanModel:
    text, _ = translate_snapshot_with_components(snap, sig)
    return LeanModel(function=snap.function, text=text, provenance="py2lean", translator_version=VERSION,
                     source_revision=snap.revision).finalize()
