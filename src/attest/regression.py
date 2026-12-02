"""Export a reproduced case as a standalone pytest regression."""

from __future__ import annotations

import json
import keyword
from pathlib import Path
from typing import Any

from .evidence.engine import _key
from .lean.oracle import Oracle
from .pipeline import contract_with_decisions
from .pytypes import PyType, parse_type, to_python
from .records import sha
from .store import Store
from .workflow import reproduce


SHAPE = '''def _typed(value):
    if type(value) is list or type(value) is tuple:
        return type(value), [_typed(item) for item in value]
    if type(value) is dict:
        return dict, [(_typed(key), _typed(item)) for key, item in value.items()]
    if is_dataclass(value) and not isinstance(value, type):
        return type(value), [_typed(getattr(value, field.name)) for field in fields(value)]
    return type(value), value
'''


def _identifier(name: str) -> bool:
    return name.isidentifier() and not keyword.iskeyword(name)


def _literal(kind: PyType, value: Any) -> str:
    def constructor(record: PyType, args: tuple) -> _Record:
        if not _identifier(record.name):
            raise ValueError("invalid record class name")
        return _Record(record.name, args)

    return repr(to_python(kind, value, constructor))


class _Record:
    def __init__(self, name: str, args: tuple):
        self.name = name
        self.args = args

    def __repr__(self) -> str:
        return f"_target.{self.name}({', '.join(repr(arg) for arg in self.args)})"


def export_test(store: Store, path: Path, function: str, args: list[Any], *, module: str,
                destination: Path, expected_json: str | None = None) -> dict:
    if not _identifier(function) or not all(_identifier(part) for part in module.split(".")):
        raise ValueError("give a valid Python import module and function")
    saved = store.approved_contract(function, source=path)
    if saved is None:
        raise ValueError("the function must have an approved contract for this source file")
    contract = contract_with_decisions(saved, store.decisions(function))
    case = reproduce(store, path, function, args)
    if case["contract_revision"] != contract.revision:
        raise ValueError("the approved requirements changed during reproduction")
    if case["status"] != "violation" or case["error"] or case["timeout"]:
        raise ValueError("export requires a reproduced in-domain violation with a definite outcome")
    examples = [e for e in contract.examples if _key(e.args) == _key(args)]
    confirmed = next((e.accepted for e in examples if e.source in {"user", "decision", "test"} and e.accepted), [])
    candidates = [json.loads(expected_json)] if expected_json is not None else confirmed
    if not candidates:
        raise ValueError("give the maintainer-confirmed result with --expect, or save a confirmed example first")
    if any(e.out_of_domain or not e.accepted for e in examples):
        raise ValueError("an approved example marks this input as outside the domain")
    kind = parse_type(contract.signature.returns)
    unique = {_key(out): out for out in candidates}
    for out in unique.values():
        to_python(kind, out)
    allowed_by_examples = {key: out for key, out in unique.items()
                           if all(any(key == _key(v) for v in e.accepted) for e in examples)}
    oracle = Oracle(contract, None, store.build)
    verdicts = oracle.evaluate([(args, out, False) for out in allowed_by_examples.values()])
    allowed = [out for out, verdict in zip(allowed_by_examples.values(), verdicts, strict=True)
               if verdict.in_domain and not verdict.error and not verdict.failed
               and set(verdict.clauses) == {c.id for c in contract.post}]
    if not allowed:
        raise ValueError("the confirmed result must satisfy the entire approved contract")
    argument_code = ", ".join(_literal(parse_type(param.py_type), arg)
                              for param, arg in zip(contract.signature.params, args, strict=True))
    expected = [_literal(kind, out) for out in allowed]
    test_id = sha([module, function, args, contract.revision, allowed])[:8]
    lines = [f"# Attest regression from approved contract {contract.revision}."]
    scalar = kind.kind in ("int", "bool", "str")
    if not scalar:
        lines.extend(["from dataclasses import fields, is_dataclass", ""])
    lines.extend([f"import {module} as _target", "", ""])
    if not scalar:
        lines.extend([SHAPE.rstrip(), "", ""])
    lines.extend([f"def test_{function}_{test_id}():", f"    actual = _target.{function}({argument_code})"])
    if scalar:
        lines.append(f"    assert type(actual) is {kind.kind}")
        lines.append(f"    assert actual in ({', '.join(expected)},)" if len(expected) > 1
                     else f"    assert actual == {expected[0]}")
    else:
        lines.append(f"    assert _typed(actual) in [_typed(value) for value in [{', '.join(expected)}]]"
                     if len(expected) > 1 else f"    assert _typed(actual) == _typed({expected[0]})")
    with destination.open("x", encoding="utf-8", newline="\n") as file:
        file.write("\n".join(lines) + "\n")
    return {**case, "pytest": str(destination.resolve()), "expected": allowed}
