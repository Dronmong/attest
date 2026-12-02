"""Differential tests: every translated model must agree with CPython, including raised exceptions."""

from __future__ import annotations

import textwrap
from pathlib import Path

import pytest

from attest.evidence.engine import Evidence, EvidenceConfig
from attest.pysource import signature_of
from attest.pytypes import Domain, exhaustive, fit_domain, parse_type, random_cases, show_args
from attest.records import Clause, Contract, Snapshot
from attest.translate import py2lean

PROGRAMS = {
    "floor_ops": """
        def f(a: int, b: int) -> int:
            return a // b + 10 * (a % b)
    """,
    "literal_div": """
        def f(a: int) -> int:
            return (a // 3) * 100 + a % 3 + (-a) // 2
    """,
    "neg_index": """
        def f(xs: list[int], i: int) -> int:
            return xs[i] + xs[-1]
    """,
    "while_break_continue": """
        def f(n: int) -> int:
            total = 0
            i = 0
            while True:
                i += 1
                if i > n:
                    break
                if i % 2 == 0:
                    continue
                total += i
            return total
    """,
    "for_range_step": """
        def f(a: int, b: int) -> int:
            acc = 0
            for i in range(a, b, 2):
                acc = acc * 3 + i
            for j in range(b, a, -3):
                acc -= j
            return acc
    """,
    "range_comprehension_signed_filtered": """
        def f(a: int, b: int, step: int) -> list[int]:
            return [30 // i for i in range(a % 11 - 5, b % 11 - 5, step)
                    if i != 0 and 3 // i < 4]
    """,
    "range_comprehension_stops_on_first_error": """
        def f(n: int) -> list[int]:
            return [1 // i for i in range(n + 1000000000000000000)]
    """,
    "range_comprehension_evaluates_bounds_before_step": """
        def f(flag: bool, d: dict[int, int], step: int) -> list[int]:
            return [d[i] // i for i in range(flag, d[1] % 7, step) if i != 0]
    """,
    "range_comprehension_target_can_be_named_range": """
        def f(n: int) -> list[int]:
            return [range for range in range(n % 5)]
    """,
    "for_list_early_return": """
        def f(xs: list[int], t: int) -> int:
            for x in xs:
                if x == t:
                    return 1
                if x > t:
                    return -1
            return 0
    """,
    "nested_loops": """
        def f(xs: list[int]) -> int:
            count = 0
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    if xs[i] > xs[j]:
                        count += 1
            return count
    """,
    "append_local": """
        def f(xs: list[int]) -> list[int]:
            out: list[int] = []
            for x in xs:
                if x % 2 == 0:
                    out.append(x * x)
            return out
    """,
    "tuples": """
        def f(p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
            a, b = p
            c, d = q[0], q[1]
            a, b = b, a
            return (a + c, max(b, d) - min(a, d))
    """,
    "chained_compare_bools": """
        def f(a: int, b: int, c: int) -> bool:
            ok = a < b <= c
            return ok and not (a == c) or b != 0
    """,
    "raise_value_error": """
        def f(x: int) -> int:
            if x < 0:
                raise ValueError("negative")
            return abs(x - 3) + sum([x, 1, 2])
    """,
    "while_indexing": """
        def f(xs: list[int], target: int) -> int:
            lo, hi = 0, len(xs)
            while lo < hi:
                mid = (lo + hi) // 2
                if xs[mid] < target:
                    lo = mid + 1
                else:
                    hi = mid
            return lo
    """,
    "membership_sorted": """
        def f(xs: list[int], v: int) -> list[int]:
            if v in xs:
                return sorted(xs)
            return xs + [v]
    """,
    "direct_recursion": """
        def f(n: int) -> int:
            if n < 0:
                raise ValueError("negative")
            if n == 0:
                return 1
            return n * f(n - 1)
    """,
    "recursive_callee": """
        def tree_size(n: int) -> int:
            if n < 2:
                return 1
            return tree_size(n // 2) + tree_size(n // 3) + 1

        def f(n: int) -> int:
            return tree_size(n) + 2
    """,
    "string_slice_and_index": r"""
        def f(s: str, i: int) -> str:
            if not s:
                return "\x00"
            return s[i] + s[-2:] + "é😀"
    """,
    "string_length_and_ordering": """
        def f(a: str, b: str) -> bool:
            if a and b:
                return len(a + b) == len(a) + len(b) and a < b
            return not a
    """,
    "stepped_lists": """
        def f(xs: list[int], start: int, stop: int, step: int) -> list[int]:
            return xs[start:stop:step]
    """,
    "stepped_strings": """
        def f(s: str, step: int) -> str:
            return s[None:None:step] + s[:-1:-1] + s[True:None:None]
    """,
    "fallible_comprehension": """
        def f(xs: list[int], ys: list[int]) -> list[int]:
            return [90 // ys[i] for i in xs if i >= 0 and i < len(ys) if ys[i] >= 0]
    """,
    "fallible_comprehension_filter_order": """
        def f(xs: list[int]) -> list[int]:
            return [100 // n for n in xs if not (n < 0 and 100 // (n + 1) == 0) if n != 0]
    """,
    "dictionary_literal_and_iteration": """
        def f(x: int) -> list[tuple[int, int]]:
            d = {x: 1, 2: 5, x: 8, 3: 9}
            return list(d.items())
    """,
    "dictionary_round_trip": """
        def f(d: dict[str, int], k: str) -> dict[str, int]:
            if k in d:
                return d
            return {k: d.get("x", 30) + len(d)}
    """,
    "dictionary_ordered_views": """
        def f(d: dict[bool, int]) -> list[int]:
            out: list[int] = []
            for key in d:
                if key:
                    out.append(d.get(key, -1))
            return out + list(d.values())
    """,
    "dictionary_comparison": """
        def f(a: dict[int, int], b: dict[int, int]) -> tuple[bool, bool, bool, bool, bool]:
            return a == b, a != b, {} == a, b == {}, a == b == {1: 5, 2: 3, 1: 2}
    """,
    "dictionary_local_updates": """
        def f(xs: list[int]) -> list[tuple[int, int]]:
            counts: dict[int, int] = {}
            for x in xs:
                counts[x] = counts.get(x, 0) + 1
            return list(counts.items())
    """,
    "dictionary_assignment_evaluation_order": """
        def f(xs: list[int], n: int) -> dict[int, int]:
            d: dict[int, int] = {}
            d[xs[n]] = 1 // n
            return d
    """,
    "dictionary_subscript_and_list_error": """
        def f(d: dict[int, int], n: int, xs: list[int]) -> int:
            if n < 0:
                return xs[d[-n]]
            return d[n]
    """,
    "dictionary_subscript_callee": """
        def item(d: dict[str, int], key: str) -> int:
            return d[key]

        def f(d: dict[str, int], keys: list[str]) -> list[int]:
            return [item(d, key) for key in keys if key in d or len(d) > 2]
    """,
    "recursive_dictionary_subscript": """
        def f(d: dict[int, int], n: int) -> int:
            if n <= 0:
                return d[0]
            return f(d, n - 1) + d[n]
    """,
    "named_key_error_argument_order": """
        def f(x: int) -> int:
            if x >= 0:
                raise KeyError(1 // x)
            return x
    """,
    "wide_tuple_round_trip": """
        def f(rows: list[tuple[int, bool, tuple[str, bool, int]]]) -> list[tuple[int, bool, tuple[str, bool, int]]]:
            return rows[::-1]
    """,
    "dynamic_range_step": """
        def f(start: int, stop: int, step: int) -> list[int]:
            out: list[int] = []
            for i in range(start, stop, step):
                out.append(i)
            return out
    """,
    "dynamic_range_step_evaluation_order": """
        def f(xs: list[int], n: int) -> int:
            out = 0
            for i in range(xs[n], 1 // n, n):
                out += i
            return out
    """,
    "frozen_record_io": """
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Point:
            x: int
            y: int

        def f(p: Point, delta: int) -> Point:
            q: Point = Point(p.x + delta, p.y)
            return q
    """,
    "frozen_record_nested_products": """
        from __future__ import annotations
        import dataclasses as data

        @data.dataclass(frozen=True)
        class Count:
            value: int

        @data.dataclass(frozen=True)
        class Row:
            count: Count
            active: bool
            label: str

        def f(rows: list[Row]) -> list[Row]:
            return [Row(Count(row.count.value + 1), row.active, row.label) for row in rows if row.active]
    """,
}


@pytest.mark.parametrize("name", sorted(PROGRAMS))
def test_model_matches_cpython(name, tmp_path):
    src = textwrap.dedent(PROGRAMS[name]).strip() + "\n"
    f = tmp_path / "prog.py"
    f.write_text(src, encoding="utf-8")
    sig = signature_of(src, "f")
    snap = Snapshot(path=str(f), function="f", source=src).finalize()
    model = py2lean.translate_snapshot(snap, sig)
    contract = Contract(function="f", signature=sig, post=[Clause(id="c1", english="anything", lean="true")]).finalize()
    cfg = EvidenceConfig(domain=Domain(-5, 5, 3), random_cases=300, seed=11, exhaustive_cap=6000, max_abs=200)
    ev = Evidence(contract, f, model, Path(".attest/build/test-translator"), cfg)
    bounded, _ = exhaustive(ev.types, fit_domain(ev.types, cfg.domain, cfg.exhaustive_cap), cap=cfg.exhaustive_cap)
    ev.evaluate(random_cases(ev.types, cfg.random_cases, cfg.seed, cfg.max_abs) + bounded)
    tc = ev.translation_check()
    assert tc is not None and tc.cases > 50
    assert tc.agreed == tc.cases, f"mismatches: {tc.mismatches}\n\n{model.text}"


@pytest.mark.parametrize("src,needle", [
    ("def f(x: float) -> float:\n    return x\n", "float"),
    ("def f(xs: list[int]) -> int:\n    xs.append(1)\n    return 0\n", "mutating the parameter"),
    ("def f(x: int) -> int:\n    out = [x]\n    alias = out\n    out.append(1)\n    return len(alias)\n", "may be aliased"),
    ("def f(xs: list[int]) -> list[int]:\n    out: list[int] = xs\n    out += [1]\n    return xs\n", "may mutate a shared list"),
    ("def f(x: int) -> int:\n    return x / 2\n", "true division"),
    ("def f(xs: list[int]) -> int:\n    return len({x for x in xs})\n", "comprehensions"),
    ("def f(x: int) -> int:\n    if x > 0:\n        return 1\n", "end without returning"),
    ("def f(n: int) -> int:\n    for i in range(n):\n        n = f(i)\n    return n\n", "recursion combined with loops"),
    ("def f(n: int) -> int:\n    return g(n)\ndef g(n: int) -> int:\n    return f(n)\n", "mutual recursion"),
    ("def f(n: int) -> int:\n    x = f(n - 1)\n    f = 0\n    return x\n", "calling a local variable"),
    (r'def f(x: str) -> str:' + '\n    return "\\ud800"\n', "Unicode surrogate"),
    ("def f(xs: list[int], j: int) -> list[int]:\n    return [i for i in xs if 0 < i < xs[j]]\n", "after the first comparison"),
    ("range = 0\ndef f(x: int) -> list[int]:\n    return [i for i in range(x)]\n", "shadowed range"),
    ("def f(range: int) -> list[int]:\n    return [i for i in range(2)]\n", "shadowed range"),
    ("def f(d: dict[int, int]) -> int:\n    return d['wrong']\n", "declared key type"),
    ("def f(d: dict[int, int]) -> bool:\n    return d == {True: 2}\n", "matching scalar types"),
    ("def f(d: dict[int, int]) -> int:\n    d[0] = 1\n    return len(d)\n", "shared with the caller"),
    ("def f(x: int) -> int:\n    d = {0: x}\n    alias = d\n    d[1] = x\n    return len(alias)\n", "may be aliased"),
    ("def f(x: int) -> int:\n    d = {0: x}\n    for i in d:\n        d[1] = i\n    return len(d)\n", "active iterator"),
    ("def f(d: dict[int, list[int]]) -> int:\n    return 0\n", "dictionary keys and values"),
    ("from dataclasses import dataclass\n@dataclass\nclass Box:\n    n: int\n"
     "def f(x: Box) -> int:\n    return x.n\n", "Box"),
])
def test_unsupported_is_reported(src, needle):
    with pytest.raises(Exception) as e:
        sig = signature_of(src, "f")
        py2lean.translate_source(src, "f", sig)
    assert needle in str(e.value)


def test_dictionary_wire_requires_unique_keys(tmp_path):
    from attest.lean.oracle import Oracle
    source = "def f(d: dict[int, int]) -> int:\n    return len(d)\n"
    sig = signature_of(source, "f")
    contract = Contract(function="f", signature=sig, post=[Clause(id="c1", english="Any output", lean="true")])
    args = [[[1, 2], [1, 3]]]
    verdict = Oracle(contract, None, tmp_path).evaluate([(args, 1, False)])[0]
    assert verdict.error == "dictionary wire values must have unique keys"
    t = parse_type(sig.params[0].py_type)
    assert t.contains_dict
    assert show_args("f", [[[2, 4], [1, 3]]], [t]) == "f({2: 4, 1: 3})"


@pytest.mark.parametrize("body, returns, lean, tactic", [
    ("[x][::-1]", "list[int]", "decide (result = [x])", "simp [model, c1, attestSteppedSlice]"),
    ("list({3: x, 1: 0, 3: x + 1}.items())", "list[tuple[int, int]]",
     "decide (result = [(3, x + 1), (1, 0)])", "simp [model, c1, attestDictInsert]"),
    ("[10 // n for n in [0] if n != 0]", "list[int]", "decide (result = [])", "rfl"),
    ("[i for i in range(x, x + 1)]", "list[int]", "result == [x]",
     "have h : x + 1 - x = 1 := by omega\n"
     "simp [model, c1, attestRangeComprehension, attestRangeFilterMap, h]"),
    ("{'value': x, 'other': 9}['value']", "int", "result == x",
     "simp [model, c1, attestDictGet, attestDictInsert, attestModelSat]"),
])
def test_extended_translations_can_be_proved(body, returns, lean, tactic, tmp_path):
    from attest.lean.prover import check_attempt
    from attest.lean.templates import ProofAttempt

    src = f"def f(x: int) -> {returns}:\n    return {body}\n"
    sig = signature_of(src, "f")
    model = py2lean.translate_snapshot(Snapshot(path="f.py", function="f", source=src).finalize(), sig)
    contract = Contract(function="f", signature=sig, post=[Clause(id="c1", english="Expected result", lean=lean)])
    checked = check_attempt(contract, model, ProofAttempt("c1", tactic), tmp_path)
    assert checked.ok, checked.errors or checked.rejected


def test_frozen_record_signature_and_projection_can_be_proved(tmp_path):
    import json

    from attest.coordinator import Task
    from attest.questions import SimulatedUser
    from attest.records import LeanModel
    from attest.report.certificate import pack, replay
    from attest.store import Store
    from attest.workflow import standalone_verify

    src = "from dataclasses import dataclass\n@dataclass(frozen=True)\nclass Point:\n    x: int\n    y: int\n"
    src += "def f(p: Point) -> int:\n    return p.x + p.y\n"
    sig = signature_of(src, "f")
    assert sig.render() == "def f(p: Point) -> int"
    assert "Point(x: int, y: int)" in sig.record_context()
    contract = Contract(function="f", signature=sig, post=[
        Clause(id="c1", english="Sum the coordinates", lean="result == p.1 + p.2")]).finalize()
    project = tmp_path / "project"
    project.mkdir()
    source = project / "point.py"
    source.write_text(src, encoding="utf-8")
    (tmp_path / "brief.md").write_text("Add the coordinates.", encoding="utf-8")
    task = tmp_path / "task.json"
    task.write_text(json.dumps({"task_id": "coords", "brief": "brief.md", "target_file": "point.py", "function": "f",
                                "signature": sig.render(), "project": "project"}), encoding="utf-8")
    assert Task.load(task).signature == sig
    assert SimulatedUser(source, "f")._intended(contract, [[4, 5]]) == 9

    saved = tmp_path / "points.json"
    saved.write_text(contract.model_dump_json(), encoding="utf-8")
    store = Store(tmp_path / "verification")
    out = standalone_verify(store, source, "f", contract_path=saved, use_agent=False,
                            cfg=EvidenceConfig(domain=Domain(-1, 1), random_cases=10))
    assert out.result.verdict == "verified", out.result.model_dump_json(indent=2)
    archive = tmp_path / "point.zip"
    pack(store.repo / out.result.certificate, archive)
    replayed = replay(archive, store.build, strict_translation=True)
    assert replayed.ok and any("regenerated the same" in line for line in replayed.lines), replayed.lines

    certificate = store.repo / out.result.certificate
    model_path = certificate / "model.json"
    model = LeanModel.model_validate_json(model_path.read_text(encoding="utf-8"))
    model.text += "\n-- Retained model from a different translator revision\n"
    model_path.write_text(model.finalize().model_dump_json(), encoding="utf-8")
    manifest_path = certificate / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest["model_revision"] = model.revision
    manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
    different = replay(certificate, store.build, strict_translation=True)
    assert not different.ok and any("frozen model differs" in line for line in different.lines), different.lines
