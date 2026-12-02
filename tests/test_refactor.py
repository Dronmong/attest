import subprocess
from pathlib import Path

import pytest
from typer.testing import CliRunner

from attest.cli import app
from attest.evidence.engine import EvidenceConfig
from attest.lean.loop_proofs import plan_for
from attest.lean.prover import check_attempt
from attest.pysource import signature_of
from attest.pytypes import Domain
from attest.records import Clause, Contract
from attest.refactor import RefactorResult, compare
from attest.store import Store
from attest.workflow import make_model, snapshot_of, standalone_verify


def test_refactor_proves_equivalence_under_an_approved_precondition(tmp_path):
    old = tmp_path / "old.py"
    new = tmp_path / "new.py"
    original = "def f(x: int) -> int:\n    return x\n"
    old.write_text(original, encoding="utf-8")
    new.write_text("def f(x: int) -> int:\n    return 0 if x < 0 else x\n", encoding="utf-8")
    store = Store(tmp_path)
    contract = Contract(function="f", signature=signature_of(original, "f"), post=[], pre=[
        Clause(id="p1", english="Nonnegative input", lean="decide (x >= 0)")]).finalize()
    store.save_contract(contract, approved=True)
    invoked = CliRunner().invoke(app, ["refactor", f"{old}::f", f"{new}::f", "--int-range", "2",
                                       "--random-n", "0", "--json"])
    assert invoked.exit_code == 0, invoked.output
    report = RefactorResult.model_validate_json(invoked.stdout)
    assert report.verdict == "equivalent" and report.checked == 3 and report.excluded == 2
    assert report.proof is not None and report.proof.status == "proved"
    assert Path(report.proof_file).is_file()


def test_refactor_returns_a_cpython_witness_when_results_diverge(tmp_path):
    old, new = tmp_path / "old.py", tmp_path / "new.py"
    old.write_text("def f(x: int) -> int:\n    return 1 // x\n", encoding="utf-8")
    new.write_text("def f(x: int) -> int:\n    return 0 if x == 0 else 1 // x\n", encoding="utf-8")
    report = compare(Store(tmp_path), old, new, "f", cfg=EvidenceConfig(domain=Domain(-1, 1), random_cases=0))
    assert report.verdict == "changed" and report.proof is None
    assert report.witness is not None and report.witness.args == [0]
    assert report.witness.before_error == "ZeroDivisionError" and report.witness.after == 0


def test_refactor_checks_models_with_namespaced_dictionary_helpers(tmp_path):
    old, new = tmp_path / "old.py", tmp_path / "new.py"
    old.write_text("def f(x: int, y: int) -> bool:\n"
                   "    d = {0: x}\n"
                   "    d[1] = y\n"
                   "    return d == {1: y, 0: x}\n", encoding="utf-8")
    new.write_text("def f(x: int, y: int) -> bool:\n    return True\n", encoding="utf-8")
    report = compare(Store(tmp_path), old, new, "f", cfg=EvidenceConfig(domain=Domain(-1, 1), random_cases=0))
    assert report.verdict == "equivalent", report.model_dump_json(indent=2)
    assert report.proof is not None and report.proof.status == "proved"


def test_refactor_compares_models_across_error_representations(tmp_path):
    old, new = tmp_path / "old.py", tmp_path / "new.py"
    old.write_text("def f(x: int) -> int:\n    return {'position': x}['position']\n", encoding="utf-8")
    new.write_text("def f(x: int) -> int:\n    return x\n", encoding="utf-8")
    report = compare(Store(tmp_path), old, new, "f", cfg=EvidenceConfig(domain=Domain(-1, 1), random_cases=0))
    assert report.verdict == "equivalent", report.model_dump_json(indent=2)
    assert report.proof is not None and report.proof.status == "proved"


def test_loop_induction_proves_filter_map_and_does_not_certify_a_changed_result(tmp_path):
    old, new = tmp_path / "old.py", tmp_path / "new.py"
    loop = ("def scale(values: list[int]) -> list[int]:\n"
            "    out: list[int] = []\n"
            "    for item in values:\n"
            "        if item > 0:\n"
            "            out.append(item * 3 + 2)\n"
            "    return out\n")
    comprehension = ("def scale(values: list[int]) -> list[int]:\n"
                     "    return [item * 3 + 2 for item in values if item > 0]\n")
    old.write_text(loop, encoding="utf-8")
    new.write_text(comprehension, encoding="utf-8")
    expected = "((values.filter (fun z => decide (z > 0))).map (fun z => z * 3 + 2))"
    contract = Contract(function="scale", signature=signature_of(loop, "scale"), post=[
        Clause(id="c1", english="Scale positives", lean=f"result == {expected}")]).finalize()
    approved = tmp_path / "approved.json"
    approved.write_text(contract.model_dump_json(), encoding="utf-8")
    store = Store(tmp_path)
    cfg = EvidenceConfig(domain=Domain(-2, 2, 2), random_cases=0)
    verified = standalone_verify(store, old, "scale", contract_path=approved, use_agent=False, cfg=cfg)
    assert verified.result.verdict == "verified", verified.result.model_dump_json()
    assert verified.result.proofs[0].method == "automatic loop induction"

    equivalent = compare(store, old, new, "scale", cfg=cfg)
    assert equivalent.verdict == "equivalent", equivalent.model_dump_json()
    assert equivalent.proof and equivalent.proof.method == "equivalence with loop induction"
    new.write_text(comprehension.replace("item > 0", "item >= 0"), encoding="utf-8")
    changed = compare(store, old, new, "scale", cfg=cfg)
    assert changed.verdict == "changed" and changed.proof is None
    assert changed.witness is not None and changed.witness.args == [[0]] and changed.witness.after == [2]

    unsound = contract.model_copy(update={"post": [Clause(id="c1", english="Every list gives an empty result",
                                                          lean="result == []")]})
    snapshot = snapshot_of(old, "scale")
    model, _ = make_model(snapshot, contract, None, True)
    plan = plan_for(snapshot, model, unsound)
    assert plan is not None
    assert not check_attempt(unsound, model, plan.attempt(unsound, "c1"), store.build, timeout=20).ok


@pytest.mark.parametrize("element, output, value, predicate, lean", [
    ("int", "int", "item * item", "", "items.map (fun n => n * n)"),
    ("str", "str", 'item + "!"', "len(item) <= 2",
     '(items.filter (fun x => decide (x.length <= 2))).map (fun x => x ++ "!")'),
    ("list[int]", "int", "len(item)", "len(item) > 0",
     '(items.filter (fun x => decide (x.length > 0))).map (fun x => (x.length : Int))'),
])
def test_loop_induction_normalizes_accumulator_clauses(tmp_path, element, output, value, predicate, lean):
    file = tmp_path / "mapped.py"
    body = f"        if {predicate}:\n            " if predicate else "        "
    src = (f"def mapped(items: list[{element}]) -> list[{output}]:\n"
           f"    output: list[{output}] = []\n"
           f"    for item in items:\n{body}output.append({value})\n    return output\n")
    file.write_text(src, encoding="utf-8")
    contract = Contract(function="mapped", signature=signature_of(src, "mapped"), post=[
        Clause(id="c1", english="Transform the selected elements in order", lean=f"result == ({lean})")])
    p = tmp_path / "contract.json"
    p.write_text(contract.model_dump_json(), encoding="utf-8")
    result = standalone_verify(Store(tmp_path), file, "mapped", contract_path=p, use_agent=False,
                               cfg=EvidenceConfig(domain=Domain(-1, 1, 1), random_cases=0)).result
    assert result.verdict == "verified", result.model_dump_json()
    assert result.proofs[0].method == "automatic loop induction"


def test_ci_checks_the_base_contract_even_when_the_branch_narrows_it(tmp_path, monkeypatch):
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    source = tmp_path / "logic.py"
    original = "def f(x: int) -> int:\n    return x\n"
    source.write_text(original, encoding="utf-8")
    store = Store(tmp_path)
    base = Contract(function="f", signature=signature_of(original, "f"), post=[]).finalize()
    store.save_contract(base, approved=True, source=source)
    for args in (["init", "-q"], ["add", "--", "logic.py", ".attest/contracts"],
                 ["-c", "user.name=Attest Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "base"]):
        subprocess.run(["git", *args], cwd=tmp_path, check=True, capture_output=True)

    narrowed = base.model_copy(update={"pre": [Clause(id="p1", english="Nonnegative", lean="decide (0 <= x)")]})
    store.save_contract(narrowed.finalize(), approved=True, source=source)
    source.write_text("def f(x: int) -> int:\n    return 0 if x < 0 else x\n", encoding="utf-8")
    invoked = CliRunner().invoke(app, ["ci", "--repo", str(tmp_path), "--refactor-base", "HEAD", "--random-n", "0"])
    assert invoked.exit_code == 1, invoked.output
    summary = (store.root / "ci-summary.md").read_text(encoding="utf-8")
    assert "Refactor equivalence" in summary and "`f` · changed" in summary
    assert "before and `0` after" in summary
