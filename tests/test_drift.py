from typer.testing import CliRunner

from attest.cli import app
from attest.drift import DriftReview
from attest.pysource import signature_of
from attest.records import Clause, Contract, Decision
from attest.store import Store


def setup_case(tmp_path):
    source = tmp_path / "identity.py"
    source.write_text("def f(x: int) -> int:\n    return x\n", encoding="utf-8")
    signature = signature_of(source.read_text(encoding="utf-8"), "f")
    original = Contract(function="f", signature=signature, post=[
        Clause(id="c1", english="Return the input", lean="result == x")]).finalize()
    next_ = original.model_copy(update={"pre": [Clause(id="p1", english="Accept nonnegative inputs",
                                                        lean="decide (x >= 0)")]}).finalize()
    store = Store(tmp_path)
    store.save_contract(original, approved=True, source=source)
    candidate = tmp_path / "candidate.json"
    candidate.write_text(next_.model_dump_json(), encoding="utf-8")
    return store, original, source, candidate


def test_drift_stages_a_domain_change_and_requires_exact_source_at_approval(tmp_path):
    store, old, source, candidate = setup_case(tmp_path)
    runner = CliRunner()
    target = f"{source}::f"
    args = ["drift", target, "--candidate", str(candidate), "--json"]
    staged = runner.invoke(app, args)
    assert staged.exit_code == 0, staged.output
    review = DriftReview.model_validate_json(staged.stdout)
    assert review.delta.domain_lost and store.approved_contract("f").revision == old.revision

    source.write_text(source.read_text(encoding="utf-8") + "\n# edited between review and approval\n", encoding="utf-8")
    stale = runner.invoke(app, ["drift", target, "--accept", review.id])
    assert stale.exit_code == 2 and "source changed" in stale.output

    fresh = DriftReview.model_validate_json(runner.invoke(app, args).stdout)
    approved = runner.invoke(app, ["drift", target, "--accept", fresh.id])
    assert approved.exit_code == 0, approved.output
    assert store.approved_contract("f").revision == fresh.candidate.revision


def test_drift_exposes_a_conflict_with_a_saved_decision(tmp_path):
    store, old, source, candidate = setup_case(tmp_path)
    store.save_decision(Decision(id="signed", function="f", question="Accept negative integers?", args=[-1],
                                 accepted=[-1], scope="example"))
    target = f"{source}::f"
    runner = CliRunner()
    staged = runner.invoke(app, ["drift", target, "--candidate", str(candidate), "--json"])
    assert staged.exit_code == 2, staged.output
    review = DriftReview.model_validate_json(staged.stdout)
    assert any("reject this input" in problem for problem in review.problems)
    rejected = runner.invoke(app, ["drift", target, "--accept", review.id])
    assert rejected.exit_code == 2 and store.approved_contract("f").revision == old.revision
