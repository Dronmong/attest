"""Regulated assumptions: every way to cheat with an assumption must be rejected."""

from __future__ import annotations

from pathlib import Path

import pytest

from attest import assumptions as asm
from attest.lean import gate, prover
from attest.lean.templates import Assumption, ProofAttempt
from attest.records import Contract, LeanModel, ProofResult, Result, Snapshot, sha
from attest.report.certificate import replay, write_certificate

FIX = Path(__file__).resolve().parents[1] / "fixtures" / "clamp_nonnegative"
WORK = Path(".attest/build/test-assumptions")


def test_rejects_mentioning_the_model():
    g = asm.scope_gate("∀ (x : Int), AttestTask.model x = .ok x", {"model", "pre", "c1"})
    assert not g.ok and "model" in g.detail


def test_rejects_loop_helpers():
    g = asm.scope_gate("∀ (a b : Int), loop_3 a b = loop_3 b a", {"model"})
    assert not g.ok


@pytest.mark.parametrize("stmt", [
    "∀ (f : Int → Int) (x : Int), f x = x",          # quantifies over functions
    "∀ (P : Prop), P",                                # quantifies over propositions
    "∀ (x : Int), ∃ (y : Int), y > x",                # nested quantifier
    "True",                                           # not a ∀-statement over data
])
def test_rejects_non_first_order(stmt):
    with pytest.raises(gate.GateError):
        asm.parse(stmt)


def test_rejects_cheaply_provable():
    g = asm.cheap_gate("∀ (a b : Int), a + b = b + a", WORK)
    assert not g.ok


def test_testing_refutes_false_statements():
    g = asm.test_gate("∀ (a b : Int), a * b ≤ a + b", WORK, cases=400)
    assert not g.ok and "counterexample" in g.detail


def test_testing_accepts_true_statements():
    g = asm.test_gate("∀ (xs : List Int), (xs.mergeSort (fun a b => decide (a ≤ b))).length = xs.length", WORK, cases=300)
    assert g.ok, g.detail


def test_full_gate_chain_rejects_false_before_review(tmp_path):
    reg = asm.Registry(tmp_path)
    rec, msg = asm.propose(reg, "∀ (a : Int), a * a > a", "squares grow", {"model"}, WORK, tmp_path / "cache",
                           asm.deny_all, replay=True)
    assert rec.status in ("refuted", "rejected") and "rejected" in msg


def test_theorem_with_assumption_is_labelled_and_checked():
    """An approved assumption appears as a hypothesis; the proof is checked and reports it."""
    c = Contract.model_validate_json((FIX / "contract.json").read_text(encoding="utf-8")).finalize()
    m = LeanModel(function="clamp_nonnegative", text=(FIX / "reference_model.lean").read_text(encoding="utf-8"),
                  provenance="hand-written").finalize()
    a = Assumption("A_test01", "∀ (x : Int), x < 0 ∨ 0 ≤ x")
    att = ProofAttempt("c1", "unfold model c1\nsplit <;> simp_all <;> omega", assumptions=[a])
    oc = prover.check_attempt(c, m, att, WORK)
    assert oc.ok and oc.assumptions == ["A_test01"]
    assert "axiom" not in oc.file.read_text(encoding="utf-8").replace("#print axioms", "")


def test_unapproved_assumption_cannot_be_used(tmp_path):
    from attest.agents.proof import run_proof_agent  # noqa: F401  (resolve() is exercised through the registry)
    reg = asm.Registry(tmp_path)
    reg.save(asm.AssumptionRecord(id="A_pending", statement="∀ (x : Int), x = x", status="pending"))
    assert reg.get("A_pending").status != "approved"
    assert [r.id for r in reg.approved()] == []


def test_discharge_upgrades_the_checked_theorem_at_replay(tmp_path):
    registry_root = tmp_path / ".attest"
    reg = asm.Registry(registry_root)
    stmt = "∀ (x : Int), x = x"
    record = asm.AssumptionRecord(id="A_old_clamp", statement=stmt, statement_hash=sha(stmt), status="approved")
    reg.save(record)
    contract = Contract.model_validate_json((FIX / "contract.json").read_text(encoding="utf-8")).finalize()
    source = FIX / "corrected" / "math_utils.py"
    snap = Snapshot(path=str(source), function=contract.function, source=source.read_text(encoding="utf-8")).finalize()
    model = LeanModel(function=contract.function, text=(FIX / "reference_model.lean").read_text(encoding="utf-8"),
                      provenance="hand-written", source_revision=snap.revision).finalize()
    proof = ProofAttempt("c1", "unfold model c1\nsplit <;> simp_all <;> omega", assumptions=[Assumption(record.id, stmt)])
    result = Result(function=contract.function, contract_revision=contract.revision, contract_approved=True,
                    source_revision=snap.revision, proofs=[ProofResult(clause_id="c1", status="proved-assuming")])
    cert = registry_root / "certificates" / "conditional"
    write_certificate(cert, result, contract, model, snap, {"c1": proof}, [[-1], [4]])

    checked = asm.discharge(reg, record, WORK, tactics="intro x\nrfl")
    assert checked.ok, checked.detail
    upgraded = replay(cert, WORK)
    assert upgraded.ok and any("L4 kernel-checked after discharge" in line for line in upgraded.lines)

    saved = reg.get(record.id)
    saved.discharge_proof.tactics = "sorry"
    reg.save(saved)
    conditional = replay(cert, WORK)
    assert conditional.ok and any("ASSUMING A_old_clamp" in line for line in conditional.lines)
    assert not any("L4 kernel-checked after discharge" in line for line in conditional.lines)


def test_discharge_refutes_assumption_on_empty_list(tmp_path):
    reg = asm.Registry(tmp_path)
    stmt = "∀ (xs : List Int), xs ≠ []"
    record = asm.AssumptionRecord(id="A_old_lists", statement=stmt, statement_hash=sha(stmt), status="approved")
    reg.save(record)
    report = asm.discharge(reg, record, WORK, tactics="intro xs\ncontradiction")
    assert not report.ok and "counterexample" in report.detail
    assert reg.get(record.id).status == "refuted"
