"""The syntax gate and the anti-cheat checker must reject every cheating attempt."""

from __future__ import annotations

from pathlib import Path

import pytest

from attest.lean import gate, prover, templates
from attest.lean.templates import Lemma, ProofAttempt
from attest.records import Contract, LeanModel

FIX = Path(__file__).resolve().parents[1] / "fixtures" / "clamp_nonnegative"


@pytest.fixture(scope="module")
def clamp():
    c = Contract.model_validate_json((FIX / "contract.json").read_text(encoding="utf-8")).finalize()
    m = LeanModel(function="clamp_nonnegative", text=(FIX / "reference_model.lean").read_text(encoding="utf-8"),
                  provenance="hand-written").finalize()
    return c, m


# ----------------------------------------------------------------------------- gate

@pytest.mark.parametrize("text", [
    "#eval IO.FS.readFile \"secret.py\"",
    "x = 0 && (IO.FS.readFile \"a\" |>.toBaseIO |> fun _ => true)",
    "run_tac (pure ())",
    "decide (x = 0)\n#eval 1",
    "true\ndef pre (x : Int) : Bool := false",
    "@[implemented_by foo] true",
    "by native_decide",
    "sorry",
    "Lean.Elab.Command.elabCommand",
    "«end»",
    "true -- fine\n\naxiom bad : False",
    "dbg_trace \"x\"; true",
])
def test_gate_rejects_expressions(text):
    with pytest.raises(gate.GateError):
        gate.check(text, "expr")


@pytest.mark.parametrize("text", [
    "sorry",
    "admit",
    "native_decide",
    "run_tac do pure ()",
    "exact (sorryAx _ false)",
    "simp\nset_option maxHeartbeats 0 in omega",
    "omega\n#print axioms foo",
    "exact Classical.choice ⟨rfl⟩",
])
def test_gate_rejects_tactics(text):
    with pytest.raises(gate.GateError):
        gate.check(text, "tactics")


@pytest.mark.parametrize("text", [
    "decide (0 ≤ x → result = x)",
    "isSorted xs && allBefore xs result (fun v => v < target)",
    "result == (if x < 0 then 0 else x)",
])
def test_gate_accepts_plain_clauses(text):
    gate.check(text, "expr")


def test_gate_accepts_plain_tactics():
    gate.check("unfold model c1 pre\nsplit <;> simp_all <;> omega", "tactics")
    gate.check("have h : x < 0 ∨ 0 ≤ x := by omega\nrcases h with h | h <;> simp_all", "tactics")


# ----------------------------------------------------------------------------- end to end

def test_ladder_proves_clamp(clamp):
    c, m = clamp
    for cl in c.post:
        r, _ = prover.try_ladder(c, m, cl.id, Path(".attest/build/test"))
        assert r.status == "proved", r.detail
        assert set(r.axioms) <= prover.ALLOWED_AXIOMS


def test_seeded_model_is_not_provable(clamp):
    c, _ = clamp
    bad = LeanModel(function="clamp_nonnegative", provenance="hand-written",
                    text="def model (x : Int) : Except PyError Int :=\n  .ok (if x < 0 then 1 else x)").finalize()
    r, _ = prover.try_ladder(c, bad, "c2", Path(".attest/build/test"))
    assert r.status == "open"


def test_gated_cheats_are_rejected(clamp):
    c, m = clamp
    for tactics in ["sorry", "native_decide", "exact sorryAx _ false"]:
        oc = prover.check_attempt(c, m, ProofAttempt("c1", tactics), Path(".attest/build/test"))
        assert not oc.ok and oc.rejected.startswith("syntax gate"), tactics
    lemma = Lemma("helper", "False", "sorry")
    oc = prover.check_attempt(c, m, ProofAttempt("c1", "omega", [lemma]), Path(".attest/build/test"))
    assert not oc.ok and oc.rejected


# The cases below simulate a gate miss: complete files go straight to the audit.

def _file(c, m, theorem: str, prelude: str = "") -> str:
    body = templates.render_contract(c) + "\n" + m.text + "\n" + prelude + "\n" + theorem
    t = templates.theorem_type(c, c.clause("c1"), qualify=True)
    return (templates.HEADER + "namespace AttestTask\n\n" + body + "\nend AttestTask\n"
            "\n-- independent statement check\n"
            f"example : {t} :=\n  AttestTask.c1_holds\n\n#print axioms AttestTask.c1_holds\n")


def test_audit_rejects_sorry(clamp):
    c, m = clamp
    txt = _file(c, m, "theorem c1_holds (x : Int) (hpre : pre x = true) : PyResult.sat (model x) (c1 x) = true := by\n  sorry")
    oc = prover.audit_text(txt, "AttestTask.c1_holds", Path(".attest/build/test"))
    assert not oc.ok and "sorry" in oc.rejected


def test_audit_rejects_new_axiom(clamp):
    c, m = clamp
    txt = _file(c, m, "theorem c1_holds (x : Int) (hpre : pre x = true) : PyResult.sat (model x) (c1 x) = true :=\n"
                "  (cheat).elim", prelude="axiom cheat : False")
    oc = prover.audit_text(txt, "AttestTask.c1_holds", Path(".attest/build/test"))
    assert not oc.ok and "cheat" in oc.rejected


def test_audit_rejects_native_decide(clamp):
    c, m = clamp
    txt = _file(c, m, "theorem c1_holds (x : Int) (hpre : pre x = true) : PyResult.sat (model x) (c1 x) = true := by\n"
                "  have : (2 : Nat) + 2 = 4 := by native_decide\n  unfold model c1; split <;> simp_all <;> omega")
    oc = prover.audit_text(txt, "AttestTask.c1_holds", Path(".attest/build/test"))
    assert not oc.ok and "disallowed axioms" in oc.rejected


def test_audit_rejects_weaker_statement(clamp):
    c, m = clamp
    txt = _file(c, m, "theorem c1_holds (x : Int) (hpre : pre x = true) (h0 : x = 5) : "
                "PyResult.sat (model x) (c1 x) = true := by\n  subst h0; decide")
    oc = prover.audit_text(txt, "AttestTask.c1_holds", Path(".attest/build/test"))
    assert not oc.ok


def test_audit_rejects_redefined_precondition(clamp):
    c, m = clamp
    # A file whose contract was altered (pre := false) proves anything; the certificate
    # check catches this by re-rendering the frozen contract, so here the shadowing
    # definition must at least fail to elaborate next to the real one.
    txt = _file(c, m, "def pre (x : Int) : Bool := false\n"
                "theorem c1_holds (x : Int) (hpre : pre x = true) : PyResult.sat (model x) (c1 x) = true := by\n"
                "  simp [pre] at hpre")
    oc = prover.audit_text(txt, "AttestTask.c1_holds", Path(".attest/build/test"))
    assert not oc.ok
