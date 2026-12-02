"""Spec-quality signals, concrete witnesses, and their report output."""

from __future__ import annotations

import json
from pathlib import Path

from attest.evidence.engine import Evidence, EvidenceConfig
from attest.evidence.mutation import run_mutation
from attest.evidence.signals import determinacy
from attest.pipeline import verify
from attest.pytypes import Domain
from attest.records import Clause, Contract, Example, OpenQuestion, Snapshot
from attest.report.diff import diff
from attest.report.html import render

FIX = Path(__file__).resolve().parents[1] / "fixtures"
BUILD = Path(".attest/build/test-signals")


def test_mutation_flags_a_weak_contract():
    c = Contract.model_validate_json((FIX / "clamp_nonnegative" / "contract.json").read_text(encoding="utf-8"))
    weak = c.model_copy(update={"post": [c.post[0].model_copy(update={"id": "c1", "lean": "decide (0 ≤ result)",
                                                                       "english": "never negative"})],
                                "examples": []}).finalize()
    src = FIX / "clamp_nonnegative" / "corrected" / "math_utils.py"
    ev = Evidence(weak, src, None, BUILD, EvidenceConfig(domain=Domain(-6, 6, 3), random_cases=100))
    ev.run()
    rep = run_mutation(ev, src)
    assert rep.survivors, "a contract that only says 'never negative' must let some mutant through"
    assert any(s.mutated != s.original for s in rep.survivors)


def test_mutation_full_contract_catches_everything():
    c = Contract.model_validate_json((FIX / "clamp_nonnegative" / "contract.json").read_text(encoding="utf-8")).finalize()
    src = FIX / "clamp_nonnegative" / "corrected" / "math_utils.py"
    ev = Evidence(c, src, None, BUILD, EvidenceConfig(domain=Domain(-6, 6, 3), random_cases=100))
    ev.run()
    rep = run_mutation(ev, src)
    assert not rep.survivors and rep.killed > 0
    assert rep.rejected_by_clause.get("c2", 0) > 0 and rep.inconclusive == 0


def test_diff_reports_lost_inputs():
    old = Contract.model_validate_json((FIX / "insert_position" / "contract.json").read_text(encoding="utf-8"))
    j = json.loads(old.model_dump_json())
    j["pre"].append({"id": "p2", "english": "xs is not empty.", "lean": "decide (xs.length > 0)", "source": "inferred"})
    new = Contract.model_validate(j)
    d = diff(old.finalize(), new.finalize(), BUILD)
    assert d.added and d.domain_lost and d.domain_lost[0][0] == []


def test_determinacy_reports_only_unresolved_alternatives(tmp_path):
    fixture = FIX / "clamp_nonnegative"
    c = Contract.model_validate_json((fixture / "contract.json").read_text(encoding="utf-8"))
    src = fixture / "corrected" / "math_utils.py"
    cfg = EvidenceConfig(random_cases=0)
    full = Evidence(c, src, None, tmp_path, cfg)
    full.evaluate([[0], [1], [2]])
    strong = determinacy(full)
    assert strong["inputs"] == 3 and strong["alternatives"] > 3
    assert strong["ambiguous_inputs"] == 0

    c.post = [Clause(id="c1", english="Output is nonnegative.", lean="decide (0 ≤ result)")]
    c.examples = [Example(args=[0], accepted=[0, 1])]
    c.open_questions = [OpenQuestion(id="q1", question="What should happen for one?", args=[1], candidates=[])]
    weak = Evidence(c.finalize(), src, None, tmp_path, cfg)
    weak.evaluate([[0], [1], [2]])
    signal = determinacy(weak)
    assert signal["excluded_inputs"] == 2 and signal["ambiguous_inputs"] == 1
    assert signal["witnesses"] == [{"args": [2], "observed": 2, "alternative": 1}]


def test_verification_persists_behavior_clusters_and_clause_counts(tmp_path):
    fixture = FIX / "clamp_nonnegative"
    c = Contract.model_validate_json((fixture / "contract.json").read_text(encoding="utf-8"))
    c.examples = []
    c.pre = [Clause(id="p1", english="Accept inputs at least -2.", lean="decide (-2 ≤ x)")]
    src = fixture / "seeded" / "math_utils.py"
    snap = Snapshot(path=str(src), function=c.function, source=src.read_text(encoding="utf-8")).finalize()
    cfg = EvidenceConfig(domain=Domain(-3, 1), random_cases=0, check_determinacy=True)
    out = verify(src, snap, c.finalize(), None, approved=True, build_root=tmp_path, cfg=cfg, prove=False)
    gap = out.result.signals["behavior_gap"]
    assert (gap["inputs"], gap["violation"], gap["out_of_domain"]) == (5, 2, 1)
    assert gap["clusters"] == [{"kind": "violation", "failed_clauses": ["c2"], "detail": "", "count": 2,
                                "args": [-2], "output": 1}]
    assert out.result.signals["clauses"] == [
        {"id": "p1", "kind": "pre", "passed": 4, "failed": 1},
        {"id": "c1", "kind": "post", "passed": 4, "failed": 0},
        {"id": "c2", "kind": "post", "passed": 2, "failed": 2},
    ]
    html = render(c, out.result, [], "test-run")
    assert "Python passed on 2/4 inputs" in html
    assert "Intent and observed behaviour" in html and "Output determinacy" in html


def test_missing_postcondition_output_cannot_pass(tmp_path):
    fixture = FIX / "clamp_nonnegative"
    c = Contract.model_validate_json((fixture / "contract.json").read_text(encoding="utf-8")).finalize()
    src = tmp_path / "empty_return.py"
    src.write_text("def clamp_nonnegative(x: int) -> int:\n    return None\n", encoding="utf-8")
    ev = Evidence(c, src, None, tmp_path, EvidenceConfig(random_cases=0))
    case = ev.evaluate([[1]])[0]
    assert ev.failure_of(case) == ["oracle error: the Python return value did not produce postcondition verdicts"]


def test_empty_proof_obligations_or_domain_cannot_report_verified(tmp_path):
    from attest.pysource import signature_of
    from attest.translate.py2lean import translate_snapshot

    source = tmp_path / "identity.py"
    src = "def f(x: int) -> int:\n    return x\n"
    source.write_text(src, encoding="utf-8")
    sig = signature_of(src, "f")
    snapshot = Snapshot(path=str(source), function="f", source=src).finalize()
    model = translate_snapshot(snapshot, sig)
    cfg = EvidenceConfig(domain=Domain(0, 0), random_cases=0)
    no_clauses = Contract(function="f", signature=sig, post=[]).finalize()
    checked = verify(source, snapshot, no_clauses, model, approved=True, build_root=tmp_path, cfg=cfg)
    assert checked.result.verdict == "tested" and not checked.result.proofs
    void = Contract(function="f", signature=sig, pre=[Clause(id="p1", english="No inputs", lean="false")],
                    post=[Clause(id="c1", english="Returns zero", lean="result == 0")]).finalize()
    checked = verify(source, snapshot, void, model, approved=True, build_root=tmp_path, cfg=cfg)
    assert checked.result.verdict == "open"
    assert checked.result.proofs[0].status == "proved" and checked.result.translation.cases == 0
