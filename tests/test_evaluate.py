from io import StringIO
from pathlib import Path

import pytest
from rich.console import Console

from attest import evaluate, history
from attest.evaluate import EvalRow, markdown, score_material
from attest.evidence.engine import EvidenceConfig
from attest.pysource import signature_of
from attest.pytypes import Domain
from attest.records import Clause, Contract
from attest.report import terminal
from attest.report.certificate import replay
from attest.store import Store


def test_material_scoring_exposes_wrong_preconditions_and_missing_oracle_results(tmp_path):
    source = "def f(x: int) -> int:\n    return x\n"
    intent = tmp_path / "intent.py"
    intent.write_text(source, encoding="utf-8")
    contract = Contract(function="f", signature=signature_of(source, "f"),
                        pre=[Clause(id="p1", english="x is nonnegative", lean="decide (0 ≤ x)")],
                        post=[Clause(id="c1", english="Accept 1 and sometimes 2",
                                     lean="decide (result = 1 ∨ (x = 1 ∧ result = 2))")]).finalize()
    probes = [{"args": [x], "wrong": wrong} for x, wrong in [(-1, 1), (1, 2), (2, 3), (3, None)]]

    score = score_material(contract, probes, tmp_path, intent)

    assert score.missed == 3
    assert score.excluded == 1
    assert score.rejected_expected == 1
    assert score.unscored == 1


def test_evaluation_does_not_score_an_unavailable_recording_as_a_missed_defect():
    failed = EvalRow("missing", "a (single)", False, False, False, -1, -1, 0, 0,
                     "error: no recorded spec session", 0, 0, 0, 0)
    caught = EvalRow("available", "a (single)", True, False, False, 0, 1, 1, 1, "tested", 0, 0, 0, 1)
    text = markdown([failed, caught])
    assert "**run error**" in text and "no recorded spec session" in text
    assert "| a (single) | 1/1 | 0/1 | 0 | 1 | 1 |" in text


def test_evaluation_pairs_repeated_trials_and_uses_the_selected_coder(tmp_path, monkeypatch):
    suite = tmp_path / "suite"
    task = suite / "case"
    task.mkdir(parents=True)
    (task / "task.json").write_text("{}", encoding="utf-8")
    calls = []

    def recorded_run(task_dir, variant, work, replay, cfg, *, coder, trial, prove):
        calls.append((variant, trial, coder, replay, prove))
        return EvalRow(task_dir.name, variant, None, None, None, 0, 1, 0, 1, "verified", 1, 3, 0, 1,
                       coder=coder, trial=trial, replayed=replay, seconds_to_checks=1.5,
                       seconds_to_first_proof=2.5, proved_clauses=1)

    monkeypatch.setattr(evaluate, "run_task", recorded_run)
    out = tmp_path / "results"
    evaluate.run_suite(suite, ["b", "c"], out, replay=True, coder="sdk", trials=2, prove=True)
    assert calls == [(v, t, "sdk", True, True) for v, t in [("b", 1), ("c", 1), ("c", 2), ("b", 2)]]
    report = (out / "results.md").read_text(encoding="utf-8")
    assert "sdk coder, recorded sessions" in report and "1.5s | 2.5s | 3s (verified)" in report
    assert "| b | — | 0/2 |" in report


@pytest.mark.parametrize("automatic", [False, True])
def test_historical_case_detects_the_preserved_regression_and_accepts_the_fix(tmp_path, automatic):
    case = Path(__file__).resolve().parents[1] / "evals" / "historical" / "window_pairs"
    fixed = Store(tmp_path / "fixed")
    proofs = fixed.root / "proofs"
    proofs.mkdir()
    (proofs / "window_pairs.json").write_text('{"tactics":{"c_order":"sorry"}}', encoding="utf-8")
    row = history.run_case(case, tmp_path, EvidenceConfig(domain=Domain(0, 0, 0), random_cases=0), automatic=automatic)
    assert row["passed"] and row["before"]["verdict"] == "violation"
    assert row["before"]["contract_revision"] == row["fixed"]["contract_revision"]
    assert row["historical_witness"]["args"] == [[]] and row["fixed_output"] == []
    assert row["fixed"]["translation"]["agreed"] == row["fixed"]["translation"]["cases"] == 1
    assert row["fixed"]["verdict"] == "verified"
    assert row["fixed"]["proofs"] == {"c_empty": "proved", "c_single": "proved", "c_order": "proved"}
    assert set(row["fixed"]["proof_methods"].values()) == {"automatic loop induction" if automatic else "supplied tactics"}
    assert row["material_total"] == 3 and row["material"]["unscored"] == 0
    assert not Path(row["fixed"]["report"]).is_absolute()
    certificate = replay(fixed.repo / row["fixed"]["certificate"], fixed.build, strict_translation=True)
    assert certificate.ok, certificate.lines


def test_terminal_displays_brackets_in_the_exact_lean_clause(monkeypatch):
    output = StringIO()
    monkeypatch.setattr(terminal, "console", Console(file=output, width=120))
    source = "def f(xs: list[int]) -> int:\n    return len(xs)\n"
    clause = Clause(id="c_single", english="Singleton handling",
                    lean="match xs with | [x] => result == 1 | _ => true")
    terminal.contract(Contract(function="f", signature=signature_of(source, "f"), post=[clause]))
    assert clause.lean in output.getvalue()
