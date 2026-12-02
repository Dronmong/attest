"""Recheck documented historical regressions offline against an explicit contract."""

from __future__ import annotations

import json
from dataclasses import asdict
from pathlib import Path

from .coordinator import Task
from .evaluate import score_material
from .evidence.engine import EvidenceConfig
from .lean.proof_inputs import ProofInputs
from .pipeline import VerifyOutcome
from .pytypes import Domain
from .store import Store
from .workflow import standalone_verify


def _stage(outcome: VerifyOutcome, store: Store) -> dict:
    result = outcome.result
    return {"verdict": result.verdict, "source_revision": result.source_revision,
            "contract_revision": result.contract_revision,
            "python": [{"level": t.level, "in_domain": t.in_domain, "passed": t.passed, "failed": t.failed}
                       for t in result.tests],
            "translation": result.translation.model_dump(mode="json") if result.translation else None,
            "proofs": {p.clause_id: p.status for p in result.proofs},
            "proof_methods": {p.clause_id: p.method for p in result.proofs},
            "report": outcome.report_path.relative_to(store.repo).as_posix(), "certificate": result.certificate}


def run_case(case: Path, output: Path, cfg: EvidenceConfig, *, prove: bool = True, automatic: bool = False) -> dict:
    task = Task.load(case / "task.json")
    if len(task.scripted) != 2:
        raise ValueError("a historical task needs exactly a before revision and a held-out fixed revision")
    history = json.loads((case / "history.json").read_text(encoding="utf-8"))
    contract = case / "held_out" / "contract.json"
    original, fixed = task.scripted
    before_store = Store(output / "before")
    initial = standalone_verify(before_store, original, task.function, contract_path=contract,
                                prove=False, use_agent=False, cfg=cfg)
    witness = next((w for batch in initial.result.tests for w in batch.witnesses
                    if w.args == history["input"] and w.python_raised is None
                    and w.python_output == history["before_output"]), None)

    fixed_store = Store(output / "fixed")
    proofs = case / "held_out" / "proofs.json"
    proof_inputs = None
    if prove:
        # An explicit empty set also overrides any repository proofs in a reused output directory.
        proof_inputs = ProofInputs(tactics={}) if automatic else ProofInputs.load(proofs if proofs.is_file() else None)
    repaired = standalone_verify(fixed_store, fixed, task.function, contract_path=contract,
                                 prove=prove, use_agent=False, cfg=cfg, proof_inputs=proof_inputs)
    observed = repaired.evidence.evaluate([history["input"]])[0]
    probes = json.loads((case / "material.json").read_text(encoding="utf-8"))
    scores = score_material(repaired.evidence.contract, probes, fixed_store.build, fixed)
    repaired_case = (observed.verdict.in_domain and observed.py.ok
                     and observed.py.out == history["fixed_output"] and not repaired.evidence.failure_of(observed))
    return {"task": case.name, "upstream": history["upstream"], "before_revision": history["before_revision"],
            "fixed_revision": history["fixed_revision"], "before": _stage(initial, before_store), "fixed": _stage(repaired, fixed_store),
            "historical_witness": witness.model_dump(mode="json") if witness else None,
            "fixed_output": observed.py.out if observed.py.ok else None, "material": asdict(scores),
            "material_total": len(probes),
            "passed": initial.result.verdict == "violation" and witness is not None and repaired_case
            and repaired.result.verdict in ("verified", "open", "tested") and scores.missed == scores.unscored == 0}


def run_suite(suite: Path, output: Path, *, prove: bool = True, automatic: bool = False) -> list[dict]:
    cases = sorted(p for p in suite.iterdir() if (p / "history.json").is_file())
    if not cases:
        raise ValueError("the historical suite contains no cases")
    cfg = EvidenceConfig(domain=Domain(-2, 2, 4), random_cases=120)
    results = []
    for case in cases:
        try:
            results.append(run_case(case, output / "work" / case.name, cfg, prove=prove, automatic=automatic))
        except (KeyError, OSError, RuntimeError, ValueError) as error:
            results.append({"task": case.name, "passed": False, "error": str(error)})
    output.mkdir(parents=True, exist_ok=True)
    (output / "results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    (output / "results.md").write_text(markdown(results, prove=prove, automatic=automatic), encoding="utf-8")
    return results


def markdown(results: list[dict], *, prove: bool, automatic: bool = False) -> str:
    proof_scope = "Proof checking was disabled."
    if prove:
        proof_scope = ("Fixed revisions used automatic proof search without supplied tactics." if automatic else
                       "Fixed revisions used automatic proof search or supplied tactics where indicated.")
    lines = ["# Historical verification replay", "", f"Contracts were written retrospectively. {proof_scope}", "",
             "| Task | Historical witness | Fixed Python passed | Fixed translation | Fixed Lean clauses | Held-out misses |",
             "|---|---|---|---|---|---|"]
    errors = []
    for row in results:
        if "error" in row:
            lines.append(f"| {row['task']} | Run error | — | — | — | — |")
            errors.append(f"- {row['task']} · {' '.join(row['error'].splitlines())}")
            continue
        witness = row["historical_witness"]
        before = f"`{witness['args']}` → `{witness['python_output']}`" if witness else "Not found"
        python = ", ".join(f"{t['level']} {t['passed']}/{t['in_domain']}" for t in row["fixed"]["python"])
        translation = row["fixed"]["translation"]
        agreement = f"{translation['agreed']}/{translation['cases']}" if translation else "Unavailable"
        proofs = ", ".join(f"{key} {value} ({row['fixed']['proof_methods'][key]})"
                           for key, value in row["fixed"]["proofs"].items()) or "Unavailable"
        material = row["material"]
        lines.append(f"| [{row['task']}]({row['upstream']}) | {before} | {python} | {agreement} | "
                     f"{proofs} | {material['missed']}/{row['material_total'] - material['unscored']} "
                     f"({material['unscored']} unscored) |")
    if errors:
        lines += ["", "## Run errors", "", *errors]
    return "\n".join(lines) + "\n"
