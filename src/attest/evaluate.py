"""Evaluation harness (plan Phase 10).

Runs tasks under six workflow variants:
  a / single      the contract is written with the implementation in view (non-independent baseline)
  b / sequential  an implementation-blind spec agent after coding
  c / parallel    the same blind spec agent in parallel with coding
  d / cross-vendor Claude draft plus an independent Codex draft
  e / Codex draft a single blind Codex spec agent in parallel with coding (common rule follow-ups)
  f / same-session one Claude conversation for coding, drafting, rule review, and repairs
and records, per run: whether the seeded defect was caught, material requirements the
final contract misses (probes: inputs with a known-wrong output the contract must reject),
questions asked, false alarms on the correct revision, time to verdict, and model cost.

A task directory holds task.json (with scripted_revisions: seeded first, correct last),
intent.py (the simulated user), and material.json: [{"args": [...], "wrong": <output>, "why": "..."}].
"""

from __future__ import annotations

import csv
import json
import shutil
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from tempfile import mkdtemp

from .coordinator import Task, build
from .evidence.engine import EvidenceConfig, _key
from .evidence.pyrunner import PyOutcome, PyRunner
from .lean.oracle import Oracle
from .pytypes import Domain, parse_type
from .store import EventLog, Store

VARIANTS = {"a": "single", "b": "sequential", "c": "parallel", "d": "parallel", "e": "parallel", "f": "same-session"}
CROSS = {"d"}  # variant d adds an independent OpenAI Codex draft (cross-vendor ensemble)
VARIANT_LABEL = {**VARIANTS, "a": "code-visible", "d": "cross-vendor", "e": "Codex draft"}


@dataclass
class EvalRow:
    task: str
    variant: str
    caught_seeded_defect: bool | None
    prevented_by_question: bool | None
    false_alarm_on_fix: bool | None
    material_missed: int
    material_total: int
    questions: int
    rounds: int
    final_verdict: str
    seconds_to_contract: float
    seconds_total: float
    cost_usd: float
    clauses: int
    material_excluded: int = 0
    material_rejected_expected: int = 0
    material_unscored: int = 0
    coder: str = "scripted"
    trial: int = 1
    replayed: bool = False
    seconds_to_checks: float | None = None
    seconds_to_first_proof: float | None = None
    proved_clauses: int = 0
    open_clauses: int = 0
    seconds_to_feedback: float | None = None
    candidate_missed: int | None = None
    candidate_unscored: int = 0


@dataclass
class MaterialCoverage:
    missed: int = 0
    excluded: int = 0
    rejected_expected: int = 0
    unscored: int = 0


def _run_probes(contract, path: Path, args: list[list]) -> list[PyOutcome]:
    if not args:
        return []
    types = [parse_type(p.py_type) for p in contract.signature.params]
    with PyRunner(path, contract.function, types, return_type=parse_type(contract.signature.returns)) as runner:
        return runner.run(args)


def score_material(contract, probes: list[dict], build_root: Path, intent: Path | None = None, *,
                   reference: list[PyOutcome] | None = None, details: list[dict] | None = None) -> MaterialCoverage:
    """Check a known wrong output and, when available, the reference output on each valid input."""
    score = MaterialCoverage()
    if not probes:
        return score
    oracle = Oracle(contract, None, build_root)
    args = [p["args"] for p in probes]
    wrong = oracle.evaluate([(a, p["wrong"], False) for a, p in zip(args, probes)])
    references = {}
    right = {}
    if reference is None and intent is not None:
        reference = _run_probes(contract, intent, args)
    if reference is not None:
        references = {i: o for i, o in enumerate(reference) if o.ok}
        outputs = oracle.evaluate([(o.args, o.out, False) for o in references.values()])
        right = dict(zip(references, outputs))

    expected_examples: dict[str, list[set]] = {}
    for ex in contract.examples:
        if ex.accepted or ex.out_of_domain:
            expected_examples.setdefault(_key(ex.args), []).append({_key(value) for value in ex.accepted})
    for i, (p, verdict) in enumerate(zip(probes, wrong)):
        correct = right.get(i)
        unscored = (verdict.error or (reference is not None and correct is None) or (correct and correct.error)
                    or (verdict.in_domain and len(verdict.clauses) != len(contract.post))
                    or (correct and correct.in_domain and len(correct.clauses) != len(contract.post)))
        detail = {**p, "expected": references[i].out if i in references else None}
        if details is not None:
            details.append(detail)
        if unscored:
            score.unscored += 1
            detail["contract_status"] = "unscored"
            continue
        examples = expected_examples.get(_key(p["args"]), ())
        if not verdict.in_domain or any(not allowed for allowed in examples):
            score.excluded += 1
            score.missed += 1
            detail["contract_status"] = "excluded valid input"
            continue
        accepted_wrong = not verdict.failed and all(_key(p["wrong"]) in allowed for allowed in examples)
        rejected_right = correct is not None and (not correct.in_domain or bool(correct.failed) or
                          any(_key(references[i].out) not in allowed for allowed in examples))
        score.rejected_expected += rejected_right
        score.missed += accepted_wrong or rejected_right
        detail.update(contract_status="missed" if accepted_wrong or rejected_right else "caught",
                      accepted_wrong=accepted_wrong, rejected_expected=rejected_right)
    return score


def run_task(task_dir: Path, variant: str, work: Path, replay: bool, cfg: EvidenceConfig, *,
             coder: str = "scripted", trial: int = 1, prove: bool = False) -> EvalRow:
    if variant == "f" and coder != "sdk":
        raise ValueError("variant f requires --coder sdk")
    work.mkdir(parents=True, exist_ok=True)
    repo = Path(mkdtemp(prefix=f"{task_dir.name}-{variant}-{trial}-", dir=work))
    store = Store(repo)
    recording = variant if coder == "scripted" and trial == 1 else f"{variant}-{coder}-{trial}"
    cache = task_dir / "recordings" / recording
    if cache.exists():
        shutil.copytree(cache, store.root / "llm-cache")
    task = Task.load(task_dir / "task.json")
    t0 = time.perf_counter()
    out, contract, run_id = build(store, task, agent=coder, simulated_user=True, replay=replay, prove=prove,
                                  use_proof_agent=False, cfg=cfg, variant=VARIANTS[variant], max_rounds=2,
                                  cross_vendor=variant in CROSS, spec_vendor="codex" if variant == "e" else "claude")
    total = time.perf_counter() - t0
    if not replay:  # keep the recordings with the task so the evaluation can be replayed
        cache.parent.mkdir(parents=True, exist_ok=True)
        if cache.exists():
            shutil.rmtree(cache)
        shutil.copytree(store.root / "llm-cache", cache)
    ev = EventLog(store.run_dir(run_id) / "events.jsonl").events()
    rounds = [e for e in ev if e["event"] == "result"]
    probes = json.loads((task_dir / "material.json").read_text(encoding="utf-8")) if (task_dir / "material.json").exists() else []
    frozen = next((e["t"] for e in ev if e["event"] in ("contract_approved", "contract_left_draft")), total)
    checks = next((e["t"] for e in ev if e["event"] == "checks_done"), None)
    proof = next((e["t"] for e in ev if e["event"] == "proof_done" and e["status"] == "proved"), None)
    feedback = next((e["t"] for e in ev if e["event"] == "question_asked"
                     or (e["event"] == "checks_done" and e["failed"])), None)
    cost = sum(e.get("cost_usd", 0) or 0 for e in ev if e["event"] in ("spec_draft_ready", "coder_session", "rule_session"))
    caught = bool(rounds) and rounds[0].get("verdict") == "violation"
    # A confirmed requirement sent to the coder before the first check fixed the seeded revision.
    first_check = next((e for e in ev if e["event"] == "check_round"), None)
    handoffs = [e for e in ev if e["event"] == "snapshot_handoff"]
    prevented = (not caught and any(e["event"] == "requirements_sent" for e in ev) and first_check is not None
                 and bool(handoffs) and first_check.get("source") != handoffs[0].get("source"))
    false_alarm = len(rounds) > 1 and rounds[-1].get("verdict") == "violation"
    reference_path = task.intent or (task.scripted[-1] if task.scripted else None)
    probe_args = [p["args"] for p in probes]
    reference = _run_probes(contract, reference_path, probe_args) if reference_path else None
    details: list[dict] = []
    material = score_material(contract, probes, store.build, reference=reference, details=details)
    candidate_missed = None
    candidate_unscored = 0
    if reference is not None and out is not None and out.candidate_path:
        candidate = _run_probes(contract, out.candidate_path, probe_args)
        candidate_missed = 0
        for detail, expected, actual in zip(details, reference, candidate, strict=True):
            missed = expected.ok and (not actual.ok or _key(actual.out) != _key(expected.out))
            candidate_missed += missed
            candidate_unscored += not expected.ok
            detail.update(candidate_status=("unscored" if not expected.ok else "missed" if missed else "matched"),
                          candidate_output=actual.out, candidate_raised=actual.raised, candidate_timeout=actual.timeout)
    if details:
        (store.run_dir(run_id) / "heldout.json").write_text(json.dumps(details, indent=2), encoding="utf-8")
    scripted = coder == "scripted"
    final_proofs = out.result.proofs if out else []
    return EvalRow(task=task_dir.name, variant=f"{variant} ({VARIANT_LABEL[variant]})",
                   caught_seeded_defect=caught if scripted else None,
                   prevented_by_question=prevented if scripted else None,
                   false_alarm_on_fix=false_alarm if scripted else None, material_missed=material.missed,
                   material_total=len(probes), questions=sum(1 for e in ev if e["event"] == "question_asked"),
                   rounds=len(rounds), final_verdict=out.result.verdict if out else "error",
                   seconds_to_contract=round(frozen, 1), seconds_total=round(total, 1), cost_usd=round(cost, 3),
                   clauses=len(contract.pre) + len(contract.post), material_excluded=material.excluded,
                   material_rejected_expected=material.rejected_expected, material_unscored=material.unscored,
                   coder=coder, trial=trial, replayed=replay, seconds_to_checks=checks, seconds_to_first_proof=proof,
                   proved_clauses=sum(p.status == "proved" for p in final_proofs),
                   open_clauses=sum(p.status == "open" for p in final_proofs), seconds_to_feedback=feedback,
                   candidate_missed=candidate_missed, candidate_unscored=candidate_unscored)


def run_suite(suite: Path, variants: list[str], out_dir: Path, replay: bool, *, coder: str = "scripted",
              trials: int = 1, prove: bool = False) -> list[EvalRow]:
    invalid = [v for v in variants if v not in VARIANTS]
    if invalid:
        raise ValueError(f"unknown evaluation variants: {', '.join(invalid)}")
    if "f" in variants and coder != "sdk":
        raise ValueError("variant f requires --coder sdk")
    if coder not in ("scripted", "sdk", "codex") or trials < 1 or len(set(variants)) != len(variants):
        raise ValueError("choose a supported coder, a positive trial count, and unique variants")
    cfg = EvidenceConfig(domain=Domain(-5, 5, 3), random_cases=500)
    rows = []
    work = out_dir / "work"
    tasks = sorted(p for p in suite.iterdir() if (p / "task.json").exists())
    if not tasks or not variants:
        raise ValueError("evaluation requires at least one task and one variant")
    for task_dir in tasks:
        for trial in range(1, trials + 1):
            order = variants if trial % 2 else reversed(variants)
            for v in order:
                for attempt in (1, 2):  # one retry for transient model-session failures
                    try:
                        rows.append(run_task(task_dir, v, work, replay, cfg, coder=coder, trial=trial, prove=prove))
                        break
                    except Exception as e:  # keep going; record the failure
                        if attempt == 2:
                            while isinstance(e, BaseExceptionGroup) and len(e.exceptions) == 1:
                                e = e.exceptions[0]
                            rows.append(EvalRow(task_dir.name, f"{v} ({VARIANT_LABEL[v]})", None, None, None,
                                                -1, -1, 0, 0, f"error: {e}"[:600], 0, 0, 0, 0,
                                                coder=coder, trial=trial, replayed=replay))
    out_dir.mkdir(parents=True, exist_ok=True)
    with (out_dir / "results.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(asdict(rows[0]).keys()))
        w.writeheader()
        for r in rows:
            w.writerow(asdict(r))
    (out_dir / "results.md").write_text(markdown(rows), encoding="utf-8")
    return rows


def markdown(rows: list[EvalRow]) -> str:
    head = ("| Task | Variant | Trial | Seeded defect caught (or prevented by a question) | Material missed | Excluded valid inputs | "
            "Rejected reference output | Unscored | Questions | False alarm on fix | Clauses | Time to contract | Claude cost |\n"
            "|---|---|---|---|---|---|---|---|---|---|---|---|---|\n")
    timing = ["\n| Task | Variant | Trial | First feedback | First tests complete | First Lean clause proved | "
              "Final verdict time | Rounds | Proved / open clauses | Candidate missed |\n",
              "|---|---|---|---|---|---|---|---|---|---|\n"]
    body, errors = [], []
    by_v: dict[str, list[EvalRow]] = {}
    for r in rows:
        by_v.setdefault(r.variant, []).append(r)
        if r.material_total < 0:
            body.append(f"| {r.task} | {r.variant} | {r.trial} | **run error** | — | — | — | — | — | — | — | — | — |\n")
            errors.append(f"- {r.task} · {r.variant} · {' '.join(r.final_verdict.splitlines())}\n")
            continue
        defect = "—"
        if r.caught_seeded_defect is not None:
            defect = "caught" if r.caught_seeded_defect else "prevented" if r.prevented_by_question else "**no**"
        false_alarm = "—" if r.false_alarm_on_fix is None else "**yes**" if r.false_alarm_on_fix else "no"
        body.append(f"| {r.task} | {r.variant} | {r.trial} | {defect} | {r.material_missed}/{r.material_total - r.material_unscored} | "
                    f"{r.material_excluded} | {r.material_rejected_expected} | {r.material_unscored} | {r.questions} | "
                    f"{false_alarm} | {r.clauses} | {r.seconds_to_contract}s | ${r.cost_usd} |\n")
        checks = f"{r.seconds_to_checks}s" if r.seconds_to_checks is not None else "—"
        proof = f"{r.seconds_to_first_proof}s" if r.seconds_to_first_proof is not None else "—"
        feedback = f"{r.seconds_to_feedback}s" if r.seconds_to_feedback is not None else "—"
        candidate = (f"{r.candidate_missed}/{r.material_total - r.candidate_unscored}"
                     if r.candidate_missed is not None else "—")
        if r.candidate_unscored:
            candidate += f" ({r.candidate_unscored} unscored)"
        timing.append(f"| {r.task} | {r.variant} | {r.trial} | {feedback} | {checks} | {proof} | {r.seconds_total}s "
                      f"({r.final_verdict}) | {r.rounds} | {r.proved_clauses} / {r.open_clauses} | {candidate} |\n")
    summary = ["\n| Variant | Defects caught | Material missed | Unscored | Questions | Run errors |\n"
               "|---|---|---|---|---|---|\n"]
    for v, runs in by_v.items():
        completed = [r for r in runs if r.material_total >= 0]
        scripted = [r for r in completed if r.caught_seeded_defect is not None]
        caught = sum(bool(r.caught_seeded_defect or r.prevented_by_question) for r in scripted)
        defects = f"{caught}/{len(scripted)}" if scripted else "—"
        missed = sum(r.material_missed for r in completed)
        scored = sum(r.material_total - r.material_unscored for r in completed)
        summary.append(f"| {v} | {defects} | {missed}/{scored} | "
                       f"{sum(r.material_unscored for r in completed)} | {sum(r.questions for r in completed)} | "
                       f"{len(runs) - len(completed)} |\n")
    details = "\n### Run errors\n\n" + "".join(errors) if errors else ""
    modes = ", ".join(sorted({f"{r.coder} coder, {'recorded sessions' if r.replayed else 'live sessions'}" for r in rows}))
    recorded = " Recorded sessions measure replay execution time." if any(r.replayed for r in rows) else ""
    return f"## Attest evaluation\n\n{modes}.{recorded}\n\n" + head + "".join(body) + "".join(summary + timing) + details
