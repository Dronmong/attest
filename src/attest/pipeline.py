"""One verification: a source snapshot checked against a contract, with an optional Lean model and proofs."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from time import perf_counter
from typing import Any, Callable

from .evidence.engine import Evidence, EvidenceConfig
from .evidence.signals import behavior_gap, determinacy
from .lean import composition, prover
from .lean.loop_proofs import plan_for
from .lean.proof_inputs import ProofInputs
from .lean.templates import Assumption, ProofAttempt
from .records import Contract, Decision, LeanModel, ProofResult, Result, Snapshot

# A proof agent: (contract, model, clause_id, ladder_failure_detail) -> (ProofResult, ProofAttempt | None)
ProofAgent = Callable[[Contract, LeanModel, str, str], tuple[ProofResult, ProofAttempt | None]]


@dataclass
class VerifyOutcome:
    result: Result
    attempts: dict[str, ProofAttempt] = field(default_factory=dict)
    cases: list[list[Any]] = field(default_factory=list)
    evidence: Evidence | None = None
    report_path: Path | None = None
    candidate_path: Path | None = None
    patch_path: Path | None = None


def _check_attempt(contract: Contract, model: LeanModel, attempt: ProofAttempt, build_root: Path,
                   method: str, timeout: float = 300) -> ProofResult:
    checked = prover.check_attempt(contract, model, attempt, build_root, timeout=timeout)
    status = "proved" if checked.ok else "rejected" if checked.rejected else "open"
    return ProofResult(clause_id=attempt.clause_id, status=status, method=method,
                       axioms=checked.axioms, tactics=attempt.tactics, seconds=checked.seconds,
                       detail=checked.rejected or checked.errors[:1500])


def contract_with_decisions(contract: Contract, decisions: list[Decision]) -> Contract:
    """Approved decisions become named examples (example scope) or clauses (rule scope)."""
    from .records import Clause, Example
    c = contract.model_copy(deep=True)
    ids = {x.id for x in c.pre + c.post}
    for d in decisions:
        if d.scope == "rule" and d.rule_lean:
            cid = f"d_{d.id}"[:28].lower()
            if cid not in ids and not any(x.lean.strip() == d.rule_lean.strip() for x in c.post):
                c.post.append(Clause(id=cid, english=d.rule_english or d.question, lean=d.rule_lean, source="decision",
                                     source_detail=f"decision {d.id} (run {d.run_id})"))
                ids.add(cid)
        key = (str(d.args), str(d.accepted))
        if not any((str(e.args), str(e.accepted)) == key for e in c.examples):
            c.examples.append(Example(args=d.args, accepted=d.accepted, scope=d.scope, source="decision",
                                      note=f"decision {d.id}: {d.question}"))
    return c.finalize()


def verify(snapshot_path: Path, snapshot: Snapshot, contract: Contract, model: LeanModel | None, *,
           approved: bool, build_root: Path, cfg: EvidenceConfig | None = None, prove: bool = True,
           proof_agent: ProofAgent | None = None, assumptions: list[Assumption] = (),
           log: Callable[..., None] | None = None, mutation: bool = False,
           proof_inputs: ProofInputs | None = None, approved_helpers: dict[tuple[str, str], Contract] | None = None,
           review_cases: list[list[Any]] | None = None,
           ) -> VerifyOutcome:
    if proof_inputs is not None and not prove:
        raise ValueError("supplied proofs require proof checking")
    supplied = proof_inputs.attempts(contract) if proof_inputs is not None else {}
    log = log or (lambda *a, **k: None)
    res = Result(function=contract.function, contract_revision=contract.revision, contract_approved=approved,
                 source_revision=snapshot.revision, model_revision=model.revision if model else "",
                 model_provenance=model.provenance if model else "")
    ev = Evidence(contract, snapshot_path, model, build_root, cfg, snapshot=snapshot)
    log("checks_started", source=snapshot.revision, contract=contract.revision)
    checks_started = perf_counter()
    res.tests = ev.run(review_cases=review_cases)
    res.translation = ev.translation_check()
    gap, clauses = behavior_gap(ev)
    res.signals.update(behavior_gap=gap, clauses=clauses)
    if ev.cfg.check_determinacy:
        res.signals["determinacy"] = determinacy(ev)
    violation = any(t.failed for t in res.tests)
    res.timing.update(checks_seconds=perf_counter() - checks_started,
                      first_witness_seconds=ev.first_witness_seconds)
    log("checks_done", failed=sum(t.failed for t in res.tests), cases=sum(t.cases for t in res.tests))
    if mutation and not violation:
        from .evidence.mutation import run_mutation
        mr = run_mutation(ev, snapshot_path)
        res.signals["mutation"] = mr.as_dict()
        log("mutation_done", score=mr.as_dict()["score"], survived=len(mr.survivors))

    attempts: dict[str, ProofAttempt] = {}
    proofs_started = perf_counter()
    translation_ok = (res.translation is not None and res.translation.cases > 0
                      and res.translation.agreed == res.translation.cases)
    if model is not None and prove:
        failing_clauses = {c for t in res.tests for w in t.witnesses for c in w.failed_clauses}
        auto = any(c.id not in supplied and c.id not in failing_clauses for c in contract.post)
        loop = plan_for(snapshot, model, contract) if auto else None
        helpers = composition.plan(snapshot, model, contract, approved_helpers) if auto else None
        for clause in contract.post:
            if clause.id in failing_clauses:
                res.proofs.append(ProofResult(clause_id=clause.id, status="refuted",
                                              detail="a Python counterexample violates this clause"))
                continue
            log("proof_started", clause=clause.id)
            attempt = supplied.get(clause.id)
            if attempt is not None:
                pr = _check_attempt(contract, model, attempt, build_root, "supplied tactics")
            else:
                if helpers:
                    attempt = helpers.attempt(contract, clause.id)
                    pr = _check_attempt(contract, model, attempt, build_root, "with checked helper contracts", timeout=20)
                    if pr.status == "proved":
                        pr.checked_helpers = helpers.checked_helpers
                    else:
                        log("composition_open", clause=clause.id, detail=pr.detail)
                        attempt = None
                if attempt is None and loop is not None:
                    attempt = loop.attempt(contract, clause.id)
                    pr = _check_attempt(contract, model, attempt, build_root, "automatic loop induction", timeout=20)
                    if pr.status != "proved":
                        log("loop_proof_open", clause=clause.id, detail=pr.detail)
                        attempt = None
                if attempt is None:
                    pr, _ = prover.try_ladder(contract, model, clause.id, build_root, assumptions)
            if pr.status in ("proved", "proved-assuming"):
                attempts[clause.id] = attempt or ProofAttempt(clause.id, pr.tactics)
            res.proofs.append(pr)
            log("proof_done", clause=clause.id, status=pr.status, method=pr.method)
        open_ids = [p.clause_id for p in res.proofs if p.status == "open" and p.clause_id not in supplied]
        if open_ids and proof_agent is not None:
            log("proof_agent_started", clauses=",".join(open_ids))
            details = "\n\n".join(f"{p.clause_id}: {p.detail}" for p in res.proofs if p.status == "open")
            results, agent_attempts, cost = proof_agent(contract, model, open_ids, details)
            res.cost_usd += cost
            attempts.update(agent_attempts)
            res.proofs = [results.get(p.clause_id, p) for p in res.proofs]
            if any(r.status == "proved-assuming" for r in results.values()):
                log("proved_assuming", clauses=",".join(c for c, r in results.items() if r.status == "proved-assuming"))
            for cid in open_ids:
                log("proof_done", clause=cid, status=results[cid].status, method=results[cid].method)
    elif supplied:
        res.proofs.extend(ProofResult(clause_id=clause, status="skipped", method="supplied tactics",
                                     detail="A Lean model is required to check this proof.") for clause in supplied)

    res.timing.update(proof_seconds=perf_counter() - proofs_started if model is not None and prove else 0,
                      python_seconds=ev.python_seconds, python_runs=ev.python_runs,
                      oracle_seconds=ev.oracle.process_seconds, oracle_runs=ev.oracle.process_calls)

    proved = {p.clause_id for p in res.proofs if p.status in ("proved", "proved-assuming")}
    if violation:
        res.verdict = "violation"
    elif model is not None and prove and contract.post and proved == {c.id for c in contract.post} and translation_ok:
        res.verdict = "verified"
    else:
        res.verdict = "tested" if not (model and prove and contract.post) else "open"
    res.summary = summarize(res)
    cases = sorted({_k(a): a for a in [cr.py.args for cr in ev.cache.values()]}.values(), key=_k)[:3000]
    return VerifyOutcome(res, attempts, cases, ev)


def _k(a):
    import json
    return json.dumps(a, sort_keys=True)


def summarize(r: Result) -> str:
    if r.verdict == "violation":
        w = next((w for t in r.tests for w in t.witnesses), None)
        return "Contract violation reproduced in Python" + (f" on {w.args}" if w else "")
    if r.verdict == "verified":
        assumed = sorted({a for p in r.proofs for a in p.assumptions})
        if assumed:
            return ("Every clause is proved for the Lean model ASSUMING " + ", ".join(assumed)
                    + ", and Python passed every check")
        return "Every clause is proved for the Lean model, and Python passed every check"
    if r.verdict == "tested":
        return "Python passed every check; no proof was attempted"
    open_ = [p.clause_id for p in r.proofs if p.status not in ("proved", "proved-assuming")]
    if r.translation and r.translation.agreed != r.translation.cases:
        return "Translation discrepancy: the Lean model and Python disagree"
    if r.translation and r.translation.cases == 0:
        return "No Python executions were compared with the Lean model on this input domain"
    return f"Python passed every check; proofs still open for {', '.join(open_)}" if open_ else "Checks complete"
