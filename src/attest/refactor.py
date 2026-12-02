"""Compare two Python revisions and attempt a Lean proof of equal behavior."""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Any, Literal

from pydantic import BaseModel, Field

from .evidence.engine import CaseResult, Evidence, EvidenceConfig, _key
from .lean import prover, templates
from .lean.gate import GateError
from .lean.loop_proofs import plan_for
from .pysource import find_function, signature_of
from .pytypes import exhaustive, fit_domain, parse_type, random_cases
from .records import Contract, ProofResult, Signature, Snapshot, TranslationCheck
from .store import Store
from .workflow import make_model, snapshot_of


class RefactorWitness(BaseModel):
    args: list[Any]
    before: Any = None
    after: Any = None
    before_error: str | None = None
    after_error: str | None = None


class RefactorResult(BaseModel):
    verdict: Literal["equivalent", "changed", "inconclusive"] = "inconclusive"
    function: str
    old_revision: str
    new_revision: str
    domain: str
    tested_domain: str
    checked: int = 0
    excluded: int = 0
    inconclusive: int = 0
    witness: RefactorWitness | None = None
    old_translation: TranslationCheck | None = None
    new_translation: TranslationCheck | None = None
    proof: ProofResult | None = None
    proof_file: str = ""
    details: list[str] = Field(default_factory=list)


def _shape(signature: Signature) -> tuple:
    return (signature.function, [(p.name, parse_type(p.py_type)) for p in signature.params],
            parse_type(signature.returns))


def _outcome(case: CaseResult) -> tuple[str | None, str]:
    return case.py.raised, _key(case.py.out)


def compare(store: Store, old_path: Path, new_path: Path, function: str, *, contract: Contract | None = None,
            cfg: EvidenceConfig | None = None, prove: bool = True,
            snapshots: tuple[Snapshot, Snapshot] | None = None) -> RefactorResult:
    cfg = cfg or EvidenceConfig()
    old, new = snapshots or tuple(snapshot_of(path, function, boundary=store.repo) for path in (old_path, new_path))
    old_sig, new_sig = (signature_of(s.source, function) for s in (old, new))
    old_args, new_args = (find_function(s.source, function).args for s in (old, new))
    if old_args.posonlyargs or new_args.posonlyargs:
        raise ValueError("refactor comparison requires standard annotated positional parameters")
    old_defaults = [ast.dump(x) for x in old_args.defaults]
    new_defaults = [ast.dump(x) for x in new_args.defaults]
    if _shape(old_sig) != _shape(new_sig) or old_defaults != new_defaults:
        raise ValueError("the two revisions must have the same annotated function signature and defaults")

    saved = contract or store.approved_contract(function)
    if saved is not None and _shape(saved.signature) != _shape(old_sig):
        raise ValueError("the contract signature must match the two revisions")
    domain = Contract(function=function, signature=old_sig, pre=saved.pre if saved else [], post=[]).finalize()
    kinds = [parse_type(p.py_type) for p in old_sig.params]
    bounds = fit_domain(kinds, cfg.domain, cfg.exhaustive_cap)
    bounded, complete = exhaustive(kinds, bounds, cap=cfg.exhaustive_cap)
    named = [ex.args for ex in saved.examples if not ex.out_of_domain] if saved else []
    samples = random_cases(kinds, cfg.random_cases, cfg.seed, cfg.max_abs)
    inputs = list({_key(args): args for args in [*named, *bounded, *samples]}.values())
    result = RefactorResult(function=function, old_revision=old.revision, new_revision=new.revision,
                            domain=f"preconditions of contract {saved.revision}" if saved and saved.pre else "all typed inputs",
                            tested_domain=(bounds.describe(kinds) + ("" if complete else " (capped)")
                                           + f" and {len(samples)} randomized cases (seed {cfg.seed})"))

    work = store.build
    old_model, old_unsupported = make_model(old, domain, None, True)
    new_model, new_unsupported = make_model(new, domain, None, True)
    result.details += [f"Before: {msg}" for msg in old_unsupported]
    result.details += [f"After: {msg}" for msg in new_unsupported]
    left = Evidence(domain, old_path, old_model, work, cfg, snapshot=old)
    right = Evidence(domain, new_path, new_model, work, cfg, snapshot=new)
    for a, b in zip(left.evaluate(inputs), right.evaluate(inputs), strict=True):
        if (a.verdict.error or b.verdict.error or a.py.timeout or b.py.timeout
                or a.verdict.in_domain != b.verdict.in_domain):
            result.inconclusive += 1
        elif not a.verdict.in_domain:
            result.excluded += 1
        else:
            result.checked += 1
            if result.witness is None and _outcome(a) != _outcome(b):
                result.witness = RefactorWitness(args=a.py.args, before=a.py.out, after=b.py.out,
                                                 before_error=a.py.raised, after_error=b.py.raised)

    result.old_translation = left.translation_check()
    result.new_translation = right.translation_check()
    if result.witness is not None:
        result.verdict = "changed"
        return result
    if old_model is None or new_model is None or not prove:
        return result
    if result.inconclusive or not result.checked or any(
        check is None or check.cases != result.checked or check.agreed != check.cases
        for check in (result.old_translation, result.new_translation)
    ):
        result.details.append("Some in-domain executions could not be compared with their translated models.")
        return result

    text = templates.refactor_file(domain, old_model, new_model)
    method = "fixed equivalence tactics"
    old_loop = plan_for(old, old_model, domain)
    new_loop = plan_for(new, new_model, domain)
    checked = None
    if old_loop or new_loop:
        try:
            candidate = templates.refactor_file(domain, old_model, new_model,
                                                old_lemmas=old_loop.lemmas if old_loop else (),
                                                new_lemmas=new_loop.lemmas if new_loop else ())
        except GateError:
            pass
        else:
            attempt = prover.audit_text(candidate, "AttestRefactor.same_behavior", work, timeout=20, tag="refactor")
            if attempt.ok:
                text, checked = candidate, attempt
                method = "equivalence with loop induction"
    if checked is None:
        checked = prover.audit_text(text, "AttestRefactor.same_behavior", work, timeout=45, tag="refactor")
    proof_status = "proved" if checked.ok else ("rejected" if checked.rejected else "open")
    result.proof = ProofResult(clause_id="same_behavior", status=proof_status,
                               method=method, axioms=checked.axioms, seconds=checked.seconds,
                               detail=checked.rejected or checked.errors[:1200])
    if checked.ok:
        report = store.run_dir(store.new_run_id()) / "Refactor.lean"
        report.write_text(text, encoding="utf-8")
        result.proof_file = str(report)
        result.verdict = "equivalent"
    return result
