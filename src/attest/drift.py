"""Stage and review a contract revision independently of the implementation."""

from __future__ import annotations

import re
from pathlib import Path

from pydantic import BaseModel

from .agents import spec
from .agents.session import bundle_for_existing
from .pipeline import contract_with_decisions
from .pysource import signature_of
from .records import Contract, sha
from .report.diff import ContractDiff, diff
from .store import Store, _atomic_write
from .workflow import snapshot_of


class DriftReview(BaseModel):
    id: str
    base: str
    source_revision: str
    decisions_revision: str
    candidate: Contract
    delta: ContractDiff
    problems: list[str]

    def digest(self) -> str:
        return sha({"base": self.base, "source": self.source_revision, "decisions": self.decisions_revision,
                    "candidate": self.candidate.model_dump(mode="json")})


def _review_path(store: Store, function: str, review: str) -> Path:
    if not re.fullmatch(r"[0-9a-f]{16}", review):
        raise ValueError("use the complete review id returned by attest drift")
    if not function.isidentifier():
        raise ValueError("the target function must be a Python identifier")
    return store.root / "reviews" / function / f"{review}.json"


def stage(store: Store, path: Path, function: str, *, candidate: Contract | None = None,
          replay: bool = False) -> DriftReview:
    old = store.approved_contract(function)
    if old is None:
        raise ValueError(f"{function} has no approved contract to review")
    snap = snapshot_of(path, function, boundary=store.repo)
    sig = signature_of(snap.source, function)
    if sig != old.signature:
        raise ValueError("the callable signature changed. Review a new verification contract for this signature")
    if candidate is None:
        bundle, _ = bundle_for_existing(store, path, function, snap)
        candidate, _, _ = spec.draft_contract(bundle, sig, store.root / "llm-cache", replay=replay)
    if candidate.signature != sig or candidate.function != function:
        raise ValueError("the candidate signature must match the approved contract and the source")

    decisions = store.decisions(function)
    effective_old = contract_with_decisions(old, decisions)
    effective_new = contract_with_decisions(candidate, decisions)
    work = store.build
    problems = spec.check_draft(effective_new, work)
    problems.extend(f"Unresolved intent question {q.id}. {q.question}" for q in effective_new.open_questions)
    # Keep the full structural diff for invalid drafts too. Only executable drafts get oracle probes.
    delta = diff(effective_old, effective_new, work, probe=False) if problems else diff(effective_old, effective_new, work)
    staged = DriftReview(id="", base=old.revision, source_revision=snap.revision,
                         decisions_revision=sha([d.model_dump(mode="json") for d in decisions]),
                         candidate=effective_new, delta=delta, problems=problems)
    staged.id = staged.digest()
    target = _review_path(store, function, staged.id)
    target.parent.mkdir(parents=True, exist_ok=True)
    _atomic_write(target, staged.model_dump_json(indent=2))
    return staged


def approve(store: Store, path: Path, function: str, review: str) -> Contract:
    staged = DriftReview.model_validate_json(_review_path(store, function, review).read_text(encoding="utf-8"))
    if staged.id != review or staged.digest() != review or staged.candidate.function != function:
        raise ValueError("the saved proposal does not match the requested review")
    if snapshot_of(path, function, boundary=store.repo).revision != staged.source_revision:
        raise ValueError("the source changed. Stage a fresh review before approving it")
    decisions = store.decisions(function)
    if sha([d.model_dump(mode="json") for d in decisions]) != staged.decisions_revision:
        raise ValueError("saved decisions changed. Stage a fresh review before approving it")
    problems = staged.problems or spec.check_draft(staged.candidate, store.build)
    if problems or staged.candidate.open_questions:
        raise ValueError("the proposal has unresolved questions or validation problems")
    if snapshot_of(path, function, boundary=store.repo).revision != staged.source_revision:
        raise ValueError("the source changed while the proposal was being checked")
    store.save_contract(staged.candidate, approved=True, source=path, expected_approval=staged.base)
    return staged.candidate
