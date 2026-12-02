"""Checking proofs, the fixed tactic ladder, and the anti-cheat rules."""

from __future__ import annotations

import re
import time
from dataclasses import dataclass, field
from pathlib import Path

from ..records import Contract, LeanModel, ProofResult, sha
from . import gate, templates, toolchain
from .templates import Assumption, Lemma, ProofAttempt

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE = re.compile(r"'(?P<name>[^']+)' (?:depends on axioms: \[(?P<axioms>[^\]]*)\]|does not depend on any axioms)")


def unfold_names(contract: Contract, model: LeanModel, clause_id: str) -> list[str]:
    helpers = re.findall(r"^def\s+([A-Za-z_][\w']*)", model.text, flags=re.M)
    names = ["pre"] + [c.id for c in contract.pre] + [clause_id] + helpers
    seen, out = set(), []
    for n in names:
        if n not in seen and n != "model":
            seen.add(n)
            out.append(n)
    return out + ["model"]


def ladder(contract: Contract, model: LeanModel, clause_id: str) -> str:
    """One `first | … ` script trying the fixed tactic ladder."""
    u = ", ".join(unfold_names(contract, model, clause_id))
    alts = [
        f"(simp_all [{u}]; done)",
        f"(simp_all [{u}] <;> omega)",
        f"(simp only [{u}] at *; split <;> simp_all <;> omega)",
        f"(simp only [{u}] at *; split <;> (try split) <;> simp_all <;> omega)",
        f"(simp_all [{u}, isSorted, allBefore, allFrom, isInsertionIndex, isIndex]; done)",
        f"(grind [{u}])",
        f"(simp_all [{u}] <;> grind)",
    ]
    return "first\n  | " + "\n  | ".join(alts)


@dataclass
class CheckOutcome:
    ok: bool
    axioms: list[str] = field(default_factory=list)
    errors: str = ""
    rejected: str = ""
    seconds: float = 0.0
    file: Path | None = None
    assumptions: list[str] = field(default_factory=list)


def check_attempt(contract: Contract, model: LeanModel, attempt: ProofAttempt, build_root: Path,
                  assumptions: list[Assumption] = (), runner=None, timeout: float = 300.0) -> CheckOutcome:
    """Compile a proof attempt in a fresh directory and enforce the anti-cheat rules."""
    t0 = time.time()
    try:
        text = templates.proof_file(contract, model, attempt, assumptions)
    except gate.GateError as e:
        return CheckOutcome(False, rejected=f"syntax gate: {e}", seconds=time.time() - t0)
    out = audit_text(text, f"AttestTask.{attempt.clause_id}_holds", build_root, runner=runner, timeout=timeout,
                     tag=attempt.clause_id)
    used = list(assumptions) or list(attempt.assumptions)
    if out.ok and used:
        out.assumptions = [a.id for a in used]
    return out


def audit_text(text: str, target: str, build_root: Path, runner=None, timeout: float = 300.0,
               tag: str = "x") -> CheckOutcome:
    """Second line of defence: compile a complete proof file and audit Lean's own report.

    Rejects errors, any `sorry`, a missing axiom report, and axioms outside the standard three.
    The file must contain an `example` restating the expected theorem with qualified names.
    """
    t0 = time.time()
    if f"#print axioms {target}" not in text or "-- independent statement check" not in text:
        return CheckOutcome(False, rejected="the file is missing the statement check", seconds=0.0)
    key = sha({"t": text})
    d = toolchain.fresh_dir(build_root, f"proof-{tag}-{key}")
    f = d / "Proof.lean"
    f.write_text(text, encoding="utf-8")
    run = toolchain.check_file(f, timeout=timeout, runner=runner)
    out = CheckOutcome(False, seconds=time.time() - t0, file=f)
    if run.timed_out:
        out.errors = "Lean timed out"
        return out
    for m in run.messages:
        if "sorry" in m.text and m.severity in ("warning", "error"):
            out.rejected = "proof uses sorry"
            return out
    if run.errors:
        out.errors = run.error_text()
        return out
    found = None
    for m in run.messages:
        mm = AXIOM_LINE.search(m.text)
        if mm and mm.group("name") == target:
            found = [a.strip() for a in (mm.group("axioms") or "").split(",") if a.strip()]
    if found is None:
        out.rejected = "the axiom report for the theorem was missing"
        return out
    out.axioms = found
    extra = sorted(set(found) - ALLOWED_AXIOMS)
    if extra:
        out.rejected = f"proof depends on disallowed axioms: {', '.join(extra)}"
        return out
    out.ok = run.ok
    if not run.ok:
        out.errors = run.error_text()
    return out


def try_ladder(contract: Contract, model: LeanModel, clause_id: str, build_root: Path,
               assumptions: list[Assumption] = (), runner=None) -> tuple[ProofResult, CheckOutcome]:
    attempt = ProofAttempt(clause_id, ladder(contract, model, clause_id))
    oc = check_attempt(contract, model, attempt, build_root, assumptions, runner=runner)
    status = "proved" if oc.ok else ("rejected" if oc.rejected else "open")
    if oc.ok and assumptions:
        status = "proved-assuming"
    return ProofResult(clause_id=clause_id, status=status, method="tactic ladder", tactics=attempt.tactics,
                       axioms=oc.axioms, assumptions=[a.id for a in assumptions],
                       detail=oc.rejected or oc.errors[:1500], seconds=oc.seconds), oc
