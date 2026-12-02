"""Regulated assumptions (plan Phase 9).

A supporting fact that is almost certainly true but expensive to prove may be
*proposed* by the proof agent. It is accepted only if it passes every gate:

1. syntax gate (no metaprogramming, no `by`);
2. scope: it mentions nothing from the task (no model, contract, clauses, loop helpers);
3. first-order: `∀ (x : T) ..., P` with T a data type (Int, Nat, Bool, List Int, List Nat, Int × Int);
4. not cheap: the fixed tactic ladder cannot prove it (otherwise it must be a lemma);
5. tested: exhaustive small-domain and random testing find no counterexample;
6. reviewed: a fresh reviewer model, shown only the statement and the vocabulary, judges it a
   standard, plausible fact that does not restate the goal;
7. approved by the developer (once, for the whole library).

Approved assumptions are named `Prop` definitions passed to theorems as hypotheses;
the `axiom` keyword stays banned. Results that use them are "proved assuming A…".
"""

from __future__ import annotations

import json
import os
import random
import re
import secrets
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Literal

from pydantic import BaseModel, Field

from .lean import gate, toolchain
from .records import sha

ALLOWED_TYPES = {"Int": "int", "Nat": "nat", "Bool": "bool", "List Int": "list[int]", "List Nat": "list[nat]",
                 "Int × Int": "tuple[int, int]", "(Int × Int)": "tuple[int, int]"}
BINDERS = re.compile(r"^\s*∀\s*((?:\(\s*[A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*\s*:\s*[^()]+?\)\s*)+),\s*(.+)$", re.S)
ONE_BINDER = re.compile(r"\(\s*([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)\s*:\s*([^()]+?)\)")
MAX_PER_CLAUSE = 2
DISCHARGE_TACTICS = """first
  | (intros; simp_all; done)
  | (intros; grind; done)
  | (intros; omega; done)
  | (intros; decide; done)"""


class DischargeProof(BaseModel):
    tactics: str
    statement_hash: str
    toolchain: str
    library_hash: str


class AssumptionRecord(BaseModel):
    id: str
    statement: str
    justification: str = ""
    status: Literal["pending", "approved", "rejected", "refuted", "proved"] = "pending"
    gates: dict[str, Any] = Field(default_factory=dict)
    reviewer: dict[str, Any] = Field(default_factory=dict)
    approved_by: str = ""
    statement_hash: str = ""
    created: float = Field(default_factory=time.time)
    proposed_for: str = ""
    discharge_proof: DischargeProof | None = None


class Registry:
    def __init__(self, root: Path):
        self.dir = root / "assumptions"
        self.dir.mkdir(parents=True, exist_ok=True)

    def save(self, a: AssumptionRecord) -> None:
        path = self._path(a.id)
        with tempfile.TemporaryDirectory(dir=self.dir) as tmp:
            staged = Path(tmp) / path.name
            staged.write_text(a.model_dump_json(indent=2), encoding="utf-8")
            staged.replace(path)

    def get(self, aid: str) -> AssumptionRecord | None:
        f = self._path(aid)
        return AssumptionRecord.model_validate_json(f.read_text(encoding="utf-8")) if f.exists() else None

    def _path(self, aid: str) -> Path:
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,60}", aid):
            raise ValueError(f"invalid assumption identifier: {aid!r}")
        return self.dir / f"{aid}.json"

    def all(self) -> list[AssumptionRecord]:
        return [AssumptionRecord.model_validate_json(f.read_text(encoding="utf-8")) for f in sorted(self.dir.glob("*.json"))]

    def approved(self) -> list[AssumptionRecord]:
        return [a for a in self.all() if a.status == "approved"]


@dataclass
class GateResult:
    ok: bool
    gate: str
    detail: str = ""


def parse(statement: str) -> tuple[list[tuple[str, str]], str]:
    m = BINDERS.match(statement.strip())
    if not m:
        raise gate.GateError("an assumption must have the form ∀ (x : T) (y : U), P with data-typed binders")
    binders = []
    for names, ty in ONE_BINDER.findall(m.group(1)):
        ty = " ".join(ty.split())
        if ty not in ALLOWED_TYPES:
            raise gate.GateError(f"binder type `{ty}` is not allowed (only {', '.join(sorted(set(ALLOWED_TYPES)))}); "
                                 "assumptions cannot quantify over functions or propositions")
        for n in names.split():
            binders.append((n, ty))
    body = m.group(2).strip()
    if "∀" in body or "∃" in body:
        raise gate.GateError("nested quantifiers are not allowed; state one ∀-block over data")
    return binders, body


def scope_gate(statement: str, forbidden: set[str]) -> GateResult:
    words = set(re.findall(r"[A-Za-z_][\w'.]*", statement))
    parts = {p for w in words for p in w.split(".")}
    bad = sorted((parts & forbidden) | {w for w in parts if w.startswith(("loop_", "fn_")) or w == "AttestTask"})
    if bad:
        return GateResult(False, "scope", f"mentions the task under verification: {', '.join(bad)}")
    return GateResult(True, "scope")


def _lean_value(ty: str, rng: random.Random, small: bool) -> str:
    lim = 4 if small else 60
    if ty == "Int":
        return f"({rng.randint(-lim, lim)} : Int)"
    if ty == "Nat":
        return f"({rng.randint(0, lim)} : Nat)"
    if ty == "Bool":
        return rng.choice(["true", "false"])
    if ty in ("List Int", "List Nat"):
        lo = -lim if ty == "List Int" else 0
        xs = [rng.randint(lo, lim) for _ in range(rng.randint(0, 5 if small else 9))]
        if rng.random() < 0.4:
            xs.sort()
        return f"([{', '.join(map(str, xs))}] : {ty})"
    a, b = rng.randint(-lim, lim), rng.randint(-lim, lim)
    return f"(({a}, {b}) : Int × Int)"


def test_gate(statement: str, work: Path, cases: int = 1500, seed: int = 0) -> GateResult:
    binders, body = parse(statement)
    rng = random.Random(seed)
    names = [n for n, _ in binders]
    sig = " ".join(f"({n} : {t})" for n, t in binders)
    rows = []
    for k in range(cases):
        vals = [_lean_value(t, rng, small=k < cases // 2) for _, t in binders]
        rows.append("(" + ", ".join(vals) + ")" if len(vals) > 1 else vals[0])
    tup_ty = " × ".join(f"({t})" for _, t in binders)
    pat = "(" + ", ".join(names) + ")" if len(names) > 1 else names[0]
    text = (toolchain_header() + f"def chk {sig} : Bool := decide ({body})\n\n"
            f"def cases : List ({tup_ty}) := [\n  " + ",\n  ".join(rows) + "]\n\n"
            f"#eval (cases.filter (fun {pat} => !(chk {' '.join(names)}))).take 1\n")
    work.mkdir(parents=True, exist_ok=True)
    f = work / f"assume-{sha(statement)}.lean"
    f.write_text(text, encoding="utf-8")
    run = toolchain.check_file(f, timeout=300)
    if not run.ok:
        return GateResult(False, "tested", "the statement is not decidable/executable as written:\n" + run.error_text(1500))
    info = " ".join(m.text for m in run.messages if m.severity == "information")
    if info.strip() == "[]":
        return GateResult(True, "tested", f"{cases} cases, no counterexample")
    if info.strip():
        return GateResult(False, "tested", f"counterexample: {info.strip()[:300]}")
    return GateResult(False, "tested", "Lean did not return a test result")


def toolchain_header() -> str:
    return "import Attest\nopen Attest\nset_option maxRecDepth 4000\n\n"


def cheap_gate(statement: str, work: Path) -> GateResult:
    text = toolchain_header() + f"theorem cheap_try : {statement} := by\n  first\n  | omega\n  | (intros; omega)\n  | decide\n  | simp_all\n  | grind\n"
    f = work / f"cheap-{sha(statement)}.lean"
    work.mkdir(parents=True, exist_ok=True)
    f.write_text(text, encoding="utf-8")
    run = toolchain.check_file(f, timeout=120)
    if run.ok:
        return GateResult(False, "not cheap", "the fixed tactics prove it: state it as a lemma and prove it instead")
    return GateResult(True, "not cheap", "the fixed tactic ladder did not prove it")


def discharge(registry: Registry, record: AssumptionRecord, work: Path, tactics: str = DISCHARGE_TACTICS) -> GateResult:
    """Try a checked proof, then look for a counterexample using a different seed."""
    from .lean import prover

    if record.status != "approved" or record.statement_hash != sha(record.statement):
        return GateResult(False, "discharge", "expected a matching approved assumption record")
    try:
        gate.check(record.statement, "stmt")
        parse(record.statement)
        gate.check(tactics, "tactics")
    except gate.GateError as exc:
        return GateResult(False, "discharge", str(exc))
    scope = scope_gate(record.statement, {"model", "pre", "post"})
    if not scope.ok:
        return scope
    text = (toolchain_header() + f"theorem attestAssumptionProof :\n{gate.indent(record.statement, 4)} := by\n"
            f"{gate.indent(tactics, 2)}\n\n-- independent statement check\n"
            f"example :\n{gate.indent(record.statement, 4)} := attestAssumptionProof\n\n"
            "#print axioms attestAssumptionProof\n")
    result = prover.audit_text(text, "attestAssumptionProof", work, timeout=60, tag="assumption")
    if result.ok:
        proof = DischargeProof(tactics=tactics, statement_hash=record.statement_hash,
                               toolchain=toolchain.toolchain_name(), library_hash=toolchain.library_hash())
        update = {"status": "proved", "discharge_proof": proof}
        detail = "proved and kernel-checked"
    else:
        sample = test_gate(record.statement, work, cases=2000, seed=29)
        if not sample.detail.startswith("counterexample: "):
            return GateResult(False, "discharge", result.rejected or result.errors[:400] or "proof still open")
        update = {"status": "refuted", "gates": {**record.gates, "discharge": sample.detail}}
        detail = sample.detail
    current = registry.get(record.id)
    if current != record:
        return GateResult(False, "discharge", "the registry entry changed while it was being checked")
    registry.save(record.model_copy(update=update))
    return GateResult(result.ok, "discharge", detail)


def matching_discharge(record: AssumptionRecord, statement: str) -> str | None:
    p = record.discharge_proof
    if record.status != "proved" or p is None or record.statement != statement:
        return None
    if p.statement_hash != sha(statement) or p.toolchain != toolchain.toolchain_name():
        return None
    return p.tactics if p.library_hash == toolchain.library_hash() else None


REVIEW_SYSTEM = """You review a proposed mathematical assumption for a verification tool. You see only the statement, its justification, and the vocabulary. Answer two questions strictly:
1. plausible: is this a standard, well-known, or clearly true fact about integers/lists? (false if dubious or merely "probably true")
2. restates_goal: does it smuggle in the property of the user's program that is being verified? Facts about standard library functions (List.mergeSort, List.filter, Int.fdiv, ...) and about the Attest vocabulary are general facts, not the goal; the gate that runs before you already rejects anything that mentions the user's program."""

REVIEW_SCHEMA = {"type": "object", "properties": {"plausible": {"type": "boolean"}, "restates_goal": {"type": "boolean"},
                                                  "reason": {"type": "string"}},
                 "required": ["plausible", "restates_goal", "reason"], "additionalProperties": False}


def review_gate(statement: str, justification: str, cache_dir: Path, replay: bool) -> tuple[GateResult, dict]:
    from .agents.llm import run_session
    from .agents.spec import vocabulary_text
    prompt = (f"Statement:\n```lean\n{statement}\n```\nJustification: {justification}\n\nVocabulary:\n```lean\n"
              f"{vocabulary_text()}\n```")
    # Prefer a reviewer from a different model family than the proof agent that proposed the assumption.
    from .agents import codex
    if codex.find_codex() is not None and os.environ.get("ATTEST_REVIEWER", "codex") == "codex":
        try:
            cs = codex.run_codex(cache_dir, "assumption-review", f"{REVIEW_SYSTEM}\n\n{codex.NO_TOOLS}\n\n{prompt}",
                                 schema=REVIEW_SCHEMA, effort="medium", replay=replay)
            if not cs.tool_items and cs.output:
                v = dict(cs.output, reviewer="openai-codex")
                ok = bool(v.get("plausible")) and not v.get("restates_goal", True)
                return GateResult(ok, "reviewed", v.get("reason", "")), v
        except Exception:
            pass  # fall back to a fresh Claude session
    sess = run_session(cache_dir, "assumption-review", REVIEW_SYSTEM, prompt, schema=REVIEW_SCHEMA, effort="medium",
                       max_turns=3, replay=replay)
    v = dict(sess.output or {}, reviewer="claude")
    ok = bool(v.get("plausible")) and not v.get("restates_goal", True)
    return GateResult(ok, "reviewed", v.get("reason", "")), v


Approver = Callable[[AssumptionRecord], bool]


def deny_all(_a: AssumptionRecord) -> bool:
    return False


def console_approver(a: AssumptionRecord) -> bool:
    from rich.prompt import Confirm
    from .report.terminal import console
    console.print(f"\n  [bold yellow]The proof agent asks to ASSUME (not prove):[/bold yellow]\n    {a.statement}")
    console.print(f"  [dim]why: {a.justification}[/dim]")
    for k, g in a.gates.items():
        console.print(f"  [green]✓[/green] {k}: {g}")
    console.print(f"  [dim]reviewer: {a.reviewer.get('reason', '')}[/dim]")
    return Confirm.ask("  Approve this assumption for the whole library? Results using it will say 'proved assuming'",
                       default=False)


def propose(registry: Registry, statement: str, justification: str, forbidden: set[str], work: Path,
            cache_dir: Path, approver: Approver, replay: bool, proposed_for: str = "") -> tuple[AssumptionRecord, str]:
    """Run every gate. Returns the record and a message for the proof agent."""
    statement = " ".join(statement.split())
    for existing in registry.all():
        if existing.statement_hash == sha(statement):
            return existing, f"already registered as {existing.id} ({existing.status})"
    rec = AssumptionRecord(id=f"A_{secrets.token_hex(3)}", statement=statement, justification=justification,
                           statement_hash=sha(statement), proposed_for=proposed_for)

    def reject(g: GateResult, status: str = "rejected"):
        rec.status = status
        rec.gates[g.gate] = "FAILED: " + g.detail
        registry.save(rec)
        return rec, f"rejected by the {g.gate} gate: {g.detail}"
    try:
        gate.check(statement, "stmt")
        parse(statement)
        rec.gates["syntax"] = "ok"
        rec.gates["first-order"] = "ok"
    except gate.GateError as e:
        return reject(GateResult(False, "syntax/first-order", str(e)))
    for g in (scope_gate(statement, forbidden), cheap_gate(statement, work), test_gate(statement, work)):
        if not g.ok:
            return reject(g, "refuted" if g.gate == "tested" and "counterexample" in g.detail else "rejected")
        rec.gates[g.gate] = g.detail or "ok"
    g, verdict = review_gate(statement, justification, cache_dir, replay)
    rec.reviewer = verdict
    if not g.ok:
        return reject(g)
    rec.gates["reviewed"] = g.detail
    if approver(rec):
        rec.status = "approved"
        rec.approved_by = getattr(approver, "label", "developer")
        registry.save(rec)
        return rec, f"approved as {rec.id}; pass it in `assumptions` to use it (at most {MAX_PER_CLAUSE} per clause)"
    rec.status = "pending"
    registry.save(rec)
    return rec, "every automatic gate passed, but the developer has not approved it; prove the goal without it"
