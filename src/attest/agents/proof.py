"""The proof agent.

It runs after the fixed tactic ladder fails. It can only *submit proof text*:
auxiliary lemmas (name, statement, tactics) and one tactic script per clause.
The coordinator inserts that text into the frozen template, runs the syntax gate,
and compiles each clause's file in a fresh directory with the anti-cheat audit.
It cannot read or write files and cannot change the contract or the model.
"""

from __future__ import annotations

import json
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from ..lean import prover, templates, toolchain
from ..lean.templates import Assumption, Lemma, ProofAttempt
from ..records import Contract, LeanModel, ProofResult
from ..store import Store
from .llm import ReplayMiss, ToolDef, ToolError, run_session

ANSWER_SCHEMA = {
    "type": "object",
    "properties": {
        "lemmas": {"type": "array", "items": {
            "type": "object",
            "properties": {"name": {"type": "string"}, "statement": {"type": "string"}, "tactics": {"type": "string"}},
            "required": ["name", "statement", "tactics"], "additionalProperties": False}},
        "proofs": {"type": "array", "items": {
            "type": "object",
            "properties": {"clause": {"type": "string"}, "tactics": {"type": "string"}},
            "required": ["clause", "tactics"], "additionalProperties": False}},
        "notes": {"type": "string"},
    },
    "required": ["lemmas", "proofs", "notes"],
    "additionalProperties": False,
}

SYSTEM = """You are the proof agent of Attest. You prove, in Lean 4 (v4.36, core library only, no Mathlib), that a Lean model of a Python function satisfies the clauses of an approved contract.

You cannot change the contract, the model, or the theorem statements. You submit only:
* auxiliary lemmas: a name, a statement (a Lean proposition), and a tactic proof;
* one tactic script per clause, which becomes the body of `theorem <clause>_holds ... := by`.
All text passes a syntax gate: no `sorry`, `admit`, `native_decide`, `axiom`, `#` commands, `set_option`, `open`, attributes, metaprogramming (`run_tac`, `elab`, ...), `Classical`, or new definitions. Lemma statements cannot use `by`.

Use the check_proof tool to compile attempts; it reports, per clause, PROVED or Lean's errors (including unsolved goals). Iterate until every clause is proved or you are truly stuck. Your final answer must repeat the lemmas and per-clause tactics that the tool reported as PROVED.

Facts about the models:
* `model` returns `Except PyError α`; `PyResult.sat (.ok a) p = p a` and `PyResult.sat (.error e) p = false` are simp lemmas.
* Loops are tail-recursive helpers (`loop_N`) defined with `partial_fixpoint`. They have no structural recursion: unfold them with their equation lemma `loop_N.eq_1` (e.g. `rw [loop_N.eq_1]`). To prove things about a loop, state a lemma about the helper for all arguments satisfying an invariant, and prove it by strong induction on a natural-number measure, e.g.
    `theorem inv : ∀ (n : Nat) (lo hi : Int), (hi - lo).toNat = n → <invariant> → <property of loop_N ... lo hi>`
    with `intro n; induction n using Nat.strong_induction_on with | _ n ih => ...` then `rw [loop_N.eq_1]`, split on the `if`, use `ih` with a smaller measure.
* `py_getitem_of_bounds` rewrites an in-bounds Python index; `Int.fdiv` is floor division (`Int.fdiv_nonneg`, `Int.ediv` facts may help; for nonnegative operands `Int.fdiv a b = a / b` via `Int.fdiv_eq_ediv`), `omega` handles linear integer arithmetic (it does not know `Int.fdiv` unless you rewrite it to `/`).
* `isSorted xs = decide (xs.Pairwise (· ≤ ·))`; `allBefore xs r p = (xs.take r.toNat).all p`; `allFrom xs r p = (xs.drop r.toNat).all p`; `isInsertionIndex xs i = decide (0 ≤ i ∧ i ≤ xs.length)`.
* Useful core tactics: simp, simp_all, omega, grind, split, rcases, obtain, induction, cases, exact, apply, refine, constructor, intro, rw, have, show, unfold, decide.

Prefer short, robust scripts. Prove shared facts once as lemmas and reuse them across clauses."""


def _check_all(contract: Contract, model: LeanModel, lemmas: list[Lemma], proofs: dict[str, str],
               build_root: Path, assumptions: dict[str, list[Assumption]] | None = None) -> dict[str, prover.CheckOutcome]:
    def one(cid):
        att = ProofAttempt(cid, proofs[cid], lemmas, (assumptions or {}).get(cid, []))
        return cid, prover.check_attempt(contract, model, att, build_root)
    with ThreadPoolExecutor(max_workers=4) as ex:
        return dict(ex.map(one, list(proofs)))


def _report(outs: dict[str, prover.CheckOutcome]) -> str:
    lines = []
    for cid, oc in outs.items():
        if oc.ok:
            lines.append(f"{cid}: PROVED (axioms: {', '.join(oc.axioms) or 'none'})")
        elif oc.rejected:
            lines.append(f"{cid}: REJECTED: {oc.rejected}")
        else:
            lines.append(f"{cid}: FAILED\n{_trim(oc.errors)}")
    return "\n\n".join(lines)


def _trim(errors: str, limit: int = 5000) -> str:
    return errors if len(errors) <= limit else errors[:limit] + "\n... (truncated)"


def prompt_for(contract: Contract, model: LeanModel, clause_ids: list[str], ladder_errors: str) -> str:
    lib = toolchain.lean_project() / "Attest"
    context = templates.contract_module(contract, model)
    stmts = "\n\n".join(f"theorem {cid}_holds {templates.theorem_statement(contract, contract.clause(cid), model=model)}"
                        for cid in clause_ids)
    return (f"## The frozen file (contract and model)\n```lean\n{context}\n```\n\n"
            f"## Theorems to prove (you supply the `by` blocks)\n```lean\n{stmts}\n```\n\n"
            f"## Attest library (imported, namespace Attest open)\n```lean\n"
            f"{(lib / 'PyPrelude.lean').read_text(encoding='utf-8')}\n\n{(lib / 'Vocab.lean').read_text(encoding='utf-8')}\n```\n\n"
            # Ladder error text varies between runs (which alternative timed out); keep the prompt stable so
            # sessions can be recorded and replayed. The agent sees real errors through check_proof.
            "## Status\nThe fixed tactic ladder (simp, omega, grind, split) did not prove these clauses.\n\n"
            "Prove every listed clause. Use check_proof early and often.")


def run_proof_agent(store: Store, contract: Contract, model: LeanModel, clause_ids: list[str], ladder_errors: str,
                    *, replay: bool, log=None, max_turns: int = 60, effort: str = "high", approver=None
                    ) -> tuple[dict[str, ProofResult], dict[str, ProofAttempt], float]:
    from .. import assumptions as asm
    import re as _re
    build_root = store.build / "proof-agent"
    state: dict = {"best": {}, "checks": 0}
    registry = asm.Registry(store.root)
    forbidden = {"model", "pre", "post"} | {c.id for c in contract.pre + contract.post} | \
        set(_re.findall(r"^def\s+([A-Za-z_][\w']*)", model.text, flags=_re.M))

    def resolve(ids_by_clause: dict[str, list[str]]) -> dict[str, list[Assumption]]:
        out = {}
        for cid, ids in ids_by_clause.items():
            if len(ids) > asm.MAX_PER_CLAUSE:
                raise ToolError(f"at most {asm.MAX_PER_CLAUSE} assumptions per clause")
            recs = []
            for i in ids:
                r = registry.get(i)
                if r is None or r.status != "approved":
                    raise ToolError(f"assumption {i} is not approved; only approved assumptions can be used")
                recs.append(Assumption(r.id, r.statement))
            out[cid] = recs
        return out

    async def propose_assumption(args: dict) -> str:
        import anyio
        rec, msg = await anyio.to_thread.run_sync(lambda: asm.propose(
            registry, args["statement"], args.get("justification", ""), forbidden, build_root / "assumptions",
            store.root / "llm-cache", approver or asm.deny_all, replay, proposed_for=contract.function))
        if log:
            log("assumption_proposed", id=rec.id, status=rec.status)
        return msg

    async def check_proof(args: dict) -> str:
        import anyio
        try:
            lemmas = [Lemma(**l) for l in (json.loads(args["lemmas_json"]) if args.get("lemmas_json") else [])]
            proofs = json.loads(args["proofs_json"])
            if isinstance(proofs, list):
                proofs = {p["clause"]: p["tactics"] for p in proofs}
            used = resolve(json.loads(args["assumptions_json"])) if args.get("assumptions_json") else {}
        except ToolError:
            raise
        except Exception as e:
            raise ToolError(f"could not read the attempt: {e}. lemmas_json is a JSON array of "
                            '{"name","statement","tactics"}; proofs_json maps clause ids to tactic scripts.')
        unknown = [c for c in proofs if c not in clause_ids]
        if unknown:
            raise ToolError(f"unknown clause ids {unknown}; prove {clause_ids}")
        outs = await anyio.to_thread.run_sync(lambda: _check_all(contract, model, lemmas, proofs, build_root, used))
        state["checks"] += 1
        for cid, oc in outs.items():
            better = cid not in state["best"] or (state["best"][cid][1].assumptions and not oc.assumptions)
            if oc.ok and better:
                state["best"][cid] = (ProofAttempt(cid, proofs[cid], lemmas, used.get(cid, [])), oc)
        if log:
            log("proof_agent_check", clauses=",".join(f"{c}:{'ok' if o.ok else 'x'}" for c, o in outs.items()))
        return _report(outs)

    tool = ToolDef(
        name="check_proof",
        description=("Compile proof attempts. `lemmas_json`: JSON array of auxiliary lemmas "
                     '[{"name": ..., "statement": ..., "tactics": ...}] (shared by every clause). '
                     "`proofs_json`: JSON object mapping clause ids to tactic scripts. Returns PROVED or "
                     "Lean's errors per clause."),
        input_schema={"type": "object", "properties": {"lemmas_json": {"type": "string"},
                                                       "proofs_json": {"type": "string"},
                                                       "assumptions_json": {"type": "string"}},
                      "required": ["lemmas_json", "proofs_json"]},
        handler=check_proof)
    propose_tool = ToolDef(
        name="propose_assumption",
        description=("Last resort. Propose a general fact to ASSUME instead of prove, as `∀ (x : T) ..., P` over data "
                     "(Int, Nat, Bool, List Int, List Nat, Int × Int) that does not mention the task (no model, "
                     "contract, clauses or loop helpers). It must survive testing, resist the cheap tactics, pass an "
                     "independent review, and be approved by the developer. If approved, pass "
                     '`assumptions_json` = {"<clause>": ["<id>"]} to check_proof; the result will say '
                     "'proved assuming'. Prefer real proofs."),
        input_schema={"type": "object", "properties": {"statement": {"type": "string"},
                                                       "justification": {"type": "string"}},
                      "required": ["statement", "justification"]},
        handler=propose_assumption)
    t0 = time.time()
    sess = run_session(store.root / "llm-cache", "prover", SYSTEM, prompt_for(contract, model, clause_ids, ladder_errors),
                       schema=ANSWER_SCHEMA,
                       # Only offer assumptions when someone can approve them.
                       tools=[tool, propose_tool] if approver not in (None, asm.deny_all) else [tool],
                       effort=effort, max_turns=max_turns,
                       replay=replay)
    results: dict[str, ProofResult] = {}
    attempts: dict[str, ProofAttempt] = {}
    # Always re-check the final answer ourselves (replayed sessions never ran the tool).
    out = sess.output or {}
    lemmas = [Lemma(**l) for l in out.get("lemmas", [])]
    final = {p["clause"]: p["tactics"] for p in out.get("proofs", []) if p.get("clause") in clause_ids}
    checked = _check_all(contract, model, lemmas, final, build_root) if final else {}
    for cid in clause_ids:
        oc = checked.get(cid)
        if oc is not None and oc.ok:
            attempts[cid] = ProofAttempt(cid, final[cid], lemmas)
        elif cid in state["best"]:
            attempts[cid], oc = state["best"][cid]
        how = f"proof agent ({sess.turns} turns, {state['checks']} checks{', replayed' if sess.replayed else ''})"
        if cid in attempts:
            used_ids = [a.id for a in attempts[cid].assumptions]
            results[cid] = ProofResult(clause_id=cid, status="proved-assuming" if used_ids else "proved", method=how,
                                       tactics=attempts[cid].tactics, axioms=oc.axioms, assumptions=used_ids,
                                       seconds=time.time() - t0)
        else:
            detail = (oc.rejected or oc.errors[:1500]) if oc else (out.get("notes", "") or "no proof found")
            results[cid] = ProofResult(clause_id=cid, status="open", method=how, detail=detail,
                                       seconds=time.time() - t0)
    return results, attempts, sess.cost_usd


def make_proof_agent(store: Store, *, replay: bool, log=None, approver=None):
    def agent(contract: Contract, model: LeanModel, clause_ids: list[str], details: str):
        try:
            return run_proof_agent(store, contract, model, clause_ids, details, replay=replay, log=log, approver=approver)
        except ReplayMiss as e:
            if log:
                log("proof_recording_missing", clauses=clause_ids, detail=str(e))
            return ({cid: ProofResult(clause_id=cid, status="open", method="no recorded proof session",
                                      detail="The fixed tactics did not prove this clause and no matching proof session was recorded.")
                     for cid in clause_ids}, {}, 0.0)
    return agent
