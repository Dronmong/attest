"""Drafting a contract with the spec agent, asking questions, and approval."""

from __future__ import annotations

import json
import re
from dataclasses import asdict, replace
from pathlib import Path
from typing import Optional

from ..evidence.engine import EvidenceConfig
from ..evidence.rules import declined_outputs, narrow_inferred_examples, preview_rule
from ..pysource import body_fingerprints, docstring_of, leaks, signature_of, stub_of, tests_mentioning
from ..questions import ApprovalChoice, Asker, ConsoleAsker, SimulatedUser, apply_answer
from ..records import Contract, EvidenceBundle, Signature, Snapshot
from ..report import terminal
from ..store import EventLog, Store
from . import spec
from .llm import Conversation, ReplayMiss


def approved_examples(store: Store, sig: Signature, brief: str, limit: int = 3) -> list[str]:
    """Find approved contracts for other functions with the same Python input and output types."""
    from ..pytypes import UnsupportedType, parse_type

    def types(s: Signature):
        return [parse_type(p.py_type) for p in s.params], parse_type(s.returns)

    def words(text: str) -> set[str]:
        return set(re.findall(r"[a-z0-9]{3,}", text.lower()))

    target_types = types(sig)
    terms = words(f"{sig.function} {brief}")
    candidates = []
    for fn, _ in store.approved_functions():
        if fn == sig.function:
            continue
        c = store.approved_contract(fn)
        if not c or not c.post:
            continue
        try:
            if types(c.signature) != target_types:
                continue
        except (SyntaxError, UnsupportedType):
            continue
        clauses = c.pre + c.post
        title = f"`{c.signature.render()}` · approved contract `{c.revision}`"
        lines = [f"- {kind} · {cl.english}\n  Lean `{cl.lean}`"
                 for kind, group in (("precondition", c.pre), ("postcondition", c.post)) for cl in group]
        example = "\n".join([title, *lines])
        if len(example) <= 1600:
            relevance = len(terms & words(fn + " " + " ".join(cl.english for cl in clauses)))
            candidates.append((-relevance, fn, example))
    return [row[2] for row in sorted(candidates)[:limit]]


def bundle_for_existing(store: Store, path: Path, function: str, snapshot: Snapshot, *,
                        reuse_specs: bool = False) -> tuple[EvidenceBundle, Signature]:
    """Intent evidence for an existing function. The function body is removed before anything is collected."""
    sig = signature_of(snapshot.source, function)
    stub = stub_of(snapshot.source, function)
    decisions = [f"{d.question} → accepted {d.accepted} ({d.scope})" for d in store.decisions(function)]
    fps = body_fingerprints(snapshot.source, function)
    tests = []
    for t in tests_mentioning(store.repo, function, exclude=path):
        hit = leaks(t, fps)
        if hit:  # a test that repeats the implementation is not independent evidence
            terminal.console.print(f"  [yellow]withheld a test that repeats the implementation[/yellow] [dim]({hit[0][:60]})[/dim]")
            continue
        tests.append(t)
    brief = f"Verify the existing function `{function}` in `{path.name}`. Its intent is stated by its " \
            "signature and docstring (and by any tests shown). The body has been withheld on purpose."
    examples = approved_examples(store, sig, docstring_of(snapshot.source, function)) if reuse_specs else []
    b = EvidenceBundle(
        brief=brief,
        signature=stub + sig.record_context(), docstring=docstring_of(snapshot.source, function), tests=tests, decisions=decisions,
        approved_examples=[e for e in examples if not leaks(e, fps)],
    ).finalize()
    return b, sig


def make_asker(answers: Optional[Path], function: str, auto_approve: bool) -> Asker:
    if answers is not None:
        return SimulatedUser(answers, function)
    return ConsoleAsker(auto_approve=auto_approve)


def show_draft(c: Contract) -> None:
    terminal.contract(c, approved=False)
    for q in c.open_questions:
        terminal.console.print(f"  [cyan]open question[/cyan] {q.question}")


def with_ensemble(store: Store, c: Contract, bundle: EvidenceBundle, sig: Signature, n: int, *, replay: bool,
                  log: EventLog, source_path: Path | None = None, cross_vendor: bool = False) -> Contract:
    """Add independent drafts (optionally one from another model family) and turn disagreements into questions."""
    from . import ensemble
    extra = ensemble.draft_ensemble(bundle, sig, store.root / "llm-cache", n - 1, replay=replay) if n > 1 else []
    if cross_vendor:
        from .codex import draft_contract_codex
        cx = draft_contract_codex(bundle, sig, store.root / "llm-cache", replay=replay, log=log)
        if cx is not None:
            extra.append(cx)
        else:
            terminal.console.print("  [yellow]the Codex draft was not usable (did not compile, or used tools)[/yellow]")
    drafts = [c] + extra
    current = None
    if source_path is not None:
        from ..evidence.pyrunner import PyRunner
        from ..pytypes import Domain, exhaustive, fit_domain, parse_type
        import json as _json
        types = [parse_type(p.py_type) for p in sig.params]
        inputs, _ = exhaustive(types, fit_domain(types, Domain(-3, 3, 3), 3000), cap=3000)
        from ..sources import snapshot_of
        snapshot = snapshot_of(source_path, sig.function, boundary=store.repo)
        with PyRunner(source_path, sig.function, types, timeout=1.0, return_type=parse_type(sig.returns), snapshot=snapshot) as r:
            current = {_json.dumps(o.args): o.out for o in r.run(inputs) if o.ok}
    dis = ensemble.disagreements(drafts, spec.spec_build_root(), current)
    qs = ensemble.to_questions(dis, drafts)
    log("ensemble_done", drafts=len(drafts), disagreements=len(dis), questions=len(qs))
    terminal.console.print(f"  [dim]ensemble: {len(drafts)} independent drafts, {len(dis)} inputs where they "
                           f"disagree[/dim]")
    return ensemble.merge(drafts, qs)


def draft_and_settle(store: Store, run_id: str, bundle: EvidenceBundle, sig: Signature, asker: Asker, *,
                     replay: bool, log: EventLog, ensemble_n: int = 1,
                     source_path: Path | None = None, cross_vendor: bool = False) -> tuple[Contract, bool]:
    rd = store.run_dir(run_id)
    log("spec_job_started", bundle=bundle.hash)
    (rd / "evidence-bundle.json").write_text(bundle.model_dump_json(indent=2), encoding="utf-8")
    c, sess, request = spec.draft_contract(bundle, sig, store.root / "llm-cache", replay=replay)
    (rd / "spec-request.json").write_text(json.dumps(request, indent=2), encoding="utf-8")
    (rd / "spec-transcript.json").write_text(json.dumps(sess.transcript, indent=2, default=str), encoding="utf-8")
    problems = spec.check_draft(c)
    log("spec_draft_ready", contract=c.revision, clauses=len(c.pre) + len(c.post), questions=len(c.open_questions),
        cost_usd=sess.cost_usd, replayed=sess.replayed, problems=problems)
    if problems:
        terminal.console.print("  [yellow]The draft still has problems:[/yellow] " + "; ".join(problems)[:600])
    terminal.console.print(f"  [dim]spec agent: {sess.turns} turns, ${sess.cost_usd:.3f}"
                           f"{' (replayed)' if sess.replayed else ''}[/dim]")
    if ensemble_n > 1 or cross_vendor:
        c = with_ensemble(store, c, bundle, sig, ensemble_n, replay=replay, log=log, source_path=source_path,
                          cross_vendor=cross_vendor)
    return settle(store, run_id, c, asker, log, rule_context=spec.render_bundle(bundle), rule_replay=replay)


def settle(store: Store, run_id: str, c: Contract, asker: Asker, log: EventLog,
           rule_context: str | None = None, rule_replay: bool = False,
           conversation: Conversation | None = None) -> tuple[Contract, bool]:
    """Ask the open questions, then get approval. Returns (contract, approved)."""
    for q in list(c.open_questions):
        log("question_asked", id=q.id, question=q.question, args=q.args,
            options=[{"output": c.output, "meaning": c.description} for c in q.candidates])
        a = asker.answer(q, c)
        new, d = apply_answer(c, q, replace(a, scope="example"), run_id)
        if d is None:
            log("question_deferred", id=q.id)
            terminal.console.print("  [yellow]deferred[/yellow]: the behaviour stays undecided and unchecked")
            continue
        clause = None
        if a.rule_lean:
            trial, rule_decision = apply_answer(c, q, replace(a, scope="rule"), run_id)
            clause = trial.post[-1]
        elif rule_context is not None and declined_outputs(q, d.accepted):
            try:
                clause = spec.propose_rule(new, q.question, q.args, d.accepted, rule_context,
                                           store.root / "llm-cache", replay=rule_replay, conversation=conversation, log=log)
            except ReplayMiss as e:
                if conversation is not None:
                    raise
                log("rule_recording_missing", id=q.id, detail=str(e))
                terminal.console.print("  [yellow]No recorded rule proposal for this answer. Saving the example.[/yellow]")
            if clause is not None:
                trial = new.model_copy(update={"post": [*new.post, clause],
                                              "examples": [*new.examples[:-1], new.examples[-1].model_copy(
                                                  update={"scope": "rule"})]}).finalize()
                rule_decision = d.model_copy(update={"scope": "rule", "rule_english": clause.english,
                                                     "rule_lean": clause.lean})
        if clause is not None:
            preview = preview_rule(new, q, d.accepted, clause, store.build)
            narrowed = []
            if not preview.problem:
                trial, narrowed = narrow_inferred_examples(trial, clause.id, store.build)
            # Open questions are checked at drafting time. They can be resolved independently of this answer.
            from ..pipeline import contract_with_decisions
            checked = contract_with_decisions(trial, store.decisions(c.function))
            problems = [preview.problem] if preview.problem else spec.check_draft(
                checked.model_copy(update={"open_questions": []}))
            log("rule_preview", id=q.id, clause=clause.id, **asdict(preview))
            if problems:
                log("rule_rejected", id=q.id, problems=problems)
                terminal.console.print(f"  {problems[0][:350]} Saving the example.", style="yellow", markup=False)
            elif asker.approve_rule(new, clause, preview, narrowed):
                new, d = trial, rule_decision
                if narrowed:
                    log("draft_examples_revised", id=q.id, examples=[asdict(ex) for ex in narrowed])
                if not a.rule_lean:
                    log("rule_generalized", decision=d.id, clause=clause.id)
                terminal.console.print(f"  Saved rule: {clause.english}", style="green", markup=False)
        c = new
        store.save_decision(d)
        log("question_answered", id=q.id, decision=d.id, accepted=d.accepted, scope=d.scope, by=d.answered_by)
        terminal.console.print(f"  [green]decision {d.id}[/green] ({d.scope}, {d.answered_by}): accepted "
                               f"{d.accepted}")
    show_draft(c)
    choice: ApprovalChoice = asker.approve(c)
    if choice.drop:
        c = c.model_copy(update={"post": [x for x in c.post if x.id not in choice.drop],
                                 "pre": [x for x in c.pre if x.id not in choice.drop]}).finalize()
    log("contract_approved" if choice.approve else "contract_left_draft", contract=c.revision, by=choice.approved_by)
    terminal.console.print(f"  [{'green' if choice.approve else 'yellow'}]contract {c.revision} "
                           f"{'approved' if choice.approve else 'not approved: results are provisional'}"
                           f"[/] [dim]({choice.approved_by})[/dim]")
    return c, choice.approve


def drafting_session(store: Store, run_id: str, path: Path, function: str, snapshot: Snapshot, *,
                     auto_approve: bool, answers: Optional[Path], replay: bool, log: EventLog,
                     cfg: EvidenceConfig, ensemble_n: int = 1, cross_vendor: bool = False,
                     reuse_specs: bool = False) -> tuple[Contract, bool]:
    bundle, sig = bundle_for_existing(store, path, function, snapshot, reuse_specs=reuse_specs)
    asker = make_asker(answers, function, auto_approve)
    return draft_and_settle(store, run_id, bundle, sig, asker, replay=replay, log=log, ensemble_n=ensemble_n,
                            source_path=path, cross_vendor=cross_vendor)
