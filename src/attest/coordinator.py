"""The Build-and-verify coordinator.

Both jobs start from one brief:
* the spec agent drafts an implementation-blind contract from the evidence bundle;
* the coding agent implements the function in an isolated worktree.

Questions are asked while coding continues. Approval freezes the contract. Each
source snapshot is checked against the frozen contract; a violation goes back to
the coding agent with the witness, and the next revision is checked against the
same contract hash. Proof runs on the final snapshot.
"""

from __future__ import annotations

import ast
import json
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

import anyio

from . import pipeline
from .agents import spec
from .agents.coding import CodingAdapter, ScriptedCoder, SdkCoder, make_worktree
from .agents.llm import Conversation
from .agents.session import approved_examples, make_asker, settle
from .evidence.engine import EvidenceConfig
from .pytypes import UnsupportedType, parse_type, show_args
from .questions import Asker
from .records import Brief, Contract, EvidenceBundle, LeanModel, Signature, Snapshot
from .report import terminal
from .store import EventLog, Store
from .workflow import finish, make_model


@dataclass
class Task:
    root: Path
    task_id: str
    brief: str
    target_file: str
    function: str
    signature: Signature
    project: Optional[Path] = None
    scripted: list[Path] = field(default_factory=list)
    reference_model: Optional[Path] = None
    intent: Optional[Path] = None
    workspace: bool = False

    @classmethod
    def from_target(cls, root: Path, source: Path, function: str, brief_path: Path) -> "Task":
        """Start from an annotated function or stub in a developer's working tree."""
        from .pysource import signature_of

        root, source = root.resolve(), source.resolve()
        if not source.is_relative_to(root):
            raise ValueError("the target must be inside the repository")
        target = source.relative_to(root).as_posix()
        brief = brief_path.read_text(encoding="utf-8").strip()
        if not brief:
            raise ValueError("the brief is empty")
        sig = signature_of(source.read_text(encoding="utf-8"), function)
        return cls(root=root, task_id=f"{target}::{function}", brief=brief, target_file=target,
                   function=function, signature=sig, project=root, workspace=True)

    @classmethod
    def load(cls, path: Path) -> "Task":
        path = path.resolve()
        root = path.parent
        j = json.loads(path.read_text(encoding="utf-8"))
        from .pysource import record_types, signature_of
        declaration = j["signature"] + ":\n    ...\n"
        project = (root / j["project"]) if j.get("project") else None
        try:
            sig = signature_of(declaration, j["function"])
        except UnsupportedType:
            source = project / j["target_file"] if project else None
            if source is None or not source.is_file():
                raise
            aliases = record_types(ast.parse(source.read_text(encoding="utf-8")))
            sig = signature_of(declaration, j["function"], aliases=aliases)
        return cls(root=root, task_id=j["task_id"], brief=(root / j["brief"]).read_text(encoding="utf-8"),
                   target_file=j["target_file"], function=j["function"], signature=sig,
                   project=project,
                   scripted=[root / p for p in j.get("scripted_revisions", [])],
                   reference_model=(root / j["reference_model"]) if j.get("reference_model") else None,
                   intent=(root / j["intent"]) if j.get("intent") else None)


def witness_feedback(contract: Contract, result) -> str:
    types = [parse_type(p.py_type) for p in contract.signature.params]
    lines = []
    for t in result.tests:
        for w in t.witnesses:
            got = f"raised {w.python_raised}" if w.python_raised else f"returned {terminal._show(w.python_output)}"
            lines.append(f"- {show_args(contract.function, w.args, types)} {got}; required: {w.expected}")
    uniq = list(dict.fromkeys(lines))[:4]
    clauses = "\n".join(f"- {c.english}" for c in contract.pre + contract.post)
    return "Counterexamples:\n" + "\n".join(uniq) + "\n\nThe approved contract says:\n" + clauses


def build(store: Store, task: Task, *, agent: str = "scripted", answers: Optional[Path] = None,
          auto_approve: bool = False, replay: bool = False, use_reference_model: bool = False,
          translate: bool = True, prove: bool = True, use_proof_agent: bool = True, max_rounds: int = 3,
          cfg: EvidenceConfig | None = None, simulated_user: bool = False, ensemble: int = 1,
          variant: str = "parallel", cross_vendor: bool = False, reuse_specs: bool = False,
          spec_vendor: str = "claude", asker: Asker | None = None):
    """Run independent agents, a separate code-visible drafter, or the same-session evaluation baseline."""
    same_session = variant == "same-session"
    if same_session and (agent != "sdk" or spec_vendor != "claude" or cross_vendor or ensemble != 1):
        raise ValueError("the same-session baseline requires a single Claude SDK coder and drafter")
    cfg = cfg or EvidenceConfig()
    run_id = store.new_run_id()
    rd = store.run_dir(run_id)

    def echo(rec):
        terminal.console.print(f"  [dim]{rec['t']:7.1f}s  {rec['event']}"
                               + "".join(f" {k}={v}" for k, v in rec.items()
                                         if k in ("job", "contract", "source", "label", "verdict", "decision", "clause",
                                                  "status", "questions", "round")) + "[/dim]")

    log = EventLog(rd / "events.jsonl", echo=echo)
    terminal.rule(f"build {task.function}")
    log("run_started", mode="build", task=task.task_id, agent=agent, variant=variant)

    worktree = make_worktree(store.root, run_id, task.project)
    conversation = Conversation(worktree) if same_session else None
    baseline = (worktree / task.target_file).read_bytes() if task.workspace else None
    if agent == "scripted":
        coder: CodingAdapter = ScriptedCoder(worktree, task.target_file, task.function, task.scripted)
    elif agent == "codex":
        from .agents.codex import CodexCoder
        coder = CodexCoder(worktree, task.target_file, task.function, store.root / "llm-cache", replay, log=log)
    else:
        options = {"conversation": conversation} if conversation else {}
        coder = SdkCoder(worktree, task.target_file, task.function, store.root / "llm-cache", replay,
                         log=log, **options)

    bundle = EvidenceBundle(
        brief=task.brief, signature=task.signature.render() + ": ..." + task.signature.record_context(),
        decisions=[f"{d.question} → accepted {d.accepted} ({d.scope})" for d in store.decisions(task.function)],
        approved_examples=approved_examples(store, task.signature, task.brief) if reuse_specs else [],
    ).finalize()
    (rd / "evidence-bundle.json").write_text(bundle.model_dump_json(indent=2), encoding="utf-8")
    asker = asker or make_asker(answers or (task.intent if simulated_user else None), task.function, auto_approve)

    state: dict = {"requirements": [], "snapshot": None, "coding_done": False}

    async def spec_job():
        b = bundle
        if variant in ("sequential", "single", "same-session"):
            while not state["coding_done"]:
                await anyio.sleep(0.1)
        if variant == "single":
            # Code-visible baseline. This supplies the implementation to a separate spec session.
            code = state["snapshot"].source
            b = bundle.model_copy(update={"brief": bundle.brief + "\n\n## The implementation you wrote\n```python\n"
                                          + code + "\n```"}).finalize()
        state["bundle"] = b
        log("job_started", job="spec", bundle=b.hash, variant=variant)
        request_hash = continued_from = None
        if spec_vendor == "codex":
            from .agents.codex import draft_contract_codex
            c = await anyio.to_thread.run_sync(
                lambda: draft_contract_codex(b, task.signature, store.root / "llm-cache", replay=replay, log=log))
            if c is None:
                raise RuntimeError("the independent Codex drafter did not produce an accepted contract")
            spec_cost, replayed = 0.0, replay
        else:
            options = ({"conversation": conversation, "implementation": state["snapshot"].source}
                       if conversation else {})
            c, sess, request = await anyio.to_thread.run_sync(
                lambda: spec.draft_contract(b, task.signature, store.root / "llm-cache", replay=replay, **options))
            if variant == "single":
                c = c.model_copy(update={"drafted_by": c.drafted_by + " (saw the implementation)"})
            (rd / "spec-request.json").write_text(json.dumps(request, indent=2), encoding="utf-8")
            (rd / "spec-transcript.json").write_text(json.dumps(sess.transcript, indent=2, default=str), encoding="utf-8")
            spec_cost, replayed = sess.cost_usd, sess.replayed
            request_hash, continued_from = sess.request_hash, sess.continued_from
        if ensemble > 1 or cross_vendor:
            from .agents.session import with_ensemble
            c = await anyio.to_thread.run_sync(lambda: with_ensemble(store, c, bundle, task.signature, ensemble,
                                                                     replay=replay, log=log,
                                                                     cross_vendor=cross_vendor))
        log("spec_draft_ready", job="spec", contract=c.revision, questions=len(c.open_questions),
            cost_usd=spec_cost, replayed=replayed, coding_done=state["coding_done"], vendor=spec_vendor,
            request_hash=request_hash, continued_from=continued_from)
        state["spec_cost"] = spec_cost
        state["draft"] = c

    async def coding_job():
        log("job_started", job="coding", label=coder.label)
        snap = await anyio.to_thread.run_sync(lambda: coder.start(task.brief, task.signature, []))
        state["snapshot"] = snap
        state["coding_done"] = True
        log("snapshot_handoff", job="coding", source=snap.revision, label=snap.label)

    async def settle_job():
        # Wait for the draft, then ask questions while coding may still be running.
        while "draft" not in state:
            await anyio.sleep(0.2)
        c, approved = await anyio.to_thread.run_sync(lambda: settle(
            store, run_id, state["draft"], asker, log, rule_context=spec.render_bundle(state.get("bundle", bundle)),
            rule_replay=replay, conversation=conversation))
        for d in store.decisions(task.function):
            if d.run_id == run_id:
                state["requirements"].append(f"For {show_args(task.function, d.args)}, return "
                                             f"{' or '.join(terminal._show(a) for a in d.accepted)}"
                                             + (f" ({d.rule_english})" if d.rule_english else ""))
        if state["requirements"]:
            log("intent_resolved", job="spec", count=len(state["requirements"]),
                before_first_snapshot=not state["coding_done"])
        state["contract"], state["approved"] = c, approved

    async def main():
        async with anyio.create_task_group() as tg:
            tg.start_soon(spec_job)
            tg.start_soon(coding_job)
            tg.start_soon(settle_job)

    anyio.run(main)
    snapshot: Snapshot = state["snapshot"]
    if same_session and coder.snapshot(snapshot.label).revision != snapshot.revision:
        raise RuntimeError("the candidate changed during contract drafting or review")
    contract: Contract = state["contract"]
    approved: bool = state["approved"]
    store.save_contract(contract, approved=approved, source=store.repo / task.target_file)
    log("contract_frozen", contract=contract.revision)
    if state["requirements"]:
        log("requirements_sent", job="coding", count=len(state["requirements"]), source=snapshot.revision,
            before_handoff=False)
        snapshot = coder.update(state["requirements"])
        log("snapshot_handoff", job="coding", source=snapshot.revision, label=snapshot.label)

    proof_agent = None
    out = None
    for rnd in range(1, max_rounds + 1):
        model, unsupported = (None, [])
        if use_reference_model and task.reference_model:
            model = LeanModel(function=task.function, text=task.reference_model.read_text(encoding="utf-8"),
                              provenance="hand-written", source_revision=snapshot.revision).finalize()
        elif translate:
            model, unsupported = make_model(snapshot, contract, None, True)
        if prove and use_proof_agent and model is not None and proof_agent is None:
            from .agents.proof import make_proof_agent
            from .workflow import default_approver
            proof_agent = make_proof_agent(store, replay=replay, log=log, approver=default_approver())
        terminal.console.print(f"  [bold]round {rnd}[/bold]: checking {snapshot.label} (source {snapshot.revision}) "
                               f"against frozen contract {contract.revision}")
        if model is not None:
            terminal.console.print(f"  [dim]Lean model: {model.provenance} {model.translator_version} "
                                   f"(revision {model.revision})[/dim]")
        for u in unsupported:
            terminal.console.print(f"  [magenta]unsupported:[/magenta] {u} [dim](testing evidence only)[/dim]")
        log("check_round", round=rnd, source=snapshot.revision, contract=contract.revision)
        out = finish(store, run_id, Path(snapshot.path), snapshot, contract, model, approved, cfg, prove,
                     proof_agent, log, unsupported, approval_source=store.repo / task.target_file if task.workspace else None)
        terminal.result(out.result, contract)
        if out.result.verdict != "violation" or rnd == max_rounds:
            break
        fb = witness_feedback(contract, out.result)
        first_witness = next((w for t in out.result.tests for w in t.witnesses), None)
        log("witness_sent", job="coding", round=rnd, contract=contract.revision,
            witness=first_witness.model_dump(mode="json") if first_witness else None)
        terminal.console.print("  [bold]→ coding agent[/bold] " + fb.splitlines()[1])
        snapshot = coder.fix(fb, state["requirements"])
        log("snapshot_handoff", job="coding", source=snapshot.revision, label=snapshot.label)
    rule_cost = sum(e["cost_usd"] for e in log.events() if e["event"] == "rule_session")
    log("run_finished", verdict=out.result.verdict if out else "error",
        cost_usd=round(state.get("spec_cost", 0) + coder.cost_usd + rule_cost, 4))
    timeline(log)
    if out is not None:
        from .workflow import save_report
        out.candidate_path = rd / "candidate.py"
        out.candidate_path.write_text(snapshot.source, encoding="utf-8", newline="\n")
        if baseline is not None:
            from .handoff import save
            try:
                out.patch_path = save(rd, task.target_file, baseline, snapshot, store.decisions(task.function),
                                      workspace=store.repo)
            except (OSError, ValueError, subprocess.SubprocessError) as e:
                log("patch_unavailable", detail=str(e))
                terminal.console.print(f"  Patch unavailable · {e}", style="yellow", markup=False)
        save_report(store, run_id, contract, out)
        terminal.console.print(f"  [dim]Checked Python for {task.target_file}  {out.candidate_path}[/dim]")
        if out.patch_path:
            terminal.console.print(f"  Review patch  {out.patch_path}", markup=False)
    return out, contract, run_id


def timeline(log: EventLog) -> None:
    ev = log.events()
    starts = {e.get("job"): e["t"] for e in ev if e["event"] == "job_started"}
    draft = next((e["t"] for e in ev if e["event"] == "spec_draft_ready"), None)
    hand = next((e["t"] for e in ev if e["event"] == "snapshot_handoff"), None)
    if "spec" in starts and "coding" in starts and draft is not None and hand is not None:
        overlap = max(0.0, min(draft, hand) - max(starts["spec"], starts["coding"]))
        terminal.console.print(f"  [dim]timeline: spec job {starts['spec']:.1f}s→{draft:.1f}s, coding job "
                               f"{starts['coding']:.1f}s→{hand:.1f}s, overlapping for {overlap:.1f}s[/dim]")
