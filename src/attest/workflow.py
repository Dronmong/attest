"""User-facing workflows: standalone verification (existing code)."""

from __future__ import annotations

from pathlib import Path
from typing import Any, Optional

from . import pipeline
from .evidence.engine import EvidenceConfig
from .lean.proof_inputs import ProofInputs
from .records import Contract, LeanModel, Snapshot
from .report import terminal
from .report.certificate import write_certificate
from .sources import snapshot_of
from .store import EventLog, Store


def default_approver():
    """Assumptions need the developer: ask in an interactive terminal, deny otherwise."""
    import sys
    from . import assumptions as asm
    import os
    if os.environ.get("ATTEST_ASSUMPTIONS", "").lower() == "deny":
        return asm.deny_all
    return asm.console_approver if interactive_console() else asm.deny_all


def interactive_console() -> bool:
    """True only for a real terminal (on Windows, the NUL device claims to be a tty)."""
    import sys
    if sys.stdin is None or not sys.stdin.isatty():
        return False
    if sys.platform == "win32":
        import ctypes
        import msvcrt
        mode = ctypes.c_uint32()
        try:
            h = msvcrt.get_osfhandle(sys.stdin.fileno())
        except OSError:
            return False
        return bool(ctypes.windll.kernel32.GetConsoleMode(h, ctypes.byref(mode)))
    return True


def load_contract(p: Path) -> Contract:
    c = Contract.model_validate_json(p.read_text(encoding="utf-8"))
    if c.drafted_by == "unknown":
        c.drafted_by = f"file:{p.name}"
    return c.finalize()


def make_model(snapshot: Snapshot, contract: Contract, model_path: Optional[Path], translate: bool
               ) -> tuple[LeanModel | None, list[str]]:
    if model_path is not None:
        return LeanModel(function=contract.function, text=model_path.read_text(encoding="utf-8"),
                         provenance="hand-written", source_revision=snapshot.revision).finalize(), []
    if translate:
        from .translate import py2lean
        try:
            return py2lean.translate_snapshot(snapshot, contract.signature), []
        except py2lean.Unsupported as e:
            return None, [str(e)]
    return None, []


def repo_proofs(store: Store, function: str, prove: bool, explicit: ProofInputs | None) -> ProofInputs | None:
    if explicit is not None or not prove or not function.isidentifier():
        return explicit
    path = store.root / "proofs" / f"{function}.json"
    return ProofInputs.load(path) if path.is_file() else None


def finish(store: Store, run_id: str, snap_path: Path, snapshot: Snapshot, contract: Contract,
           model: LeanModel | None, approved: bool, cfg: EvidenceConfig, prove: bool, proof_agent,
           log: EventLog, unsupported: list[str] = (), mutation: bool = False, *,
           proof_inputs: ProofInputs | None = None, recheck_decisions: bool = False,
           approval_source: Path | None = None, review_cases: list[list[Any]] | None = None) -> pipeline.VerifyOutcome:
    helpers = {}
    if prove and model is not None and model.provenance == "py2lean" and "def fn_" in model.text:
        source = (approval_source or snap_path).resolve()
        root = source.parents[len(Path(snapshot.entry).parts) - 1] if snapshot.entry else source.parent
        sources = {source: snapshot.entry, **{root / name: name for name in snapshot.modules}}
        for function, location in store.approved_functions():
            if location is None:
                continue
            path = (store.repo / location).resolve()
            if path in sources and (path != source or function != snapshot.function):
                helper = store.approved_contract(function, source=path)
                if helper is not None and helper.function == function:
                    helpers[sources[path], function] = helper
    out = pipeline.verify(snap_path, snapshot, contract, model, approved=approved, build_root=store.build, cfg=cfg,
                          prove=prove, proof_agent=proof_agent, log=log, mutation=mutation, proof_inputs=proof_inputs,
                          approved_helpers=helpers, review_cases=review_cases)
    out.result.unsupported = list(unsupported)
    if unsupported and out.result.verdict in ("tested", "open"):
        out.result.summary += " (Lean model unavailable: unsupported Python)"
    if recheck_decisions:
        check_decisions(store, out, contract)
    if out.result.verdict != "violation" and any(p.status.startswith("proved") for p in out.result.proofs):
        cert = store.root / "certificates" / f"{contract.function}-{snapshot.revision[:8]}-{contract.revision[:8]}"
        write_certificate(cert, out.result, contract, model, snapshot, out.attempts, out.cases)
        out.result.certificate = str(cert.relative_to(store.repo) if cert.is_relative_to(store.repo) else cert)
    rd = store.run_dir(run_id)
    (rd / "result.json").write_text(out.result.model_dump_json(indent=2), encoding="utf-8")
    log("result", verdict=out.result.verdict, certificate=out.result.certificate)
    return out


def standalone_verify(store: Store, path: Path, function: str, *, contract_path: Optional[Path] = None,
                      model_path: Optional[Path] = None, translate: bool = True, prove: bool = True,
                      use_agent: bool = True, auto_approve: bool = False, answers: Optional[Path] = None,
                      replay: bool = False, cfg: EvidenceConfig | None = None, redraft: bool = False,
                      mutation: bool = False, ensemble: int = 1, cross_vendor: bool = False,
                      back_translate: bool = False, reuse_specs: bool = False,
                      proof_inputs: ProofInputs | None = None) -> pipeline.VerifyOutcome:
    cfg = cfg or EvidenceConfig()
    run_id = store.new_run_id()
    log = EventLog(store.run_dir(run_id) / "events.jsonl")
    snapshot = snapshot_of(path, function, boundary=store.repo)
    log("run_started", mode="verify", target=f"{path}::{function}", source=snapshot.revision)
    terminal.rule(f"{function}")

    approved = False
    if contract_path is not None:
        contract = load_contract(contract_path)
        approved = True  # a contract file supplied by the user counts as approved
        terminal.console.print(f"  [dim]contract from {contract_path} (treated as approved)[/dim]")
    else:
        saved = None if redraft else store.approved_contract(function)
        if saved is not None:
            contract, approved = saved, True
            terminal.console.print(f"  [dim]using the approved contract {saved.revision} from .attest/contracts[/dim]")
        else:
            from .agents.session import drafting_session
            contract, approved = drafting_session(store, run_id, path, function, snapshot, auto_approve=auto_approve,
                                                  answers=answers, replay=replay, log=log, cfg=cfg,
                                                  ensemble_n=ensemble, cross_vendor=cross_vendor, reuse_specs=reuse_specs)
    contract = pipeline.contract_with_decisions(contract, store.decisions(function))
    if approved:
        proof_inputs = repo_proofs(store, function, prove, proof_inputs)
    store.save_contract(contract, approved=approved, source=path)
    terminal.contract(contract, approved)

    bt_rows = None
    if back_translate:
        from .agents.session import bundle_for_existing
        from .evidence.backtranslate import back_translate as _bt
        bt_rows = _bt(contract, bundle_for_existing(store, path, function, snapshot)[0], store.root / "llm-cache",
                      replay=replay)
        for r in bt_rows:
            if not r["matches"]:
                terminal.console.print(f"  [yellow]back-translation: {r['id']} may not mean what it says[/yellow] "
                                       f"[dim]{r['explanation'][:200]}[/dim]")
        log("back_translation", flagged=sum(1 for r in bt_rows if not r["matches"]), clauses=len(bt_rows))
    model, unsupported = make_model(snapshot, contract, model_path, translate)
    if model is not None:
        terminal.console.print(f"  [dim]Lean model: {model.provenance} {model.translator_version} (revision {model.revision})[/dim]")
    for u in unsupported:
        terminal.console.print(f"  [magenta]unsupported:[/magenta] {u}")
    proof_agent = None
    if prove and use_agent and model is not None:
        from .agents.proof import make_proof_agent
        proof_agent = make_proof_agent(store, replay=replay, log=log, approver=default_approver())
    out = finish(store, run_id, path, snapshot, contract, model, approved, cfg, prove, proof_agent, log, unsupported,
                 mutation=mutation, proof_inputs=proof_inputs, recheck_decisions=True)
    if bt_rows is not None:
        out.result.signals["back_translation"] = bt_rows
    terminal.result(out.result, contract)
    save_report(store, run_id, contract, out)
    return out


def save_report(store: Store, run_id: str, contract: Contract, out: pipeline.VerifyOutcome) -> Path:
    """Write result.json, contract.json and report.html for the run."""
    from .report import html
    rd = store.run_dir(run_id)
    (rd / "result.json").write_text(out.result.model_dump_json(indent=2), encoding="utf-8")
    (rd / "contract.json").write_text(contract.model_dump_json(indent=2), encoding="utf-8")
    events = EventLog(rd / "events.jsonl").events()
    path = html.write(rd, contract, out.result, events, run_id)
    out.report_path = path
    terminal.console.print(f"  [dim]Report  {path}[/dim]")
    return path


def check_decisions(store: Store, out: pipeline.VerifyOutcome, contract: Contract) -> None:
    """Replay every saved decision for the function and cite it in the result."""
    from .pytypes import parse_type, show_args
    from .report.terminal import _show
    types = [parse_type(p.py_type) for p in contract.signature.params]
    decisions = store.decisions(contract.function)
    if not decisions or out.evidence is None:
        return
    res = out.evidence.evaluate([d.args for d in decisions])
    for d, cr in zip(decisions, res):
        ok = cr.verdict.in_domain and not cr.verdict.error and cr.py.ok and cr.py.out in d.accepted
        accepted = " or ".join(_show(a) for a in d.accepted)
        text = (f"{show_args(contract.function, d.args, types)} must return {accepted} "
                f"({d.rule_english + '; ' if d.rule_english else ''}{d.scope}, answered by {d.answered_by}, run {d.run_id})")
        if not ok:
            if cr.verdict.error:
                got = cr.verdict.error
            elif not cr.verdict.in_domain:
                got = "falls outside the current input domain"
            else:
                got = f"raises {cr.py.raised}" if cr.py.raised else f"returns {_show(cr.py.out)}"
            text += f" — now {got}"
        out.result.decisions_checked.append({"id": d.id, "ok": ok, "text": text})
    if any(not x["ok"] for x in out.result.decisions_checked) and out.result.verdict != "violation":
        out.result.verdict = "violation"
        out.result.summary = "A later revision contradicts a saved decision"


def check(store: Store, path: Path, function: str, *, cfg: EvidenceConfig | None = None, prove: bool = True,
          use_agent: bool = False, replay: bool = False, mutation: bool = False,
          proof_inputs: ProofInputs | None = None, review_cases: list[list[Any]] | None = None) -> pipeline.VerifyOutcome:
    """Re-check a (later) revision against the approved contract and every saved decision."""
    cfg = cfg or EvidenceConfig()
    saved = store.approved_contract(function)
    if saved is None:
        raise SystemExit(f"no approved contract for {function} in {store.root}; run `attest verify` or `attest build` first")
    run_id = store.new_run_id()
    log = EventLog(store.run_dir(run_id) / "events.jsonl")
    snapshot = snapshot_of(path, function, boundary=store.repo)
    log("run_started", mode="check", target=f"{path}::{function}", source=snapshot.revision)
    terminal.rule(f"check {function}")
    contract = pipeline.contract_with_decisions(saved, store.decisions(function))
    proof_inputs = repo_proofs(store, function, prove, proof_inputs)
    terminal.console.print(f"  [dim]approved contract {saved.revision} + {len(store.decisions(function))} saved "
                           f"decision(s) → checking source {snapshot.revision}[/dim]")
    terminal.contract(contract, True)
    model, unsupported = make_model(snapshot, contract, None, True)
    for u in unsupported:
        terminal.console.print(f"  [magenta]unsupported:[/magenta] {u} [dim](testing evidence only)[/dim]")
    proof_agent = None
    if prove and use_agent and model is not None:
        from .agents.proof import make_proof_agent
        proof_agent = make_proof_agent(store, replay=replay, log=log, approver=default_approver())
    out = finish(store, run_id, path, snapshot, contract, model, True, cfg, prove, proof_agent, log, unsupported,
                 mutation=mutation, proof_inputs=proof_inputs, recheck_decisions=True, review_cases=review_cases)
    terminal.result(out.result, contract)
    save_report(store, run_id, contract, out)
    return out


def reproduce(store: Store, path: Path, function: str, args: list[Any]) -> dict:
    """Recheck one call against the approved requirements without searching for proofs or cases."""
    from .evidence.engine import Evidence, _key
    from .pytypes import parse_type, show_args, to_python

    if not function.isidentifier():
        raise ValueError("expected a Python function name")
    saved = store.approved_contract(function)
    if saved is None:
        raise ValueError(f"no approved contract for {function} in {store.root}")
    contract = pipeline.contract_with_decisions(saved, store.decisions(function))
    types = [parse_type(p.py_type) for p in contract.signature.params]
    if len(args) != len(types):
        raise ValueError(f"expected {len(types)} positional arguments, got {len(args)}")
    for param, kind, value in zip(contract.signature.params, types, args):
        try:
            to_python(kind, value)
        except (TypeError, ValueError) as e:
            raise ValueError(f"invalid argument {param.name}: {e}") from e

    snapshot = snapshot_of(path, function, boundary=store.repo)
    evidence = Evidence(contract, path, None, store.build, snapshot=snapshot)
    case = evidence.evaluate([args])[0]

    checks = [
        {"id": clause.id, "requirement": clause.english, "kind": kind, "holds": verdicts[clause.id]}
        for kind, clauses, verdicts in [("precondition", contract.pre, case.verdict.pre_clauses),
                                       ("postcondition", contract.post, case.verdict.clauses)]
        for clause in clauses if clause.id in verdicts
    ]
    examples = [{"note": e.note, "accepted": e.accepted, "holds": case.py.ok and case.py.out in e.accepted}
                for e in contract.examples
                if case.verdict.in_domain and e.accepted and not e.out_of_domain and _key(e.args) == _key(args)]
    error = case.verdict.error
    if case.verdict.in_domain and case.py.ok and not contract.post and not examples:
        error = error or "No approved postcondition or example checks this result."
    if error or case.py.timeout:
        status = "inconclusive"
    elif not case.verdict.in_domain:
        status = "outside-domain"
    elif evidence.failure_of(case) or any(not e["holds"] for e in examples):
        status = "violation"
    else:
        status = "passed"
    return {"status": status, "call": show_args(function, args, types), "args": args,
            "source_revision": snapshot.revision, "approved_revision": saved.revision,
            "contract_revision": contract.revision, "output": case.py.out,
            "raised": case.py.raised, "timeout": case.py.timeout, "error": error,
            "checks": checks, "examples": examples}
