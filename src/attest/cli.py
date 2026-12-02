"""The `attest` command line."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Optional

import typer

from .evidence.engine import EvidenceConfig
from .pytypes import Domain
from .report import terminal
from .report.certificate import replay as replay_cert
from .store import Store

app = typer.Typer(add_completion=False, no_args_is_help=True,
                  help="Attest: checks that Python code does what you meant, with Lean proofs where it can.")


def _console_to_stderr(ctx: typer.Context) -> None:
    from rich.console import Console

    previous = terminal.console
    terminal.console = Console(stderr=True, highlight=False, soft_wrap=True)
    ctx.call_on_close(lambda: setattr(terminal, "console", previous))


def _write_verification_json(out) -> None:
    data = out.result.model_dump(mode="json")
    for test in data["tests"]:
        for witness in test["witnesses"]:
            witness["args_json"] = json.dumps(witness["args"])
            witness["output_json"] = json.dumps(witness["python_output"])
    if out.report_path:
        data["report_path"] = str(out.report_path)
    print(json.dumps(data, indent=2))


def _split_target(target: str) -> tuple[Path, str]:
    if "::" not in target:
        raise typer.BadParameter("target must look like path/to/file.py::function")
    f, fn = target.rsplit("::", 1)
    return Path(f), fn


def _repo_for(path: Path, repo: Optional[Path]) -> Path:
    if repo:
        return repo
    p = path.resolve().parent
    for q in [p, *p.parents]:
        if (q / "attest.toml").exists() or (q / ".attest").exists() or (q / ".git").exists():
            return q
    return p


@app.command()
def setup():
    """Install the pinned Lean toolchain using elan and build the Attest library."""
    import shutil
    import subprocess

    from .lean import toolchain

    pinned = toolchain.toolchain_name()
    try:
        toolchain.toolchain_dir()
    except RuntimeError:
        elan = shutil.which("elan")
        if not elan:
            terminal.console.print("Install elan and put it on PATH, then rerun attest setup.")
            raise typer.Exit(1)
        process = subprocess.run([elan, "toolchain", "install", pinned])
        if process.returncode:
            raise typer.Exit(process.returncode)
    toolchain.ensure_library()
    terminal.console.print(f"Ready · {pinned} · library {toolchain.library_hash()}")


@app.command()
def verify(
    ctx: typer.Context,
    target: str = typer.Argument(..., help="file.py::function"),
    contract: Optional[Path] = typer.Option(None, help="Contract JSON. Without it, the spec agent drafts one."),
    model: Optional[Path] = typer.Option(None, help="A hand-written Lean model (labelled as such)."),
    proofs: Optional[Path] = typer.Option(None, help="JSON with Lean tactics keyed by postcondition ID and optional shared lemmas."),
    translate: bool = typer.Option(True, help="Translate the Python to a Lean model with py2lean."),
    prove: bool = typer.Option(True, help="Attempt Lean proofs."),
    agent: bool = typer.Option(True, help="Use the proof agent when the tactic ladder fails."),
    approve: bool = typer.Option(False, "--approve", help="Approve the drafted contract without asking."),
    redraft: bool = typer.Option(False, "--redraft", help="Draft a new contract even if one is approved."),
    ensemble: int = typer.Option(1, help="Independent spec drafts; disagreements become questions."),
    reuse_specs: bool = typer.Option(False, "--reuse-specs", help="Include examples from similarly typed, approved contracts."),
    cross_vendor: bool = typer.Option(False, "--cross-vendor", help="Add an independent draft from OpenAI Codex."),
    back_translate: bool = typer.Option(False, "--back-translate",
                                        help="Codex restates each Lean clause; Claude flags clauses that mean something else."),
    mutation: bool = typer.Option(False, "--mutation", help="Run mutation testing to look for missing requirements."),
    determinacy: bool = typer.Option(False, "--determinacy", help="Look for alternative accepted outputs when a unique result is intended."),
    answers: Optional[Path] = typer.Option(None, help="Scripted answers (simulated user) as JSON."),
    repo: Optional[Path] = typer.Option(None, help="Repository root holding .attest/ (default: auto)."),
    replay: bool = typer.Option(False, "--replay", help="Use recorded model responses only (no live calls)."),
    int_range: int = typer.Option(6, help="Exhaustive tests use ints in [-N, N]."),
    max_len: int = typer.Option(4, help="Exhaustive tests use lists up to this length."),
    random_n: int = typer.Option(2000, help="Number of random test cases."),
    json_out: bool = typer.Option(False, "--json", help="Print the result as JSON."),
):
    """Verify an existing function: draft (or load) a contract, test, translate, and prove."""
    from .lean.proof_inputs import ProofInputs
    from .workflow import standalone_verify
    if proofs and not prove:
        raise typer.BadParameter("--proofs requires proof checking")
    if json_out:
        _console_to_stderr(ctx)
    path, fn = _split_target(target)
    store = Store(_repo_for(path, repo))
    cfg = EvidenceConfig(domain=Domain(-int_range, int_range, max_len), random_cases=random_n,
                         check_determinacy=determinacy)
    try:
        out = standalone_verify(store, path, fn, contract_path=contract, model_path=model, translate=translate,
                                prove=prove, use_agent=agent, auto_approve=approve, answers=answers, replay=replay,
                                redraft=redraft, mutation=mutation, ensemble=ensemble, cross_vendor=cross_vendor,
                                back_translate=back_translate, cfg=cfg, reuse_specs=reuse_specs,
                                proof_inputs=ProofInputs.load(proofs))
    except (OSError, ValueError) as error:
        raise typer.BadParameter(str(error)) from error
    if json_out:
        _write_verification_json(out)
    raise typer.Exit(0 if out.result.verdict in ("verified", "tested", "open") else 1)


@app.command()
def build(
    ctx: typer.Context,
    task: Optional[Path] = typer.Option(None, help="Task JSON (brief, target file, signature, starting project)."),
    target: Optional[str] = typer.Option(None, help="Existing annotated function or stub as file.py::function."),
    brief: Optional[Path] = typer.Option(None, help="Requirements Markdown or text file when using --target."),
    agent: Optional[str] = typer.Option(None, help="Coding agent: scripted | sdk (Claude) | codex (OpenAI Codex)."),
    simulated_user: bool = typer.Option(False, "--simulated-user", help="Answer questions from the task's intent file."),
    ensemble: int = typer.Option(1, help="Independent spec drafts; disagreements become questions."),
    reuse_specs: bool = typer.Option(False, "--reuse-specs", help="Include examples from similarly typed, approved contracts."),
    cross_vendor: bool = typer.Option(False, "--cross-vendor", help="Add an independent draft from OpenAI Codex."),
    answers: Optional[Path] = typer.Option(None, help="Intent file for a simulated user."),
    approve: bool = typer.Option(False, "--approve", help="Approve the drafted contract without asking."),
    reference_model: bool = typer.Option(False, "--reference-model", help="Use the task's hand-written Lean model."),
    translate: bool = typer.Option(True, help="Translate snapshots to Lean with py2lean."),
    prove: bool = typer.Option(True),
    agent_proofs: bool = typer.Option(True, "--agent-proofs/--no-agent-proofs", help="Use the proof agent."),
    replay: bool = typer.Option(False, "--replay", help="Use recorded model responses only."),
    fresh_replay: bool = typer.Option(False, "--fresh-replay", help="Copy the task's recordings into a fresh isolated store."),
    json_dialogue: bool = typer.Option(False, "--json-dialogue", help="Exchange questions and answers over JSON lines."),
    repo: Optional[Path] = typer.Option(None, help="Repository root (default: task directory or auto from target)."),
    int_range: int = typer.Option(6), max_len: int = typer.Option(4), random_n: int = typer.Option(2000),
):
    """Build and verify: a coding agent and the spec agent work in parallel from one brief."""
    from .coordinator import Task, build as run_build
    from .pysource import SourceError
    from .pytypes import UnsupportedType
    from .questions import DialogueAsker

    if task is not None and (target is not None or brief is not None):
        raise typer.BadParameter("use --task or --target with --brief")
    if task is None and (target is None or brief is None):
        raise typer.BadParameter("provide --task or both --target and --brief")
    agent = agent or ("scripted" if task is not None else "sdk")
    if agent not in ("scripted", "sdk", "codex") or (agent == "scripted" and task is None):
        raise typer.BadParameter("choose sdk or codex, or use scripted with a recorded task JSON")

    if task is not None:
        t = Task.load(task)
    else:
        path, function = _split_target(target)
        try:
            t = Task.from_target(_repo_for(path, repo), path, function, brief)
        except (OSError, SourceError, SyntaxError, UnsupportedType, ValueError) as e:
            raise typer.BadParameter(str(e)) from e
    asker = None
    if json_dialogue:
        if approve or simulated_user or answers:
            raise typer.BadParameter("JSON dialogue handles the answers and approval directly")
        _console_to_stderr(ctx)
        if hasattr(sys.stdin, "reconfigure"):
            sys.stdin.reconfigure(encoding="utf-8")
        asker = DialogueAsker()
    store = Store(repo or t.root)
    if fresh_replay:
        if not replay:
            raise typer.BadParameter("--fresh-replay requires --replay")
        import shutil
        import tempfile
        cache = t.root / ".attest" / "llm-cache"
        if not cache.is_dir():
            raise typer.BadParameter(f"No task recordings at {cache}")
        root = store.root / "replays"
        root.mkdir(parents=True, exist_ok=True)
        store = Store(Path(tempfile.mkdtemp(prefix="build-", dir=root)))
        shutil.copytree(cache, store.root / "llm-cache")
    cfg = EvidenceConfig(domain=Domain(-int_range, int_range, max_len), random_cases=random_n)
    out, contract, run_id = run_build(store, t, agent=agent, answers=answers, auto_approve=approve, replay=replay,
                                      use_reference_model=reference_model, translate=translate, prove=prove,
                                      use_proof_agent=agent_proofs, cfg=cfg, simulated_user=simulated_user,
                                      ensemble=ensemble, cross_vendor=cross_vendor, reuse_specs=reuse_specs, asker=asker)
    terminal.console.print(f"  [dim]run {run_id}: {store.run_dir(run_id)}[/dim]")
    if json_dialogue:
        print(json.dumps({"kind": "result", "run": run_id, "verdict": out.result.verdict if out else "error",
                          "contract_approved": out.result.contract_approved if out else False,
                          "report_path": str(out.report_path) if out and out.report_path else None,
                          "candidate_path": str(out.candidate_path) if out and out.candidate_path else None,
                          "patch_path": str(out.patch_path) if out and out.patch_path else None}), flush=True)
    raise typer.Exit(0 if out and out.result.verdict in ("verified", "tested", "open") else 1)


@app.command(name="check")
def check_cmd(
    ctx: typer.Context,
    target: str = typer.Argument(..., help="file.py::function"),
    repo: Optional[Path] = typer.Option(None, help="Repository root holding .attest/ (default: auto)."),
    prove: bool = typer.Option(True),
    proofs: Optional[Path] = typer.Option(None, help="JSON with Lean tactics keyed by postcondition ID and optional shared lemmas."),
    agent: bool = typer.Option(False, help="Use the proof agent if the tactic ladder fails."),
    replay: bool = typer.Option(False, "--replay"),
    mutation: bool = typer.Option(False, "--mutation", help="Run mutation testing to look for missing requirements."),
    determinacy: bool = typer.Option(False, "--determinacy", help="Look for alternative accepted outputs when a unique result is intended."),
    cases: Optional[Path] = typer.Option(None, help="JSON array of review inputs to check before generated cases."),
    int_range: int = typer.Option(6), max_len: int = typer.Option(4), random_n: int = typer.Option(2000),
    json_out: bool = typer.Option(False, "--json", help="Print the result as JSON on stdout (logs go to stderr)."),
):
    """Re-check a later revision against the saved contract and decisions (no new drafting)."""
    from .lean.proof_inputs import ProofInputs
    from .workflow import check
    if proofs and not prove:
        raise typer.BadParameter("--proofs requires proof checking")
    if json_out:
        _console_to_stderr(ctx)
    path, fn = _split_target(target)
    store = Store(_repo_for(path, repo))
    cfg = EvidenceConfig(domain=Domain(-int_range, int_range, max_len), random_cases=random_n,
                         check_determinacy=determinacy)
    try:
        if cases is not None:
            inputs = json.loads(cases.read_text(encoding="utf-8"))
            if not isinstance(inputs, list):
                raise ValueError("--cases must contain a JSON array of inputs")
        else:
            inputs = None
        out = check(store, path, fn, cfg=cfg, prove=prove, use_agent=agent, replay=replay, mutation=mutation,
                    proof_inputs=ProofInputs.load(proofs), review_cases=inputs)
    except (OSError, ValueError) as error:
        raise typer.BadParameter(str(error)) from error
    if json_out:
        _write_verification_json(out)
    raise typer.Exit(0 if out.result.verdict in ("verified", "tested", "open") else 1)


@app.command(name="reproduce")
def reproduce_cmd(
    target: str = typer.Argument(..., help="file.py::function"),
    args: str = typer.Option(..., help="Positional arguments as a JSON array, copied from a counterexample."),
    repo: Optional[Path] = typer.Option(None, help="Repository root holding .attest/ (default: auto)."),
    pytest_path: Optional[Path] = typer.Option(None, "--pytest", help="Write a standalone regression test to this new file."),
    module: Optional[str] = typer.Option(None, help="Python import path for the generated test."),
    expect: Optional[str] = typer.Option(None, help="Maintainer-confirmed return value as JSON for test export."),
    json_out: bool = typer.Option(False, "--json", help="Print a structured result."),
):
    """Try one input against the approved contract while iterating on a fix."""
    from .workflow import reproduce

    path, function = _split_target(target)
    try:
        values = json.loads(args)
        if not isinstance(values, list):
            raise ValueError("expected a JSON array of positional arguments")
        store = Store(_repo_for(path, repo))
        if pytest_path is not None:
            from .regression import export_test
            if module is None:
                raise ValueError("--pytest requires the import path in --module")
            result = export_test(store, path, function, values, module=module, destination=pytest_path,
                                 expected_json=expect)
        else:
            if module is not None or expect is not None:
                raise ValueError("--module and --expect apply only to --pytest exports")
            result = reproduce(store, path, function, values)
    except (OSError, RuntimeError, ValueError) as e:
        raise typer.BadParameter(str(e)) from e
    if json_out:
        print(json.dumps({**result, "output_json": json.dumps(result["output"])}, indent=2))
    else:
        terminal.rule("Reproduce one case")
        terminal.console.print(f"  {result['status'].upper()}  {result['call']}", markup=False)
        terminal.console.print(f"  Contract {result['contract_revision']} · source {result['source_revision']}")
        if result["error"]:
            terminal.console.print(f"  {result['error']}", markup=False)
        elif result["status"] != "outside-domain":
            actual = ("timed out" if result["timeout"] else f"raised {result['raised']}" if result["raised"]
                      else f"returned {result['output']!r}")
            terminal.console.print(f"  Python {actual}", markup=False)
        for check in result["checks"]:
            status = "holds" if check["holds"] else "fails"
            terminal.console.print(f"  {check['id']} {check['kind']} {status} · {check['requirement']}", markup=False)
        for example in result["examples"]:
            status = "holds" if example["holds"] else "fails"
            terminal.console.print(f"  Example {status} · accepted outputs {example['accepted']!r} {example['note']}",
                                   markup=False)
        if pytest_path is not None:
            terminal.console.print(f"  Saved regression test to {result['pytest']}", markup=False)
    raise typer.Exit({"passed": 0, "violation": 1}.get(result["status"], 2))


@app.command(name="refactor")
def refactor_cmd(
    before: str = typer.Argument(..., help="Old file.py::function"),
    after: str = typer.Argument(..., help="New file.py::function"),
    contract: Optional[Path] = typer.Option(None, help="Use these preconditions as the comparison domain."),
    repo: Optional[Path] = typer.Option(None, help="Repository with saved contracts (default: auto from the old file)."),
    prove: bool = typer.Option(True, help="Attempt Lean equivalence after comparing CPython outcomes."),
    int_range: int = typer.Option(6), max_len: int = typer.Option(4), random_n: int = typer.Option(2000),
    json_out: bool = typer.Option(False, "--json", help="Print a structured result."),
):
    """Compare two revisions, then prove equal modeled outcomes when possible."""
    from .pysource import SourceError
    from .pytypes import UnsupportedType, show_args
    from .refactor import compare
    from .workflow import load_contract

    old, function = _split_target(before)
    new, new_function = _split_target(after)
    if function != new_function:
        raise typer.BadParameter("both targets must name the same function")
    cfg = EvidenceConfig(domain=Domain(-int_range, int_range, max_len), random_cases=random_n)
    try:
        result = compare(Store(_repo_for(old, repo)), old, new, function,
                         contract=load_contract(contract) if contract else None, cfg=cfg, prove=prove)
    except (OSError, SourceError, UnsupportedType, SyntaxError, ValueError) as e:
        raise typer.BadParameter(str(e)) from e
    if json_out:
        print(result.model_dump_json(indent=2))
    else:
        terminal.console.print(f"{result.verdict.upper()}  {function} · {result.domain}", markup=False)
        terminal.console.print(f"CPython checked {result.checked} distinct inputs, {result.excluded} outside the domain, "
                               f"{result.inconclusive} inconclusive · {result.tested_domain}", markup=False)
        if result.witness:
            w = result.witness
            got = f"raises {w.before_error}" if w.before_error else f"returns {terminal._show(w.before)}"
            now = f"raises {w.after_error}" if w.after_error else f"returns {terminal._show(w.after)}"
            terminal.console.print(f"{show_args(function, w.args)} {got} before and {now} after.", markup=False)
        for label, t in (("Before", result.old_translation), ("After", result.new_translation)):
            if t:
                terminal.console.print(f"{label} translation matched CPython on {t.agreed}/{t.cases} inputs.")
        if result.proof:
            terminal.console.print(f"Lean equivalence proof {result.proof.status}.")
        if result.proof_file:
            terminal.console.print(f"Proof file {result.proof_file}", markup=False)
        for detail in result.details:
            terminal.console.print(detail, markup=False)
    raise typer.Exit({"equivalent": 0, "changed": 1, "inconclusive": 2}[result.verdict])


@app.command()
def report(run: Optional[Path] = typer.Argument(None, help="Run directory (default: the latest run)"),
           repo: Optional[Path] = typer.Option(None), open_: bool = typer.Option(True, "--open/--no-open")):
    """Regenerate and open the HTML report of a run."""
    import os
    from .records import Contract, Result
    from .report import html
    from .store import EventLog
    store = Store(repo or Path.cwd())
    if run is None:
        runs = sorted((store.root / "runs").glob("*/result.json"))
        if not runs:
            raise typer.BadParameter(f"no runs with results under {store.root / 'runs'}")
        run = runs[-1].parent
    result = Result.model_validate_json((run / "result.json").read_text(encoding="utf-8"))
    contract = Contract.model_validate_json((run / "contract.json").read_text(encoding="utf-8"))
    path = html.write(run, contract, result, EventLog(run / "events.jsonl").events(), run.name)
    terminal.console.print(f"  report: {path}")
    if open_ and hasattr(os, "startfile"):
        os.startfile(path)  # type: ignore[attr-defined]


@app.command()
def mcp():
    """Run Attest as an MCP server over stdio (for Claude Code and other agents)."""
    from .mcp_server import main as mcp_main
    mcp_main()


@app.command()
def ci(repo: Path = typer.Option(Path("."), help="Repository root"),
       summary: Optional[Path] = typer.Option(None, help="Write a Markdown summary here (default: .attest/ci-summary.md)"),
       policy_repo: Optional[Path] = typer.Option(None, help="Trusted checkout containing approved contracts and decisions."),
       refactor_base: Optional[str] = typer.Option(None, help="Require proven equivalence to this Git revision for changed approved functions."),
       require_proofs: bool = typer.Option(False, "--require-proofs", help="Require unconditional Lean proofs for every approved postcondition."),
       prove: bool = typer.Option(True), random_n: int = typer.Option(1000)):
    """Pull-request mode: re-check every function with an approved contract; fail on any violation."""
    import os
    from .ci import evidence_summary, markdown_cell
    from .pytypes import parse_type, show_args
    from .workflow import check
    if require_proofs and not prove:
        raise typer.BadParameter("--require-proofs requires proof checking")
    if policy_repo is not None and not policy_repo.is_dir():
        raise typer.BadParameter("expected an existing trusted policy checkout", param_hint="--policy-repo")
    store = Store(repo, policy_repo=policy_repo)
    rows, failed = [], 0
    cfg = EvidenceConfig(random_cases=random_n)
    targets = store.approved_functions()
    if not targets and not require_proofs:
        rows.append("| — | ⚠️ no approved contracts | No functions were checked. |")
    if require_proofs and not targets:
        rows.append("| — | ❌ no approved contracts | Proof requirements need at least one approved target. |")
        failed += 1
    for fn, src in targets:
        target = (store.repo / src).resolve() if src else None
        if target is None or not target.is_relative_to(store.repo) or not target.is_file():
            blocking = require_proofs or policy_repo is not None
            rows.append(f"| `{markdown_cell(fn)}` | {'❌' if blocking else '⚠️'} source not found | — |")
            failed += blocking
            continue
        try:
            out = check(store, target, fn, cfg=cfg, prove=prove)
        except (OSError, RuntimeError, SyntaxError, ValueError) as error:
            rows.append(f"| `{markdown_cell(fn)}` (`{markdown_cell(src)}`) | ❌ check error | {markdown_cell(error)} |")
            failed += 1
            continue
        r = out.result
        icon = {"verified": "✅", "violation": "❌", "tested": "🧪", "open": "🧪"}.get(r.verdict, "⚠️")
        detail = markdown_cell(r.summary)
        if r.verdict == "violation":
            failed += 1
            w = next((w for t in r.tests for w in t.witnesses), None)
            c = store.approved_contract(fn)
            if w and c:
                types = [parse_type(p.py_type) for p in c.signature.params]
                got = f"raised {w.python_raised}" if w.python_raised else f"returned `{w.python_output}`"
                detail = markdown_cell(f"`{show_args(fn, w.args, types)}` {got}. Required: {w.expected}")
            for d in r.decisions_checked:
                if not d["ok"]:
                    detail += f"<br>contradicts saved decision {d['id']}"
        elif require_proofs and (r.verdict != "verified" or any(p.status != "proved" for p in r.proofs)):
            failed += 1
            icon = "❌"
            detail += "<br>Unconditional proofs and translation evidence are required."
        rows.append(f"| `{markdown_cell(fn)}` (`{markdown_cell(src)}`) | {icon} {r.verdict} | "
                    f"{detail}<br>{evidence_summary(r)} |")
    md = "## Attest\n\n| Function | Result | Details |\n|---|---|---|\n" + "\n".join(rows) + "\n"
    if refactor_base:
        from .ci import check_refactors
        try:
            comparisons = check_refactors(store, refactor_base, cfg, prove=prove)
        except (OSError, ValueError) as e:
            raise typer.BadParameter(str(e), param_hint="--refactor-base") from e
        md += "\n### Refactor equivalence\n\n"
        if not comparisons:
            md += "No base-approved source changed.\n"
        for row in comparisons:
            r = row.result
            status = r.verdict if r else "inconclusive"
            failed += status != "equivalent"
            detail = row.problem
            if r and r.witness:
                w = r.witness
                got = w.before_error or repr(w.before)
                now = w.after_error or repr(w.after)
                detail = f"`{show_args(row.function, w.args)}` produced `{got}` before and `{now}` after."
            elif r:
                detail = f"{r.checked} CPython inputs checked on {r.domain}."
                if r.proof:
                    detail += f" Lean proof {r.proof.status}."
            md += f"- `{row.function}` · {status} · {detail.rstrip()}\n"
    path = summary or (store.root / "ci-summary.md")
    path.write_text(md, encoding="utf-8")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(md)
    terminal.console.print(md)
    raise typer.Exit(1 if failed else 0)


@app.command()
def assumptions(repo: Path = typer.Option(Path("."), help="Repository root"),
                approve: Optional[str] = typer.Option(None, help="Approve a pending assumption by id."),
                reject: Optional[str] = typer.Option(None, help="Reject an assumption by id."),
                discharge: bool = typer.Option(False, "--discharge", help="Try to prove approved assumptions offline."),
                assumption_id: Optional[str] = typer.Option(None, "--id", help="Run discharge on this assumption only."),
                tactics: Optional[Path] = typer.Option(None, "--tactics", help="Lean tactic body for one assumption")):
    """List, approve, reject or prove entries in the assumption registry."""
    from . import assumptions as asm
    store = Store(repo)
    reg = asm.Registry(store.root)
    if (assumption_id or tactics) and not discharge:
        raise typer.BadParameter("--id and --tactics require --discharge")
    if tactics and not assumption_id:
        raise typer.BadParameter("--tactics requires one assumption selected by --id")
    for aid, status in ((approve, "approved"), (reject, "rejected")):
        if aid:
            rec = reg.get(aid)
            if rec is None:
                raise typer.BadParameter(f"no assumption {aid}")
            if status == "approved" and any(str(v).startswith("FAILED") for v in rec.gates.values()):
                raise typer.BadParameter(f"{aid} failed an automatic gate and cannot be approved")
            rec.status = status
            rec.approved_by = "developer (attest assumptions)" if status == "approved" else ""
            reg.save(rec)
    if discharge:
        selected = reg.approved()
        if assumption_id:
            selected = [a for a in selected if a.id == assumption_id]
            if not selected:
                raise typer.BadParameter(f"no approved assumption {assumption_id}")
        proof = tactics.read_text(encoding="utf-8") if tactics else asm.DISCHARGE_TACTICS
        for entry in selected:
            outcome = asm.discharge(reg, entry, store.build / "assumption-discharge", proof)
            terminal.console.print(f"  {entry.id} · {outcome.detail}", markup=False)
        if not selected:
            terminal.console.print("  No approved assumptions to discharge.")
    for a in reg.all():
        terminal.console.print(f"  [bold]{a.id}[/bold] [{ {'approved': 'green', 'pending': 'yellow'}.get(a.status, 'red') }]"
                               f"{a.status}[/] {a.statement}")
        terminal.console.print(f"    [dim]{a.justification} · gates: {', '.join(a.gates)}[/dim]")


@app.command(name="eval")
def eval_cmd(suite: Path = typer.Option(Path("evals/core"), help="Directory of evaluation tasks"),
             variants: str = typer.Option("a,b,c", help="a=fresh code-visible draft, b=sequential blind, c=parallel blind, "
                                          "d=cross-vendor, e=Codex draft, f=one Claude conversation"),
             out: Optional[Path] = typer.Option(None, help="Results directory (default evals/results/<time>)"),
             replay: bool = typer.Option(False, "--replay", help="Use the recordings stored with each task"),
             coder: str = typer.Option("scripted", help="Use scripted revisions, sdk (Claude), or codex for coding."),
             trials: int = typer.Option(1, min=1, help="Trials per task and variant, alternating variant order."),
             prove: bool = typer.Option(False, "--prove", help="Run the built-in Lean tactic ladder on each checked revision.")):
    """Run the evaluation suite and write results.csv and results.md."""
    import time as _t
    from .evaluate import run_suite
    out = out or Path("evals/results") / _t.strftime("%Y%m%d-%H%M%S")
    try:
        rows = run_suite(suite, [v.strip() for v in variants.split(",")], out, replay,
                         coder=coder, trials=trials, prove=prove)
    except (OSError, ValueError) as error:
        raise typer.BadParameter(str(error)) from error
    terminal.console.print((out / "results.md").read_text(encoding="utf-8"), markup=False)
    terminal.console.print(f"  results: {out}")
    if any(row.material_total < 0 for row in rows):
        raise typer.Exit(1)


@app.command(name="eval-history")
def eval_history_cmd(suite: Path = typer.Option(Path("evals/historical"), help="Directory of historical tasks."),
                     out: Optional[Path] = typer.Option(None, help="Results directory (default evals/results/<time>-history)."),
                     prove: bool = typer.Option(True, help="Check Lean proofs on repaired revisions."),
                     automatic: bool = typer.Option(False, "--automatic", help="Use automatic proof search without held-out tactics.")):
    """Recheck historical before and after revisions with retrospective contracts, offline."""
    import time

    from .history import run_suite

    out = out or Path("evals/results") / time.strftime("%Y%m%d-%H%M%S-history")
    try:
        rows = run_suite(suite, out, prove=prove, automatic=automatic)
    except (OSError, ValueError) as error:
        raise typer.BadParameter(str(error)) from error
    terminal.console.print((out / "results.md").read_text(encoding="utf-8"), markup=False)
    terminal.console.print(f"  results · {out}", markup=False)
    if any(not row["passed"] for row in rows):
        raise typer.Exit(1)


@app.command(name="diff")
def diff_cmd(old: Path = typer.Argument(..., help="Old contract JSON"), new: Path = typer.Argument(..., help="New contract JSON"),
             source: Optional[Path] = typer.Option(None, help="Implementation whose outputs to compare under both contracts"),
             repo: Path = typer.Option(Path("."))):
    """Show what changed between two contract revisions, with concrete inputs whose verdict changed."""
    import json as _json
    from .pytypes import parse_type
    from .records import Contract
    from .report.diff import diff
    a = Contract.model_validate_json(old.read_text(encoding="utf-8")).finalize()
    b = Contract.model_validate_json(new.read_text(encoding="utf-8")).finalize()
    outputs = None
    types = [parse_type(p.py_type) for p in b.signature.params]
    if source is not None:
        from .evidence.pyrunner import PyRunner
        from .pytypes import Domain, exhaustive, fit_domain
        inputs, _ = exhaustive(types, fit_domain(types, Domain(-3, 3, 3), 4000), cap=4000)
        with PyRunner(source, b.function, types, return_type=parse_type(b.signature.returns)) as r:
            outputs = {_json.dumps(o.args): o.out for o in r.run(inputs) if o.ok}
    d = diff(a, b, Store(repo).build, outputs)
    terminal.rule(f"contract diff {a.revision} → {b.revision}")
    _show_contract_diff(b, d)


def _show_contract_diff(contract, d) -> None:
    from .pytypes import parse_type, show_args

    types = [parse_type(p.py_type) for p in contract.signature.params]
    for x in d.added:
        terminal.console.print(f"  + {x}", style="green", markup=False)
    for x in d.removed:
        terminal.console.print(f"  - {x}", style="red", markup=False)
    for x in d.changed:
        terminal.console.print(f"  ~ {x}", style="yellow", markup=False)
    for formula in d.formulas:
        if formula["before"]:
            terminal.console.print(f"      {formula['id']} before  {formula['before']}", markup=False)
        if formula["after"]:
            terminal.console.print(f"      {formula['id']} after   {formula['after']}", markup=False)
    if d.domain_lost:
        terminal.console.print(f"  {len(d.domain_lost)} probed inputs leave the domain, including "
                               f"{show_args(contract.function, d.domain_lost[0], types)}", style="red", markup=False)
    if d.domain_gained:
        terminal.console.print(f"  {len(d.domain_gained)} probed inputs enter the domain, including "
                               f"{show_args(contract.function, d.domain_gained[0], types)}", style="green", markup=False)
    for v in d.verdict_changes[:3]:
        call = show_args(contract.function, v['args'], types)
        terminal.console.print(f"  {call} returning {terminal._show(v['output'])} · before {v['old']} · after {v['new']}", markup=False)


@app.command()
def drift(
    ctx: typer.Context,
    target: str = typer.Argument(..., help="file.py::function with an approved contract"),
    candidate: Optional[Path] = typer.Option(None, help="A proposed contract JSON. Otherwise drafts from intent evidence."),
    accept: Optional[str] = typer.Option(None, help="Approve a staged review by its complete review ID."),
    replay: bool = typer.Option(False, "--replay", help="Use recorded model sessions only."),
    repo: Optional[Path] = typer.Option(None, help="Repository root holding the approved contract."),
    json_out: bool = typer.Option(False, "--json", help="Print the staged review or approval as JSON."),
):
    """Review a new contract against the saved intent, then explicitly accept it by ID."""
    from . import drift as review
    from .pysource import SourceError
    from .pytypes import UnsupportedType
    from .workflow import load_contract

    if candidate and accept:
        raise typer.BadParameter("Stage the candidate before accepting its review ID")
    if json_out:
        _console_to_stderr(ctx)
    path, fn = _split_target(target)
    store = Store(_repo_for(path, repo))
    try:
        if accept:
            approved = review.approve(store, path, fn, accept)
            if json_out:
                print(json.dumps({"approval": approved.revision}))
            else:
                terminal.console.print(f"Approved contract {approved.revision}.")
            return
        staged = review.stage(store, path, fn, candidate=load_contract(candidate) if candidate else None, replay=replay)
    except (OSError, RuntimeError, SourceError, UnsupportedType, SyntaxError, ValueError) as error:
        raise typer.BadParameter(str(error)) from error
    if json_out:
        print(staged.model_dump_json(indent=2))
    else:
        terminal.rule(f"contract review {staged.id}")
        _show_contract_diff(staged.candidate, staged.delta)
        for problem in staged.problems:
            terminal.console.print(f"  {problem}", style="yellow", markup=False)
        if not staged.problems:
            terminal.console.print(f"Rerun this command with `--accept {staged.id}` in place of `--candidate` to approve it.",
                                   markup=False)
    raise typer.Exit(2 if staged.problems else 0)


@app.command(name="replay")
def replay_cmd(cert: Path = typer.Argument(..., help="Certificate directory or ZIP archive"),
               repo: Optional[Path] = typer.Option(None),
               strict_translation: bool = typer.Option(False, help="Require the current py2lean translator to regenerate the frozen model.")):
    """Re-check a certificate from scratch: hashes, Lean proofs in a fresh process, and Python replay."""
    store = Store(repo or Path.cwd())
    terminal.rule(f"replay {cert.name}")
    rep = replay_cert(cert, store.build, registry_root=store.root if repo else None, strict_translation=strict_translation)
    for line in rep.lines:
        terminal.console.print("  " + line)
    terminal.console.print("  [bold green]CERTIFICATE OK[/bold green]" if rep.ok else "  [bold red]CERTIFICATE FAILED[/bold red]")
    raise typer.Exit(0 if rep.ok else 1)


@app.command(name="patch")
def patch_cmd(run: Path = typer.Argument(..., help="Workspace build run ID or directory containing the report."),
              repo: Optional[Path] = typer.Option(None, help="Workspace root containing the original target file."),
              json_out: bool = typer.Option(False, "--json", help="Print a structured result.")):
    """Review a checked patch and compare the working file with its starting revision."""
    import re
    import subprocess
    from .handoff import inspect

    root = _repo_for(Path.cwd() / "build.py", repo)
    if re.fullmatch(r"\d{8}-\d{6}-[0-9a-f]{4}", str(run)):
        run = root / ".attest" / "runs" / run
    try:
        review = inspect(run.resolve(), root)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        raise typer.BadParameter(str(e)) from e
    if json_out:
        print(json.dumps(review, indent=2))
    else:
        terminal.rule("Candidate patch")
        terminal.console.print(f"  {review['status']} · {review['target']}", markup=False)
        if review["problem"]:
            terminal.console.print(f"  {review['problem']}", markup=False)
        approval = "approved" if review["contract_approved"] else "draft"
        terminal.console.print(f"  Build verdict {review['verdict']} · {approval} contract {review['contract_revision']}",
                               markup=False)
        for label in ("patch", "contract", "decisions"):
            if review[f"{label}_path"]:
                terminal.console.print(f"  {label.capitalize()}  {review[f'{label}_path']}", markup=False)
    if review["status"] in ("stale", "blocked"):
        raise typer.Exit(1)


@app.command(name="pack")
def pack_cmd(cert: Path = typer.Argument(..., help="Certificate directory"),
             output: Optional[Path] = typer.Option(None, "--output", "-o", help="ZIP output path")):
    """Pack the artifacts of a certificate for replay elsewhere."""
    from .report.certificate import pack
    destination = output or cert.with_name(cert.name + ".zip")
    if destination.exists():
        raise typer.BadParameter(f"output already exists: {destination}")
    try:
        pack(cert, destination)
    except (OSError, ValueError) as e:
        raise typer.BadParameter(str(e)) from e
    terminal.console.print(f"  certificate archive: {destination}", markup=False)


def main() -> None:  # pragma: no cover
    app()


if __name__ == "__main__":  # pragma: no cover
    main()
