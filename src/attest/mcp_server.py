"""Attest as an MCP server: coding agents (Claude Code, editors) can verify their own work.

Flow for an agent:
  1. attest_verify(target)            -> drafts a contract (implementation-blind) if none is approved,
                                         and returns it with open questions; or runs the checks.
  2. attest_answer(target, ...)       -> records the developer's answer to a question (example or rule).
  3. attest_approve(target)           -> freezes the draft as the approved contract.
  4. attest_verify(target)            -> tests, translates, proves; returns verdict, witnesses, report path.
  5. attest_check(target)             -> re-checks a later revision against saved contract and decisions.

All console output goes to stderr so the stdio protocol stays clean.
"""

from __future__ import annotations

import io
import json
import re
from atexit import register
from contextlib import redirect_stdout
from dataclasses import asdict
from pathlib import Path
from typing import Any

import anyio
from rich.console import Console

from .report import terminal

terminal.console = Console(stderr=True, highlight=False, soft_wrap=True)


def _split(target: str) -> tuple[Path, str]:
    if "::" not in target:
        raise ValueError("target must look like path/to/file.py::function")
    f, fn = target.rsplit("::", 1)
    return Path(f).resolve(), fn


def _store(path: Path):
    from .cli import _repo_for
    from .store import Store
    return Store(_repo_for(path, None))


def _draft_path(store, function: str) -> Path:
    return store.root / "contracts" / function / "draft.json"


def _summary(result, contract) -> dict[str, Any]:
    from .pytypes import parse_type, show_args
    types = [parse_type(p.py_type) for p in contract.signature.params]
    wits = []
    for t in result.tests:
        for w in t.witnesses:
            wits.append({"call": show_args(contract.function, w.args, types), "args": w.args,
                         "python": w.python_output if not w.python_raised else f"raised {w.python_raised}",
                         "required": w.expected, "found_by": t.level})
    return {
        "verdict": result.verdict, "summary": result.summary,
        "contract_revision": result.contract_revision,
        "contract_approved": result.contract_approved,
        "model_provenance": result.model_provenance,
        "clauses": [{"id": c.id, "english": c.english, "lean": c.lean, "source": c.source}
                    for c in contract.pre + contract.post],
        "counterexamples": wits[:6],
        "translation": result.translation.model_dump() if result.translation else None,
        "proofs": [{"clause": p.clause_id, "status": p.status, "method": p.method,
                    **({"checked_helpers": [h.model_dump() for h in p.checked_helpers]} if p.checked_helpers else {})}
                   for p in result.proofs],
        "decisions": result.decisions_checked,
        "mutation": result.signals.get("mutation"),
        "unsupported": result.unsupported,
        "certificate": result.certificate,
    }


def build_server():
    from mcp.server.mcpserver import MCPServer
    from .build_sessions import BuildSession

    builds: dict[str, BuildSession] = {}

    @register
    def stop_builds():
        for build in builds.values():
            build.cancel()

    server = MCPServer(
        name="attest",
        instructions=("Attest checks that a Python function does what the developer meant. It drafts a formal "
                      "contract without looking at the code, asks about ambiguities, tests the real Python against "
                      "it, and proves it in Lean when the code is in the supported subset. Never answer Attest's "
                      "questions or approve contracts on the developer's behalf: relay them."))

    @server.tool(description="Verify a Python function (target 'path/to/file.py::function'). If no contract is "
                             "approved yet, drafts one without reading the implementation and returns it with open "
                             "questions for the developer. Otherwise runs tests, translation and proofs.")
    def attest_verify(target: str, mutation: bool = False, use_proof_agent: bool = True) -> dict:
        from .agents.session import bundle_for_existing
        from .agents import spec
        from .workflow import snapshot_of, standalone_verify
        path, fn = _split(target)
        store = _store(path)
        if store.approved_contract(fn) is None:
            snap = snapshot_of(path, fn, boundary=store.repo)
            bundle, sig = bundle_for_existing(store, path, fn, snap)
            with redirect_stdout(io.StringIO()):
                c, sess, _ = spec.draft_contract(bundle, sig, store.root / "llm-cache")
            _draft_path(store, fn).parent.mkdir(parents=True, exist_ok=True)
            _draft_path(store, fn).write_text(c.model_dump_json(indent=2), encoding="utf-8")
            return {"status": "needs_approval",
                    "message": "Show the developer this draft contract and its questions. Record their answers with "
                               "attest_answer and their approval with attest_approve.",
                    "clauses": [{"id": x.id, "english": x.english, "lean": x.lean, "source": x.source}
                                for x in c.pre + c.post],
                    "questions": [{"id": q.id, "question": q.question, "input": q.args,
                                   "options": [{"output": cd.output, "meaning": cd.description,
                                                "has_rule": bool(cd.clause_lean),
                                                "rule": {"english": cd.clause_english or cd.description,
                                                         "lean": cd.clause_lean} if cd.clause_lean else None}
                                               for cd in q.candidates]}
                                  for q in c.open_questions]}
        with redirect_stdout(io.StringIO()):
            out = standalone_verify(store, path, fn, use_agent=use_proof_agent, mutation=mutation)
        contract = store.approved_contract(fn)
        from .pipeline import contract_with_decisions
        return {**_summary(out.result, contract_with_decisions(contract, store.decisions(fn))),
                "report_path": str(out.report_path) if out.report_path else None}

    @server.tool(description="Record the developer's answer to an open question. `accepted_json` is a JSON array of "
                             "every acceptable output for the question's input. scope: 'example' (this input only) "
                             "or 'rule' (apply the option's general rule; only when the developer says so). If the "
                             "rule changes draft examples, relay the review and pass its ID only after approval.")
    def attest_answer(target: str, question_id: str, accepted_json: str, scope: str = "example",
                      approve_example_changes: str = "") -> dict:
        from .agents import spec
        from .evidence.engine import _key
        from .evidence.rules import narrow_inferred_examples, preview_rule
        from .pytypes import parse_type, to_python
        from .questions import Answer, apply_answer
        from .pipeline import contract_with_decisions
        from .records import Contract, sha
        path, fn = _split(target)
        store = _store(path)
        c = Contract.model_validate_json(_draft_path(store, fn).read_text(encoding="utf-8")).finalize()
        q = next((x for x in c.open_questions if x.id == question_id), None)
        if q is None:
            return {"error": f"no open question {question_id}"}
        if scope not in ("example", "rule"):
            return {"error": "scope must be example or rule"}
        try:
            accepted = json.loads(accepted_json)
            if not isinstance(accepted, list) or not accepted:
                raise ValueError("accepted_json must contain an array of permitted outputs")
            ret = parse_type(c.signature.returns)
            for out in accepted:
                to_python(ret, out)
        except (ValueError, TypeError) as e:
            return {"error": str(e)}
        cand = next((cd for cd in q.candidates if _key([cd.output]) == _key(accepted)), None)
        rule = scope == "rule" and cand is not None and bool(cand.clause_lean)
        a = Answer(accepted, "rule" if rule else "example",
                   rule_english=(cand.clause_english or cand.description) if rule else "",
                   rule_lean=cand.clause_lean if rule else "", answered_by="developer (via MCP)")
        new, d = apply_answer(c, q, a, "mcp")
        problems = []
        narrowed = []
        if rule:
            clause = new.post[-1]
            preview = preview_rule(c, q, accepted, clause, store.build)
            if not preview.problem:
                new, narrowed = narrow_inferred_examples(new, clause.id, store.build)
            decisions = store.decisions(fn)
            checked = contract_with_decisions(new, decisions)
            problems = [preview.problem] if preview.problem else spec.check_draft(
                checked.model_copy(update={"open_questions": []}))
            if narrowed and not problems:
                changes = [asdict(ex) for ex in narrowed]
                review_id = sha([c.revision, q.model_dump(mode="json"), accepted, clause.lean, changes,
                                 [decision.model_dump(mode="json") for decision in decisions]])
                if approve_example_changes != review_id:
                    return {"status": "needs_developer", "review_id": review_id, "rule": clause.english,
                            "lean": clause.lean, "preview": asdict(preview), "narrowed_examples": changes,
                            "instruction": "Show the rule and example changes to the developer. After explicit approval, "
                                           "send the review_id as approve_example_changes. To keep only the answer, "
                                           "send scope='example'."}
        if problems:
            new, d = apply_answer(c, q, Answer(accepted, "example", answered_by="developer (via MCP)"), "mcp")
            narrowed = []
        store.save_decision(d)
        _draft_path(store, fn).write_text(new.model_dump_json(indent=2), encoding="utf-8")
        return {"decision": d.id, "scope": d.scope, "rule_problems": problems,
                "narrowed_examples": [asdict(ex) for ex in narrowed],
                "remaining_questions": [x.id for x in new.open_questions]}

    @server.tool(description="Approve the current draft contract (only after the developer has approved it). "
                             "Optionally drop clauses by id.")
    def attest_approve(target: str, drop_clause_ids: list[str] | None = None) -> dict:
        from .agents import spec
        from .records import Contract
        path, fn = _split(target)
        store = _store(path)
        c = Contract.model_validate_json(_draft_path(store, fn).read_text(encoding="utf-8"))
        drop = set(drop_clause_ids or [])
        c = c.model_copy(update={"pre": [x for x in c.pre if x.id not in drop],
                                 "post": [x for x in c.post if x.id not in drop], "open_questions": []}).finalize()
        problems = spec.check_draft(c, store.build)
        if problems:
            return {"error": "the draft needs changes before approval", "problems": problems}
        store.save_contract(c, approved=True, source=path)
        _draft_path(store, fn).unlink(missing_ok=True)
        return {"approved": c.revision, "clauses": [x.id for x in c.pre + c.post]}

    @server.tool(description="Start an Attest two-agent build from a task JSON and return a session ID. "
                             "Relay each needs_developer request to the developer and use attest_build_reply only "
                             "for their actual answers. Recorded scripted mode uses a fresh store.")
    async def attest_build_and_verify(task: str, agent: str = "scripted", replay: bool = True,
                                      prove: bool = True, wait_seconds: float = 0.0) -> dict:
        if agent not in ("scripted", "sdk", "codex"):
            return {"error": "agent must be scripted, sdk, or codex"}
        path = Path(task).resolve()
        if not path.is_file():
            return {"error": f"task file not found: {path}"}
        session = BuildSession(path, agent, replay=replay, prove=prove)
        builds[session.id] = session
        return await anyio.to_thread.run_sync(session.status, wait_seconds)

    @server.tool(description="Get the next developer question or completed result for an Attest build session.")
    async def attest_build_status(session_id: str, wait_seconds: float = 0.0) -> dict:
        session = builds.get(session_id)
        return await anyio.to_thread.run_sync(session.status, wait_seconds) if session else {"error": "unknown build session"}

    @server.tool(description="Give Attest the developer's actual response to the current build request. Use an "
                             "accepted JSON array for a question, apply true/false for a rule, or approve true/false "
                             "for a contract. Relay all options and their evidence before collecting the response.")
    async def attest_build_reply(session_id: str, request: int, reply: dict[str, Any], wait_seconds: float = 0.0) -> dict:
        session = builds.get(session_id)
        if session is None:
            return {"error": "unknown build session"}
        try:
            session.answer(request, reply)
        except (ValueError, OSError) as e:
            return {"error": str(e)}
        return await anyio.to_thread.run_sync(session.status, wait_seconds)

    @server.tool(description="Cancel an active Attest build session.")
    def attest_build_cancel(session_id: str) -> dict:
        session = builds.get(session_id)
        if session is None:
            return {"error": "unknown build session"}
        session.cancel()
        return session.status()

    @server.tool(description="Read evidence from an existing Attest run (no rerun). Provide the repository root and its run ID.")
    def attest_report(repo: str, run_id: str) -> dict:
        from .records import Contract, Result
        if not re.fullmatch(r"\d{8}-\d{6}-[0-9a-f]{4}", run_id):
            return {"error": "invalid run ID"}
        path = Path(repo).resolve() / ".attest" / "runs" / run_id
        if not (path / "report.html").is_file():
            return {"error": "report not found"}
        result = Result.model_validate_json((path / "result.json").read_text(encoding="utf-8"))
        contract = Contract.model_validate_json((path / "contract.json").read_text(encoding="utf-8"))
        candidate = path / "candidate.py"
        patch = path / "candidate.patch"
        return {**_summary(result, contract), "source_revision": result.source_revision,
                "report_path": str(path / "report.html"),
                "candidate_path": str(candidate) if candidate.is_file() else None,
                "patch_path": str(patch) if patch.is_file() and (path / "handoff.json").is_file() else None}

    @server.tool(description="Check a workspace build's candidate patch against the current target file without "
                             "applying it. Pass the run directory containing the report and the workspace root.")
    def attest_patch(run_dir: str, workspace: str) -> dict:
        from .handoff import inspect

        return inspect(Path(run_dir).resolve(), Path(workspace))

    @server.tool(description="Rerun one call against the approved contract and saved decisions. Pass the args array "
                             "from a counterexample to check a fix without running the verification suite.")
    def attest_reproduce(target: str, args: list[Any]) -> dict:
        from .workflow import reproduce

        path, fn = _split(target)
        return reproduce(_store(path), path, fn, args)

    @server.tool(description="Re-check a (later) revision of a function against its approved contract and every saved "
                             "decision. Returns the verdict, counterexamples and the report path.")
    def attest_check(target: str, mutation: bool = False) -> dict:
        from .pipeline import contract_with_decisions
        from .workflow import check
        path, fn = _split(target)
        store = _store(path)
        with redirect_stdout(io.StringIO()):
            out = check(store, path, fn, mutation=mutation)
        return {**_summary(out.result, contract_with_decisions(store.approved_contract(fn), store.decisions(fn))),
                "report_path": str(out.report_path) if out.report_path else None}

    @server.tool(description="Replay a certificate from scratch: hashes, Lean proofs in a fresh process, Python replay.")
    def attest_replay(certificate_dir: str, strict_translation: bool = False) -> dict:
        from .report.certificate import replay
        from .store import Store
        cert = Path(certificate_dir).resolve()
        store = Store(cert.parents[2])
        rep = replay(cert, store.build, strict_translation=strict_translation)
        return {"ok": rep.ok, "lines": rep.lines}

    return server


def main() -> None:
    build_server().run("stdio")
