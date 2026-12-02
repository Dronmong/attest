"""Running model sessions, with recording and replay.

Backend: the Claude Agent SDK (the Claude Code harness as a library). It runs on the
user's existing Claude Code login or an `ANTHROPIC_API_KEY`.

Isolation for drafting and proving sessions:
* `tools=[]` disables every built-in tool (no file, shell or web access);
* the only tools are Attest's in-process MCP tools, listed explicitly;
* `setting_sources=[]` loads no user or project settings or memory files;
* our own system prompt replaces the default one;
* independent draft and proof sessions use a scratch directory outside the repository.

Every session is recorded under `.attest/llm-cache/` keyed by a hash of its request.
`replay=True` serves recorded sessions only, so tests and demos run without credentials.
"""

from __future__ import annotations

import json
import os
import re
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Awaitable, Callable

import anyio

from ..records import sha

DEFAULT_MODEL = os.environ.get("ATTEST_MODEL", "claude-opus-5-5")


class ReplayMiss(RuntimeError):
    pass


@dataclass
class ToolDef:
    name: str
    description: str
    input_schema: dict
    handler: Callable[[dict], Awaitable[str]]  # returns text for the model; raise ToolError for is_error


class ToolError(Exception):
    pass


@dataclass
class Session:
    output: Any
    text: str
    transcript: list[dict] = field(default_factory=list)
    cost_usd: float = 0.0
    seconds: float = 0.0
    replayed: bool = False
    request_hash: str = ""
    turns: int = 0
    session_id: str = ""
    session_cost_usd: float | None = None
    continued_from: str | None = None

    def recording_hash(self) -> str:
        return sha({"request": self.request_hash, "output": self.output, "text": self.text,
                    "transcript": self.transcript})


@dataclass
class Conversation:
    """A single coder's history, used only for the code-visible evaluation baseline."""

    cwd: Path
    last: Session | None = None


def _scratch_dir() -> Path:
    base = Path(tempfile.gettempdir()) / "attest-sessions"
    base.mkdir(parents=True, exist_ok=True)
    d = Path(tempfile.mkdtemp(dir=base))
    return d


async def _run_live(system: str, prompt: str, *, schema: dict | None, tools: list[ToolDef], model: str,
                    effort: str, max_turns: int, builtin_tools: list[str] | None, cwd: Path | None,
                    permission_mode: str | None, budget_usd: float | None, resume: str | None = None) -> Session:
    import claude_agent_sdk as sdk

    transcript: list[dict] = []
    server = None
    allowed: list[str] = []
    if tools:
        def wrap(td: ToolDef):
            @sdk.tool(td.name, td.description, td.input_schema)
            async def _h(args: dict) -> dict:
                transcript.append({"tool_call": td.name, "input": args, "t": time.time()})
                try:
                    out = await td.handler(args)
                    transcript.append({"tool_result": td.name, "text": out[:20000]})
                    return {"content": [{"type": "text", "text": out}]}
                except ToolError as e:
                    transcript.append({"tool_error": td.name, "text": str(e)[:20000]})
                    return {"content": [{"type": "text", "text": str(e)}], "is_error": True}
            return _h
        server = sdk.create_sdk_mcp_server(name="attest", tools=[wrap(t) for t in tools])
        allowed = [f"mcp__attest__{t.name}" for t in tools]
    opts = sdk.ClaudeAgentOptions(
        tools=list(builtin_tools or []),
        allowed_tools=allowed + list(builtin_tools or []),
        mcp_servers={"attest": server} if server else {},
        system_prompt=system,
        model=model,
        effort=effort,
        max_turns=max_turns,
        setting_sources=[],
        cwd=str(cwd or _scratch_dir()),
        permission_mode=permission_mode or "default",
        output_format={"type": "json_schema", "schema": schema} if schema else None,
        max_budget_usd=budget_usd,
        resume=resume,
        env={"CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1", "DISABLE_TELEMETRY": "1"},
    )
    t0 = time.time()
    texts: list[str] = []
    result = None
    cli_version = None
    async for m in sdk.query(prompt=prompt, options=opts):
        if isinstance(m, sdk.SystemMessage) and m.subtype == "init":
            cli_version = re.match(r"(\d+)\.(\d+)\.(\d+)", str(m.data.get("claude_code_version", "")))
        elif isinstance(m, sdk.AssistantMessage):
            for b in m.content:
                if isinstance(b, sdk.TextBlock):
                    texts.append(b.text)
                    transcript.append({"assistant": b.text[:20000]})
                elif isinstance(b, sdk.ToolUseBlock):
                    transcript.append({"tool_use": b.name, "input": b.input})
        elif isinstance(m, sdk.ResultMessage):
            result = m
    if result is None:
        raise RuntimeError("the model session ended without a result")
    if result.is_error and result.subtype not in ("success",):
        raise RuntimeError(f"the model session failed: {result.subtype} {result.errors or ''}")
    out = result.structured_output
    if schema and out is None:
        # Fall back to parsing the final text as JSON.
        raw = (result.result or (texts[-1] if texts else "")).strip()
        if raw.startswith("```"):
            raw = raw.strip("`").split("\n", 1)[1] if "\n" in raw else raw
        try:
            out = json.loads(raw[raw.index("{"): raw.rindex("}") + 1])
        except (ValueError, json.JSONDecodeError):
            raise RuntimeError("the model did not return structured output")
    # Claude Code 2.1.277 began restoring the accumulated cost on resume.
    cumulative = cli_version is None or tuple(map(int, cli_version.groups())) >= (2, 1, 277)
    return Session(output=out, text="\n".join(texts), transcript=transcript, cost_usd=result.total_cost_usd or 0.0,
                   seconds=time.time() - t0, turns=result.num_turns, session_id=result.session_id,
                   session_cost_usd=result.total_cost_usd if cumulative else None)


def run_session(cache_dir: Path, role: str, system: str, prompt: str, *, schema: dict | None = None,
                tools: list[ToolDef] = (), model: str = DEFAULT_MODEL, effort: str = "high", max_turns: int = 30,
                replay: bool = False, builtin_tools: list[str] | None = None, cwd: Path | None = None,
                permission_mode: str | None = None, budget_usd: float | None = None,
                cache_salt: str = "", conversation: Conversation | None = None) -> Session:
    """Run (or replay) a model session. The request hash covers everything the model sees."""
    request = {"role": role, "model": model, "effort": effort, "system": system, "prompt": prompt,
               "schema": schema, "tools": [t.name for t in tools], "builtin": builtin_tools or [], "salt": cache_salt}
    previous = conversation.last if conversation else None
    if previous and previous.replayed != replay:
        raise ValueError("cannot mix live and recorded turns in a single conversation")
    if conversation is not None:
        request["conversation_parent"] = previous.recording_hash() if previous else None
        cwd = conversation.cwd
    key = sha(request)
    cache_dir.mkdir(parents=True, exist_ok=True)
    f = cache_dir / f"{role}-{key}.json"
    if replay:
        if not f.exists():
            (cache_dir / f"{role}-{key}.miss.json").write_text(json.dumps({"request": request}, indent=2), encoding="utf-8")
            raise ReplayMiss(f"no recorded {role} session for request {key} (run once without --replay)")
        rec = json.loads(f.read_text(encoding="utf-8"))
        if conversation is not None and rec.get("request") != request:
            raise ReplayMiss(f"recorded {role} turn does not match its conversation request {key}")
        sess = Session(output=rec["output"], text=rec.get("text", ""), transcript=rec.get("transcript", []),
                       replayed=True, turns=rec.get("turns", 0))
    else:
        resume = previous.session_id if previous else None
        sess = anyio.run(lambda: _run_live(system, prompt, schema=schema, tools=list(tools), model=model, effort=effort,
                                           max_turns=max_turns, builtin_tools=builtin_tools, cwd=cwd,
                                           permission_mode=permission_mode, budget_usd=budget_usd, resume=resume))
        if conversation is not None and (not sess.session_id or previous and sess.session_id != resume):
            raise RuntimeError("Claude did not return the expected continuing session")
        if previous is not None and sess.session_cost_usd is not None:
            sess.cost_usd = max(0.0, sess.session_cost_usd - (previous.session_cost_usd or 0.0))
        f.write_text(json.dumps({"request": request, "output": sess.output, "text": sess.text,
                                 "transcript": sess.transcript, "cost_usd": sess.cost_usd, "seconds": sess.seconds,
                                 "session_cost_usd": sess.session_cost_usd, "turns": sess.turns,
                                 "recorded_at": time.time()}, indent=2, default=str),
                     encoding="utf-8")
    sess.request_hash = key
    if conversation is not None:
        sess.continued_from = previous.request_hash if previous else None
        conversation.last = sess
    return sess


async def run_session_async(*args, **kwargs) -> Session:
    """Run a session from inside an event loop (sessions run in worker threads)."""
    return await anyio.to_thread.run_sync(lambda: run_session(*args, **kwargs))
