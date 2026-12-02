"""OpenAI Codex as a second model family (cross-vendor independence).

Roles:
* CodexCoder: a coding agent that edits the target file in Attest's worktree (`-s workspace-write`).
* draft_contract_codex: an implementation-blind spec drafter. Codex gets the evidence bundle in the prompt,
  an empty working directory, and a read-only sandbox. Attest runs the compile-and-repair loop itself
  (Codex has no Attest tools). **Enforcement by audit:** Codex's own event log is checked, and a draft
  from any session that executed a command, called a tool, or touched a file is discarded, so nothing
  it could have read can reach the contract.

Codex runs on the developer's ChatGPT login (the `codex` binary bundled with the VS Code extension,
or `ATTEST_CODEX`). `--ignore-user-config` keeps the developer's MCP servers and settings out.
Sessions are recorded under .attest/llm-cache like Claude sessions and replay without credentials.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ..records import Contract, EvidenceBundle, Signature, Snapshot, sha
from .coding import CODER_SYSTEM, CodingAdapter
from .llm import ReplayMiss

SAFE_ITEM_TYPES = {"agent_message", "reasoning", "todo_list"}


def find_codex() -> Path | None:
    env = os.environ.get("ATTEST_CODEX")
    if env and Path(env).exists():
        return Path(env)
    on_path = shutil.which("codex")
    if on_path:
        return Path(on_path)
    ext = Path.home() / ".vscode" / "extensions"
    pattern = "openai.chatgpt-*/bin/windows-x86_64/codex.exe" if os.name == "nt" else "openai.chatgpt-*/bin/*/codex"
    cands = sorted(ext.glob(pattern), key=lambda p: p.stat().st_mtime)  # newest extension version last
    return cands[-1] if cands else None


def default_model() -> str:
    m = os.environ.get("ATTEST_CODEX_MODEL")
    if m:
        return m
    cfg = Path.home() / ".codex" / "config.toml"
    if cfg.exists():
        for line in cfg.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip().startswith("model ") or line.strip().startswith("model="):
                return line.split("=", 1)[1].strip().strip('"')
    return "gpt-6.2-sol"


@dataclass
class CodexSession:
    output: Any
    text: str
    items: list[dict] = field(default_factory=list)
    tool_items: list[dict] = field(default_factory=list)
    usage: dict = field(default_factory=dict)
    seconds: float = 0.0
    replayed: bool = False
    request_hash: str = ""


def run_codex(cache_dir: Path, role: str, prompt: str, *, cwd: Path | None = None, sandbox: str = "read-only",
              schema: dict | None = None, model: str | None = None, effort: str = "high", replay: bool = False,
              salt: str = "", timeout: float = 1800) -> CodexSession:
    model = model or default_model()
    request = {"vendor": "openai-codex", "role": role, "model": model, "effort": effort, "prompt": prompt,
               "schema": schema, "sandbox": sandbox, "salt": salt}
    key = sha(request)
    cache_dir.mkdir(parents=True, exist_ok=True)
    f = cache_dir / f"codex-{role}-{key}.json"
    if replay:
        if not f.exists():
            (cache_dir / f"codex-{role}-{key}.miss.json").write_text(json.dumps({"request": request}, indent=2), encoding="utf-8")
            raise ReplayMiss(f"no recorded Codex {role} session for request {key}")
        r = json.loads(f.read_text(encoding="utf-8"))
        return CodexSession(r["output"], r.get("text", ""), r.get("items", []), r.get("tool_items", []), r.get("usage", {}),
                            0.0, True, key)
    exe = find_codex()
    if exe is None:
        raise RuntimeError("Codex was not found (install the ChatGPT VS Code extension or set ATTEST_CODEX)")
    work = Path(cwd) if cwd else Path(tempfile.mkdtemp(prefix="attest-codex-"))
    tmp = Path(tempfile.mkdtemp(prefix="attest-codex-io-"))
    cmd = [str(exe), "exec", "--ephemeral", "--ignore-user-config", "--skip-git-repo-check", "-s", sandbox,
           "-m", model, "-c", f'model_reasoning_effort="{effort}"', "-C", str(work), "--json",
           "-o", str(tmp / "last.txt")]
    if sandbox == "workspace-write" and os.name == "nt":
        # --ignore-user-config drops the Windows sandbox setting; without it Codex cannot write on Windows.
        cmd[2:2] = ["-c", 'windows.sandbox="elevated"']
    if schema:
        (tmp / "schema.json").write_text(json.dumps(schema), encoding="utf-8")
        cmd += ["--output-schema", str(tmp / "schema.json")]
    cmd.append("-")  # prompt on stdin
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("ANTHROPIC", "CLAUDE"))}
    t0 = time.time()
    proc = subprocess.run(cmd, input=prompt, capture_output=True, text=True, encoding="utf-8", errors="replace",
                          timeout=timeout, env=env)
    items, usage = [], {}
    for line in proc.stdout.splitlines():
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            continue
        if ev.get("type") == "item.completed":
            items.append(ev.get("item", {}))
        if ev.get("type") == "turn.completed":
            usage = ev.get("usage", {})
    text = (tmp / "last.txt").read_text(encoding="utf-8") if (tmp / "last.txt").exists() else ""
    if proc.returncode != 0 and not text:
        raise RuntimeError(f"Codex failed (exit {proc.returncode}): {proc.stderr[-600:]}")
    tool_items = [i for i in items if i.get("type") not in SAFE_ITEM_TYPES]
    out = None
    if schema:
        try:
            out = json.loads(text[text.index("{"): text.rindex("}") + 1])
        except ValueError:
            raise RuntimeError("Codex did not return structured output")
    sess = CodexSession(out, text, items, tool_items, usage, time.time() - t0, False, key)
    f.write_text(json.dumps({"request": request, "output": out, "text": text, "items": items, "tool_items": tool_items,
                             "usage": usage, "seconds": sess.seconds, "recorded_at": time.time()}, indent=2),
                 encoding="utf-8")
    shutil.rmtree(tmp, ignore_errors=True)
    return sess


# ----------------------------------------------------------------------------- coding agent

class CodexCoder(CodingAdapter):
    label = "OpenAI Codex coding agent"

    def __init__(self, worktree: Path, target_file: str, function: str, cache_dir: Path, replay: bool, log=None):
        super().__init__(worktree, target_file, function)
        self.cache_dir = cache_dir
        self.replay = replay
        self.log = log
        self.history: list[str] = []

    def _session(self, prompt: str, why: str) -> Snapshot:
        before = self.target.read_text(encoding="utf-8") if self.target.exists() else ""
        salt = sha({"before": before, "history": self.history})
        sess = run_codex(self.cache_dir, "coder", CODER_SYSTEM + "\n\n" + prompt, cwd=self.worktree,
                         sandbox="workspace-write", replay=self.replay, salt=salt)
        files = self.cache_dir / f"codex-coder-{sess.request_hash}-files.json"
        if sess.replayed:
            self.target.write_text(json.loads(files.read_text(encoding="utf-8"))[self.target_file], encoding="utf-8")
        else:
            files.write_text(json.dumps({self.target_file: self.target.read_text(encoding="utf-8")
                                         if self.target.exists() else ""}), encoding="utf-8")
        self.history.append(prompt)
        self.revision += 1
        if self.log:
            self.log("coder_session", vendor="openai-codex", why=why, replayed=sess.replayed,
                     tokens=sess.usage.get("output_tokens", 0))
        return self.snapshot(f"codex revision {self.revision} ({why})")

    def start(self, brief, sig, requirements):
        req = "".join(f"\n- {r}" for r in requirements)
        return self._session(f"{brief.strip()}\n\nWrite the function in `{self.target_file}` with exactly this "
                             f"signature:\n```python\n{sig.render()}:\n```\nInclude a docstring."
                             + (f"\n\nConfirmed requirements:{req}" if req else ""), "initial")

    def fix(self, feedback, requirements):
        req = "".join(f"\n- {r}" for r in requirements)
        return self._session(f"An independent verifier checked `{self.function}` in `{self.target_file}` against the "
                             f"approved contract and found a problem:\n\n{feedback}\n\nFix the implementation. Keep the "
                             "signature." + (f"\n\nConfirmed requirements:{req}" if req else ""), "after feedback")

    def update(self, requirements):
        req = "".join(f"\n- {r}" for r in requirements)
        return self._session(f"The developer confirmed new requirements for `{self.function}` in `{self.target_file}`:"
                             f"{req}\n\nUpdate the implementation if it does not already meet them. Keep the signature.",
                             "after requirements")


# ----------------------------------------------------------------------------- spec drafter

NO_TOOLS = ("You must not run any commands, read any files, or use any tools: answer only from the evidence in this "
            "message. Any tool use invalidates your answer. Return the contract as JSON matching the schema.")


def draft_contract_codex(bundle: EvidenceBundle, sig: Signature, cache_dir: Path, *, replay: bool = False,
                         rounds: int = 4, log=None) -> Contract | None:
    """An implementation-blind draft from Codex, repaired with Attest's compiler feedback. None if it fails."""
    from . import spec
    base = spec.SYSTEM.replace("{vocab}", spec.vocabulary_text()).replace(
        "Before answering, call lean_compile with your draft and fix every problem it reports. Your final answer is "
        "the draft that compiled.", "Attest compiles your draft and may send back problems to fix.")
    prompt = f"{base}\n\n{NO_TOOLS}\n\n{spec.render_bundle(bundle)}"
    feedback = ""
    empty = Path(tempfile.mkdtemp(prefix="attest-codex-spec-"))
    for k in range(rounds):
        p = prompt + (f"\n\n## Your previous draft had these problems\n{feedback}" if feedback else "")
        sess = run_codex(cache_dir, "spec", p, cwd=empty, sandbox="read-only", schema=spec.DRAFT_SCHEMA,
                         replay=replay, salt=str(k))
        if sess.tool_items:
            if log:
                log("codex_draft_discarded", reason="tool use", items=[i.get("type") for i in sess.tool_items])
            return None
        try:
            c = spec.draft_to_contract(sess.output, sig, "spec-agent:openai-codex" + (" (replayed)" if sess.replayed else ""))
        except Exception as e:
            feedback = f"- the draft could not be read: {e}"
            continue
        problems = spec.check_draft(c)
        if not problems:
            if log:
                log("codex_draft_ready", contract=c.revision, rounds=k + 1, replayed=sess.replayed)
            return c
        feedback = "- " + "\n- ".join(problems)
        feedback = feedback[:6000]
        prompt_draft = json.dumps(sess.output)[:6000]
        feedback = f"Your draft:\n```json\n{prompt_draft}\n```\nProblems:\n{feedback}"
    return None
