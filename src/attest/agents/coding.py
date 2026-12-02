"""Coding-agent adapters.

* ScriptedCoder returns fixed revisions (reproducible demos and acceptance tests).
* SdkCoder runs a live Claude Agent SDK coding agent in an isolated copy of the project
  (a worktree under .attest/worktrees/) with file tools only.

Both implement start / fix / update and return a Snapshot of the target file.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

from ..records import Signature, Snapshot, sha
from ..sources import snapshot_of
from .llm import DEFAULT_MODEL, Conversation, run_session


class CodingAdapter:
    label = "coding agent"

    def __init__(self, worktree: Path, target_file: str, function: str):
        self.worktree = worktree
        self.target_file = target_file
        self.function = function
        self.revision = 0
        self.cost_usd = 0.0

    @property
    def target(self) -> Path:
        return self.worktree / self.target_file

    def snapshot(self, label: str) -> Snapshot:
        if self.target.exists():
            return snapshot_of(self.target, self.function, label, boundary=self.worktree)
        return Snapshot(path=str(self.target), function=self.function, source="", label=label).finalize()

    def start(self, brief: str, sig: Signature, requirements: list[str]) -> Snapshot:  # pragma: no cover
        raise NotImplementedError

    def fix(self, feedback: str, requirements: list[str]) -> Snapshot:  # pragma: no cover
        raise NotImplementedError

    def update(self, requirements: list[str]) -> Snapshot:  # pragma: no cover
        raise NotImplementedError


class ScriptedCoder(CodingAdapter):
    label = "scripted coding agent"

    def __init__(self, worktree: Path, target_file: str, function: str, revisions: list[Path]):
        super().__init__(worktree, target_file, function)
        self.revisions = revisions

    def _apply(self, why: str) -> Snapshot:
        src = self.revisions[min(self.revision, len(self.revisions) - 1)]
        self.target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(src, self.target)
        self.revision += 1
        return self.snapshot(f"scripted revision {self.revision} ({why})")

    def start(self, brief, sig, requirements):
        return self._apply("initial")

    def fix(self, feedback, requirements):
        return self._apply("after feedback")

    def update(self, requirements):
        return self._apply("after requirements") if self.revision < len(self.revisions) else self.snapshot("unchanged")


CODER_SYSTEM = """You are a careful Python developer working in a project directory. Implement exactly what you are asked, in the named file, keeping the given function signature. Use only the Python standard library. Edit files with your file tools; do not just print code. When you are done, reply with one short sentence."""


class SdkCoder(CodingAdapter):
    label = "Claude Agent SDK coding agent"

    def __init__(self, worktree: Path, target_file: str, function: str, cache_dir: Path, replay: bool,
                 model: str = DEFAULT_MODEL, log=None, *, conversation: Conversation | None = None):
        super().__init__(worktree, target_file, function)
        self.cache_dir = cache_dir
        self.replay = replay
        self.model = model
        self.log = log
        self.conversation = conversation
        self.history: list[str] = []

    def _session(self, prompt: str, why: str) -> Snapshot:
        before = self.target.read_text(encoding="utf-8") if self.target.exists() else ""
        salt = sha({"before": before, "history": self.history})
        sess = run_session(self.cache_dir, "coder", CODER_SYSTEM, prompt, model=self.model, effort="high",
                           max_turns=30, replay=self.replay, builtin_tools=["Read", "Write", "Edit", "Glob", "Grep"],
                           cwd=self.worktree, permission_mode="acceptEdits", cache_salt=salt,
                           conversation=self.conversation)
        files = self.cache_dir / f"coder-{sess.request_hash}-files.json"
        if sess.replayed:
            content = json.loads(files.read_text(encoding="utf-8"))[self.target_file]
            self.target.write_text(content, encoding="utf-8")
        else:
            files.write_text(json.dumps({self.target_file: self.target.read_text(encoding="utf-8")
                                         if self.target.exists() else ""}), encoding="utf-8")
        self.cost_usd += sess.cost_usd
        self.history.append(prompt)
        self.revision += 1
        if self.log:
            self.log("coder_session", why=why, turns=sess.turns, cost_usd=sess.cost_usd, replayed=sess.replayed,
                     request_hash=sess.request_hash, continued_from=sess.continued_from)
        return self.snapshot(f"agent revision {self.revision} ({why})")

    def start(self, brief, sig, requirements):
        req = "".join(f"\n- {r}" for r in requirements)
        prompt = (f"{brief.strip()}\n\nWrite the function in `{self.target_file}` with exactly this signature:\n"
                  f"```python\n{sig.render()}:\n```\nInclude a docstring." + (f"\n\nConfirmed requirements:{req}" if req else ""))
        return self._session(prompt, "initial")

    def fix(self, feedback, requirements):
        req = "".join(f"\n- {r}" for r in requirements)
        prompt = (f"An independent verifier checked `{self.function}` in `{self.target_file}` against the approved "
                  f"contract and found a problem:\n\n{feedback}\n\nFix the implementation. Keep the signature."
                  + (f"\n\nConfirmed requirements:{req}" if req else ""))
        return self._session(prompt, "after feedback")

    def update(self, requirements):
        req = "".join(f"\n- {r}" for r in requirements)
        prompt = (f"The developer confirmed new requirements for `{self.function}` in `{self.target_file}`:{req}\n\n"
                  f"Update the implementation if it does not already meet them. Keep the signature.")
        return self._session(prompt, "after requirements")


def make_worktree(store_root: Path, run_id: str, project: Path | None) -> Path:
    wt = store_root / "worktrees" / run_id
    if wt.exists():
        shutil.rmtree(wt)
    if project and project.exists():
        shutil.copytree(project, wt, ignore=shutil.ignore_patterns(".attest", ".git", "__pycache__", ".venv"))
    else:
        wt.mkdir(parents=True)
    return wt
