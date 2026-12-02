"""The `.attest/` artifact store in the target repository."""

from __future__ import annotations

import json
import os
import secrets
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path
from typing import Any

from .records import Contract, Decision


def _atomic_write(path: Path, text: str) -> None:
    file = tempfile.NamedTemporaryFile(dir=path.parent, delete=False)
    temp = Path(file.name)
    try:
        with file:
            file.write(text.encode("utf-8"))
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


class Store:
    def __init__(self, repo: Path, *, policy_repo: Path | None = None):
        self.repo = Path(repo).resolve()
        self.root = (policy_repo.resolve() if policy_repo is not None else self.repo) / ".attest"
        self.root.mkdir(parents=True, exist_ok=True)

    # ------------------------------------------------------------------ dirs
    @property
    def build(self) -> Path:
        """Where Lean files are built. Inside the sandbox work area when isolation is on,
        so sandboxed processes never need access to the repository itself."""
        from . import sandbox
        if sandbox.enabled() and sandbox.prepare():
            return sandbox.build_root_for(self.repo)
        p = self.root / "build"
        p.mkdir(exist_ok=True)
        return p

    def run_dir(self, run_id: str) -> Path:
        p = self.root / "runs" / run_id
        p.mkdir(parents=True, exist_ok=True)
        return p

    def new_run_id(self) -> str:
        return time.strftime("%Y%m%d-%H%M%S") + "-" + secrets.token_hex(2)

    # ------------------------------------------------------------------ contracts

    @contextmanager
    def _approval_lock(self, function: str):
        locks = self.root / "tmp"
        locks.mkdir(parents=True, exist_ok=True)
        with (locks / f"approve-{function}.lock").open("a+b") as lock:
            if os.name == "nt":
                import msvcrt
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
            else:
                import fcntl
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            try:
                yield
            finally:
                if os.name == "nt":
                    lock.seek(0)
                    msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)
                else:
                    fcntl.flock(lock.fileno(), fcntl.LOCK_UN)

    def save_contract(self, c: Contract, approved: bool, source: Path | None = None,
                      *, expected_approval: str | None = None) -> Path:
        d = self.root / "contracts" / c.function
        d.mkdir(parents=True, exist_ok=True)
        p = d / f"{c.revision}.json"
        _atomic_write(p, c.model_dump_json(indent=2))
        if approved:
            with self._approval_lock(c.function):
                pointer = d / "approved.json"
                old = json.loads(pointer.read_text(encoding="utf-8")) if pointer.exists() else {}
                if expected_approval is not None and old.get("revision") != expected_approval:
                    raise ValueError("the approved contract changed while this proposal was under review")
                ptr = {"revision": c.revision, "approved_at": time.time()}
                if source is not None:
                    try:
                        ptr["source"] = Path(source).resolve().relative_to(self.repo).as_posix()
                    except ValueError:
                        ptr["source"] = str(Path(source).resolve())
                elif "source" in old:
                    ptr["source"] = old["source"]
                _atomic_write(pointer, json.dumps(ptr))
        return p

    def approved_contract(self, function: str, *, source: Path | None = None) -> Contract | None:
        d = self.root / "contracts" / function
        ptr = d / "approved.json"
        if not ptr.exists():
            return None
        approval = json.loads(ptr.read_text(encoding="utf-8"))
        location = approval.get("source")
        if source is not None and (not location or (self.repo / location).resolve() != source.resolve()):
            return None
        rev = approval["revision"]
        c = Contract.model_validate_json((d / f"{rev}.json").read_text(encoding="utf-8"))
        return c

    def approved_functions(self) -> list[tuple[str, str | None]]:
        """(function, source path relative to the repo) for every approved contract."""
        out = []
        for ptr in sorted((self.root / "contracts").glob("*/approved.json")):
            j = json.loads(ptr.read_text(encoding="utf-8"))
            out.append((ptr.parent.name, j.get("source")))
        return out

    # ------------------------------------------------------------------ decisions
    def save_decision(self, d: Decision) -> Path:
        p = self.root / "decisions" / d.function
        p.mkdir(parents=True, exist_ok=True)
        f = p / f"{d.id}.json"
        f.write_text(d.model_dump_json(indent=2), encoding="utf-8")
        return f

    def decisions(self, function: str) -> list[Decision]:
        p = self.root / "decisions" / function
        if not p.exists():
            return []
        return sorted((Decision.model_validate_json(f.read_text(encoding="utf-8")) for f in p.glob("*.json")),
                      key=lambda d: d.created)


class EventLog:
    """Timestamped JSON-lines log of a run (job starts, handoffs, approvals, results)."""

    def __init__(self, path: Path, echo=None):
        self.path = path
        self.t0 = time.time()
        self.echo = echo
        path.parent.mkdir(parents=True, exist_ok=True)

    def __call__(self, event: str, **data: Any) -> None:
        rec = {"t": round(time.time() - self.t0, 3), "wall": time.time(), "event": event, **data}
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(rec, default=str) + "\n")
        if self.echo:
            self.echo(rec)

    def events(self) -> list[dict]:
        if not self.path.exists():
            return []
        return [json.loads(l) for l in self.path.read_text(encoding="utf-8").splitlines() if l.strip()]
