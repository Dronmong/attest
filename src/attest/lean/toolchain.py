"""Locating the pinned Lean toolchain and running Lean on generated files."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[3]  # .../attest (repo root)


def lean_project() -> Path:
    env = os.environ.get("ATTEST_LEAN_PROJECT")
    if env:
        return Path(env)
    checkout = PACKAGE_ROOT / "lean"
    if (checkout / "lean-toolchain").is_file():
        return checkout
    return Path(__file__).resolve().parents[1] / "_lean"


@lru_cache(maxsize=1)
def toolchain_name() -> str:
    return (lean_project() / "lean-toolchain").read_text().strip()


@lru_cache(maxsize=1)
def toolchain_dir() -> Path:
    name = toolchain_name()  # leanprover/lean4:v4.36.0
    org, ver = name.split(":")
    folder = org.replace("/", "--") + "---" + ver
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    d = elan_home / "toolchains" / folder
    if not d.exists():
        raise RuntimeError(f"Lean toolchain {name} is not installed (expected {d}). Run `elan toolchain install {name}`.")
    return d


def lean_exe() -> Path:
    exe = toolchain_dir() / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return exe


def lake_exe() -> Path:
    return toolchain_dir() / "bin" / ("lake.exe" if os.name == "nt" else "lake")


def library_path() -> Path:
    return lean_project() / ".lake" / "build" / "lib" / "lean"


_built = False


def ensure_library() -> None:
    """Build the Attest Lean library once per process."""
    global _built
    if _built:
        return
    proc = subprocess.run([str(lake_exe()), "build"], cwd=lean_project(), capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        raise RuntimeError("building the Attest Lean library failed:\n" + proc.stdout[-3000:] + proc.stderr[-3000:])
    _built = True


def library_hash() -> str:
    import hashlib
    h = hashlib.sha256()
    for p in sorted((lean_project() / "Attest").rglob("*.lean")) + [lean_project() / "Attest.lean"]:
        h.update(p.name.encode())
        h.update(p.read_bytes())
    return h.hexdigest()[:16]


@dataclass
class LeanMessage:
    severity: str
    line: int
    col: int
    text: str

    def short(self) -> str:
        return f"{self.severity} line {self.line}:{self.col}: {self.text}"


@dataclass
class LeanRun:
    ok: bool
    messages: list[LeanMessage] = field(default_factory=list)
    stdout: str = ""
    stderr: str = ""
    seconds: float = 0.0
    timed_out: bool = False

    @property
    def errors(self) -> list[LeanMessage]:
        return [m for m in self.messages if m.severity == "error"]

    def infos(self) -> list[LeanMessage]:
        return [m for m in self.messages if m.severity == "information"]

    def error_text(self, limit: int = 6000) -> str:
        txt = "\n\n".join(m.short() for m in self.errors) or self.stderr or self.stdout
        return txt[:limit]


def _env() -> dict[str, str]:
    env = dict(os.environ)
    env["LEAN_PATH"] = str(library_path())
    return env


def _auto_runner(path: Path, runner):
    """Use the sandbox for files that live in the sandbox work area."""
    if runner is not None:
        return runner
    from .. import sandbox
    if sandbox.mode() == "docker":
        return sandbox.lean_runner
    if sandbox.enabled() and sandbox.prepare():
        try:
            Path(path).resolve().relative_to(sandbox.work_root().resolve())
            return sandbox.lean_runner
        except ValueError:
            return None
    return None


def check_file(path: Path, timeout: float = 300.0, runner=None) -> LeanRun:
    """Elaborate a Lean file and collect its messages."""
    ensure_library()
    runner = _auto_runner(path, runner)
    cmd = [str(lean_exe()), "--json", str(path.name)]
    if runner is not None:
        return runner(cmd, path.parent, _env(), timeout, None)
    t0 = time.time()
    try:
        proc = subprocess.run(cmd, cwd=path.parent, capture_output=True, text=True, timeout=timeout, env=_env(),
                              encoding="utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        return LeanRun(ok=False, timed_out=True, seconds=time.time() - t0, stderr="Lean timed out")
    return parse_run(proc.returncode, proc.stdout, proc.stderr, time.time() - t0)


def parse_run(returncode: int, stdout: str, stderr: str, seconds: float) -> LeanRun:
    msgs: list[LeanMessage] = []
    for line in stdout.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            j = json.loads(line)
        except json.JSONDecodeError:
            continue
        pos = j.get("pos") or {}
        msgs.append(LeanMessage(j.get("severity", "information"), pos.get("line", 0), pos.get("column", 0),
                                j.get("data", "")))
    ok = returncode == 0 and not any(m.severity == "error" for m in msgs)
    return LeanRun(ok=ok, messages=msgs, stdout=stdout, stderr=stderr, seconds=seconds)


def run_main(path: Path, stdin: str, timeout: float = 600.0, runner=None) -> LeanRun:
    """Run `main` of a Lean file with the interpreter, feeding stdin."""
    ensure_library()
    runner = _auto_runner(path, runner)
    cmd = [str(lean_exe()), "--run", str(path.name)]
    if runner is not None:
        return runner(cmd, path.parent, _env(), timeout, stdin)
    t0 = time.time()
    try:
        proc = subprocess.run(cmd, cwd=path.parent, input=stdin, capture_output=True, text=True, timeout=timeout,
                              env=_env(), encoding="utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        return LeanRun(ok=False, timed_out=True, seconds=time.time() - t0, stderr="Lean timed out")
    return LeanRun(ok=proc.returncode == 0, stdout=proc.stdout, stderr=proc.stderr, seconds=time.time() - t0)


def fresh_dir(base: Path, name: str) -> Path:
    d = base / name
    if d.exists():
        shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True, exist_ok=True)
    return d
