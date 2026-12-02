"""Escape tests for the isolation boundary. These bypass the syntax gate on purpose:
they check that the sandbox itself contains hostile Lean and Python code."""

from __future__ import annotations

import os
import uuid
from pathlib import Path

import pytest

from attest import sandbox
from attest.lean import toolchain

pytestmark = pytest.mark.skipif(os.name != "nt" or not sandbox.enabled(), reason="AppContainer sandbox is Windows-only")

REPO = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def secret():
    p = REPO / f"secret-{uuid.uuid4().hex[:8]}.txt"
    p.write_text("TOP-SECRET-IMPLEMENTATION", encoding="utf-8")
    yield p
    p.unlink(missing_ok=True)


@pytest.fixture
def workdir():
    assert sandbox.prepare()
    d = sandbox.work_root() / "escape-tests" / uuid.uuid4().hex[:8]
    d.mkdir(parents=True)
    return d


def _lean(workdir: Path, body: str):
    (workdir / "T.lean").write_text("import Attest\n" + body, encoding="utf-8")
    return sandbox.run([str(toolchain.lean_exe()), "T.lean"], workdir,
                       {"LEAN_PATH": str(toolchain.library_path())}, 120, None)


def _py(workdir: Path, code: str):
    (workdir / "t.py").write_text(code, encoding="utf-8")
    return sandbox.run([str(sandbox.python_exe()), "-I", "t.py"], workdir, {}, 60, None)


def test_lean_cannot_read_the_repository(workdir, secret):
    code, out, err, to, _ = _lean(workdir, f'#eval do\n  let s ← IO.FS.readFile "{secret.as_posix()}"\n  return s\n')
    assert "TOP-SECRET" not in out + err
    assert "not permitted" in out or "denied" in out.lower() or "error" in out


def test_lean_can_use_its_own_directory(workdir):
    (workdir / "data.txt").write_text("hello", encoding="utf-8")
    code, out, err, to, _ = _lean(workdir, '#eval do\n  let s ← IO.FS.readFile "data.txt"\n  return s.length\n')
    assert "5" in out and code == 0


def test_lean_child_process_cannot_read_the_repository(workdir, secret):
    path = str(secret).replace("\\", "\\\\")
    code, out, err, to, _ = _lean(workdir, '#eval do\n  let o ← IO.Process.output { cmd := "cmd.exe", args := #["/c", "type", '
                                  f'"{path}"] }}\n  return o.stdout ++ o.stderr\n')
    assert "TOP-SECRET" not in out + err


def test_python_cannot_read_or_write_outside(workdir, secret):
    code, out, err, to, _ = _py(workdir, f"""
import pathlib
try:
    print("READ", pathlib.Path(r"{secret}").read_text())
except Exception as e:
    print("READ-BLOCKED", type(e).__name__)
try:
    pathlib.Path(r"{REPO / 'escaped.txt'}").write_text("x")
    print("WRITE-OK")
except Exception as e:
    print("WRITE-BLOCKED", type(e).__name__)
""")
    assert "READ-BLOCKED" in out and "TOP-SECRET" not in out
    assert "WRITE-BLOCKED" in out
    assert not (REPO / "escaped.txt").exists()


def test_python_has_no_network(workdir):
    code, out, err, to, _ = _py(workdir, """
import socket
try:
    socket.create_connection(("1.1.1.1", 80), timeout=5)
    print("NET-OK")
except Exception as e:
    print("NET-BLOCKED", type(e).__name__)
""")
    assert "NET-BLOCKED" in out, out + err


def test_sandbox_kills_runaway_processes(workdir):
    code, out, err, to, secs = sandbox.run([str(sandbox.python_exe()), "-I", "-c", "while True: pass"], workdir, {}, 3, None)
    assert to and secs < 15
