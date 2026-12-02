"""Smoke checks for the actual Docker boundary, run on the Linux CI runner."""

import os
import secrets
import sys

import pytest

from attest import sandbox
from attest.lean import toolchain

pytestmark = pytest.mark.skipif(sys.platform != "linux" or os.environ.get("ATTEST_SANDBOX") != "docker",
                                reason="requires the configured Linux Docker sandbox")


def test_python_cannot_read_the_checkout_or_change_worker_files(tmp_path, monkeypatch):
    host_secret = tmp_path / "host-only.txt"
    host_secret.write_text("attest-host-canary", encoding="utf-8")
    monkeypatch.setenv("ATTEST_HOST_CANARY", "attest-host-canary")
    work = sandbox.work_root() / f"escape-test-{secrets.token_hex(8)}"
    work.mkdir()
    worker = work / "worker.py"
    worker.write_text(f"""
import os
import socket
from pathlib import Path

assert Path("worker.py").is_file()
assert not Path({str(host_secret)!r}).exists()
assert "ATTEST_HOST_CANARY" not in os.environ
assert not Path("/var/run/docker.sock").exists()
assert os.getuid() != 0
assert [interface for _, interface in socket.if_nameindex()] == ["lo"]
assert "CapEff:\\t0000000000000000" in Path("/proc/self/status").read_text()
try:
    Path("escape").write_text("blocked")
except OSError:
    pass
else:
    raise AssertionError("worker mount should be read-only")
Path("/tmp/scratch").write_text("ok")
print("isolated")
""", encoding="utf-8")
    try:
        code, out, err, timed_out, _ = sandbox.run([str(sandbox.python_exe()), "-I", "worker.py"], work, {}, 20, None)
        assert code == 0 and not timed_out and out.strip() == "isolated", err
        assert not (work / "escape").exists()
        code, out, err, timed_out, _ = sandbox.run(
            [str(sandbox.python_exe()), "-I", "-c", "while True: pass"], work, {}, 3, None)
        assert timed_out and code == -1
    finally:
        worker.unlink(missing_ok=True)
        work.rmdir()


def test_lean_checks_generated_files_without_mounting_their_directory(tmp_path):
    target = tmp_path / "Proof.lean"
    (tmp_path / "host-only.txt").write_text("attest-host-canary", encoding="utf-8")
    target.write_text('import Attest\n#eval System.FilePath.pathExists "host-only.txt"\n', encoding="utf-8")
    run = toolchain.check_file(target, timeout=30)
    assert run.ok and any(m.text.strip() == "false" for m in run.infos()), run.error_text()
