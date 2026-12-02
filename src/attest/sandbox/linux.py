"""Run one Python or Lean worker in a disposable Linux Docker container."""

from __future__ import annotations

import csv
import io
import os
import secrets
import selectors
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path

from . import python_exe, python_home, work_root

IMAGE = "ubuntu:24.04"
MAX_OUTPUT = 64 * 1024 * 1024
PYTHON = Path("/opt/attest-python")
LEAN = Path("/opt/attest-lean")
LIBRARY = Path("/opt/attest-library")
WORK = Path("/work")


@lru_cache(maxsize=1)
def prepare() -> tuple[str, str]:
    docker = shutil.which("docker")
    if not docker:
        raise RuntimeError("Linux isolation needs Docker and a running local daemon")
    if python_home() in (Path("/"), Path("/usr"), Path("/usr/local")):
        raise RuntimeError("Linux isolation needs a standalone Python runtime. Try uv with --managed-python.")
    image = os.environ.get("ATTEST_SANDBOX_IMAGE", IMAGE)
    try:
        checked = subprocess.run([docker, "image", "inspect", "--format", "{{.Id}}", image],
                                 capture_output=True, text=True, timeout=15)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise RuntimeError(f"Docker isolation is unavailable ({e})") from e
    if checked.returncode:
        raise RuntimeError(f"Docker isolation needs a local {image} image and a running daemon. "
                           f"Run docker pull {image}. {checked.stderr.strip()}")
    return docker, checked.stdout.strip()


def _mount(source: Path, target: Path) -> str:
    options = io.StringIO()
    csv.writer(options, lineterminator="\n").writerow([
        "type=bind", f"source={source}", f"target={target}", "readonly", "bind-recursive=disabled",
    ])
    return options.getvalue().removesuffix("\n")


def run(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float, stdin: str | None
        ) -> tuple[int, str, str, bool, float]:
    from ..lean import toolchain

    docker, image = prepare()
    cwd = cwd.resolve()
    root = work_root().resolve()
    if cwd == root or not cwd.is_relative_to(root):
        raise RuntimeError("Docker isolation requires a private Attest worker directory")
    executable = Path(cmd[0]).resolve()
    mounts = [_mount(cwd, WORK)]
    worker_env = {"HOME": "/tmp", "LANG": "C.UTF-8"}
    if executable == python_exe().resolve():
        mounts.append(_mount(python_home(), PYTHON))
        program = PYTHON / python_exe().relative_to(python_home())
        worker_env.update({k: env[k] for k in ("PYTHONHASHSEED", "PYTHONIOENCODING") if k in env})
    elif executable == toolchain.lean_exe().resolve():
        mounts.extend([_mount(toolchain.toolchain_dir().resolve(), LEAN),
                       _mount(toolchain.library_path().resolve(), LIBRARY)])
        program = LEAN / "bin" / "lean"
        worker_env["LEAN_PATH"] = str(LIBRARY)
    else:
        raise RuntimeError("Docker isolation can launch only the configured Python and Lean workers")

    name = f"attest-worker-{secrets.token_hex(12)}"
    uid, gid = os.getuid(), os.getgid()
    args = [docker, "run", "--rm", "--interactive", "--init", "--pull=never", "--network=none", "--read-only",
            "--cap-drop=ALL", "--security-opt=no-new-privileges", "--pids-limit=128", "--memory=2g",
            "--memory-swap=2g", "--cpus=2", "--log-driver=none", "--user", f"{uid or 65534}:{gid or 65534}",
            "--tmpfs", "/tmp:rw,nosuid,nodev,noexec,size=128m,mode=1777", "--workdir", str(WORK),
            "--name", name, "--entrypoint", str(program)]
    for mount in mounts:
        args.extend(["--mount", mount])
    for key, value in worker_env.items():
        args.extend(["--env", f"{key}={value}"])
    args.extend([image, *cmd[1:]])

    started = time.perf_counter()
    stdout, stderr = bytearray(), bytearray()
    with tempfile.TemporaryFile() as feed:
        feed.write((stdin or "").encode("utf-8"))
        feed.seek(0)
        with subprocess.Popen(args, stdin=feed, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                _collect(proc, started + timeout, stdout, stderr)
                code = proc.wait(timeout=max(0, started + timeout - time.perf_counter()))
            except BaseException as e:
                proc.kill()
                subprocess.run([docker, "rm", "--force", name], capture_output=True, timeout=10)
                if isinstance(e, (TimeoutError, subprocess.TimeoutExpired)):
                    return -1, _decode(stdout), "Docker worker timed out", True, time.perf_counter() - started
                raise
    out, err = _decode(stdout), _decode(stderr)
    if code in (125, 126, 127):
        raise RuntimeError(f"Docker could not start the isolated worker. {err.strip()}")
    return code, out, err, False, time.perf_counter() - started


def _decode(stream: bytearray) -> str:
    return stream.decode("utf-8", errors="replace")


def _collect(proc: subprocess.Popen, deadline: float, stdout: bytearray, stderr: bytearray) -> None:
    with selectors.DefaultSelector() as selector:
        selector.register(proc.stdout, selectors.EVENT_READ, stdout)
        selector.register(proc.stderr, selectors.EVENT_READ, stderr)
        while selector.get_map():
            remaining = deadline - time.perf_counter()
            if remaining <= 0:
                raise TimeoutError
            for key, _ in selector.select(remaining):
                block = os.read(key.fd, 65536)
                if not block:
                    selector.unregister(key.fileobj)
                    continue
                key.data.extend(block)
                if len(stdout) + len(stderr) > MAX_OUTPUT:
                    raise RuntimeError("Docker worker exceeded the 64 MiB output limit")
