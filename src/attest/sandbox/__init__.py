"""The isolation boundary for Lean builds and code under test.

Mode is chosen by ATTEST_SANDBOX: "appcontainer" (default on Windows), "docker" on Linux, or "off".
Linux workers receive only read-only input and runtime mounts and bounded temporary storage.
With the sandbox on, every Lean elaboration, oracle run, proof check, and Python
test run happens inside a Windows AppContainer with no network access, in a
work directory under %LOCALAPPDATA%\\attest\\sandbox-work. The only other things
it can read are the Lean toolchain, the Attest Lean library, and the Python runtime.
"""

from __future__ import annotations

import hashlib
import os
import sys
import tempfile
from pathlib import Path

_prepared = False
_failed: str | None = None


def mode() -> str:
    m = os.environ.get("ATTEST_SANDBOX", "appcontainer" if os.name == "nt" else "off").lower()
    if m not in ("appcontainer", "docker", "off"):
        raise RuntimeError(f"unknown ATTEST_SANDBOX mode: {m}")
    if (m == "appcontainer" and os.name != "nt") or (m == "docker" and sys.platform != "linux"):
        raise RuntimeError(f"ATTEST_SANDBOX={m} is unavailable on {sys.platform}")
    return m


def enabled() -> bool:
    selected = mode()
    return selected == "docker" or (selected == "appcontainer" and _failed is None)


def work_root() -> Path:
    if os.name == "nt":
        cache = Path(os.environ.get("LOCALAPPDATA", Path.home()))
    else:
        cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    base = cache / "attest" / "sandbox-work"
    base.mkdir(parents=True, exist_ok=True)
    return base


def build_root_for(repo: Path) -> Path:
    key = hashlib.sha256(str(Path(repo).resolve()).lower().encode()).hexdigest()[:12]
    d = work_root() / "repos" / f"{Path(repo).name}-{key}"
    d.mkdir(parents=True, exist_ok=True)
    return d


def python_home() -> Path:
    # uv's minor-version directory is a mutable junction. Launch the same resolved runtime we grant.
    return Path(sys.base_prefix).resolve()


def python_exe() -> Path:
    return python_home() / ("python.exe" if os.name == "nt" else "bin/python3")


def prepare() -> bool:
    """Prepare the configured worker boundary. Explicit Linux isolation fails closed."""
    global _prepared, _failed
    selected = mode()
    if selected == "docker":
        from . import linux
        linux.prepare()
        return True
    if _prepared or selected == "off":
        return enabled()
    from ..lean import toolchain
    from . import appcontainer as ac
    try:
        ac.grant(toolchain.toolchain_dir())
        toolchain.ensure_library()
        ac.grant(toolchain.library_path())
        ac.grant(python_home())
        ac.grant(work_root(), write=True)
        _prepared = True
    except Exception as e:  # pragma: no cover - platform specific
        _failed = str(e)
        sys.stderr.write(f"attest: sandbox unavailable ({e}); running without isolation\n")
    return enabled()


def run(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float, stdin: str | None):
    """Run in the sandbox. Returns (exit code, stdout, stderr, timed_out, seconds)."""
    if mode() == "docker":
        from . import linux
        return linux.run(cmd, cwd, env, timeout, stdin)
    from . import appcontainer as ac
    prepare()
    return ac.run(cmd, cwd, env, timeout, stdin)


def lean_runner(cmd, cwd, env, timeout, stdin):
    """A `runner` for attest.lean.toolchain that executes Lean inside the sandbox."""
    from ..lean.toolchain import LeanRun, parse_run
    cwd = Path(cwd).resolve()
    lean_env = {"LEAN_PATH": env.get("LEAN_PATH", "")}
    if mode() == "docker" and not cwd.is_relative_to(work_root().resolve()):
        with tempfile.TemporaryDirectory(dir=work_root(), prefix="lean-check-") as scratch:
            staged = Path(scratch)
            (staged / cmd[-1]).write_bytes((cwd / cmd[-1]).read_bytes())
            code, out, err, timed_out, secs = run(cmd, staged, lean_env, timeout, stdin)
    else:
        code, out, err, timed_out, secs = run(cmd, cwd, lean_env, timeout, stdin)
    if timed_out:
        return LeanRun(ok=False, timed_out=True, seconds=secs, stderr="Lean timed out")
    if "--run" in cmd:
        return LeanRun(ok=code == 0, stdout=out, stderr=err, seconds=secs)
    return parse_run(code, out, err, secs)
