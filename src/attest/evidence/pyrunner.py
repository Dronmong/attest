"""Run the Python function under test in an isolated worker process.

Cases are sent in batches to a worker that imports a *copy* of the target file and
enforces a per-case time limit itself (a watchdog interrupts the running case).
If the worker dies or hangs, the batch is resumed after the offending case in a
fresh worker. With the sandbox on, the worker runs inside the AppContainer and
can see only its own work directory and the Python runtime.
"""

from __future__ import annotations

import hashlib
import json
import os
import secrets
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .. import sandbox
from ..records import Snapshot

WORKER = r'''
import dataclasses, importlib.util, json, sys, threading, _thread
from pathlib import Path
sys.setrecursionlimit(10000)
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
path, fn, types, per_case = sys.argv[1], sys.argv[2], json.loads(sys.argv[3]), float(sys.argv[4])
return_type = json.loads(sys.argv[5])
entry = sys.argv[6]

def conv(t, v):
    k = t["kind"]
    if k == "list": return [conv(t["args"][0], x) for x in v]
    if k == "tuple": return tuple(conv(a, x) for a, x in zip(t["args"], v))
    if k == "record":
        cls = record_classes[t["name"]]
        return cls(*(conv(a, x) for a, x in zip(t["args"], v, strict=True)))
    if k == "dict":
        key_type, value_type = t["args"]
        if not isinstance(v, list): raise TypeError("expected an ordered array of dictionary pairs")
        mapping = {conv(key_type, key): conv(value_type, val) for key, val in v}
        if len(mapping) != len(v): raise ValueError("dictionary wire values must have unique keys")
        return mapping
    return v

def back(v, t=None):
    if t is not None and t["kind"] == "record":
        if type(v) is not record_classes[t["name"]]: raise TypeError("unexpected frozen record return type")
        return [back(getattr(v, name), child) for name, child in zip(t["fields"], t["args"])]
    if t is not None and t["kind"] == "dict":
        if type(v) is not dict: raise TypeError("expected a dictionary return value")
        key_type, value_type = t["args"]
        return [[back(k, key_type), back(val, value_type)] for k, val in v.items()]
    if isinstance(v, dict) and t is not None:
        raise TypeError("unexpected dictionary return value")
    if isinstance(v, (list, tuple)):
        if t is not None and t["kind"] == "tuple" and len(t["args"]) == len(v):
            return [back(x, child) for child, x in zip(t["args"], v)]
        child = t["args"][0] if t is not None and t["kind"] == "list" else None
        return [back(x, child) for x in v]
    return v

record_classes = {}

def check_record_types(t):
    if t["kind"] == "record":
        cls = getattr(mod, t["name"])
        if (not dataclasses.is_dataclass(cls) or not cls.__dataclass_params__.frozen
                or [field.name for field in dataclasses.fields(cls)] != t["fields"]):
            raise TypeError(f"frozen dataclass {t['name']} differs from the declared layout")
        record_classes[t["name"]] = cls
    for child in t["args"]:
        check_record_types(child)

try:
    if entry:
        sys.path.insert(0, str(Path("project").resolve()))
        name = ".".join(Path(entry).with_suffix("").parts)
        parent, _, _ = name.rpartition(".")
        if parent:
            importlib.import_module(parent)
    else:
        name = "attest_target"
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    f = getattr(mod, fn)
    for t in types + ([return_type] if return_type is not None else []):
        check_record_types(t)
    print(json.dumps({"ready": True}), flush=True)
except BaseException as e:
    print(json.dumps({"ready": False, "error": f"{type(e).__name__}: {e}"}), flush=True)
    sys.exit(0)
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    req = json.loads(line)
    timer = threading.Timer(per_case, _thread.interrupt_main)
    try:
        args = [conv(t, a) for t, a in zip(types, req["args"])]
        timer.start()
        out = f(*args)
        timer.cancel()
        try:
            print(json.dumps({"out": back(out, return_type)}), flush=True)
        except (TypeError, ValueError):
            print(json.dumps({"raised": "UnserializableResult", "message": repr(out)[:200]}), flush=True)
    except KeyboardInterrupt:
        print(json.dumps({"timeout": True}), flush=True)
    except RecursionError:
        timer.cancel()
        print(json.dumps({"raised": "RecursionError", "message": ""}), flush=True)
    except Exception as e:
        timer.cancel()
        print(json.dumps({"raised": type(e).__name__, "message": str(e)[:200]}), flush=True)
    finally:
        timer.cancel()
'''


def _type_json(t) -> dict:
    shape = {"kind": t.kind, "args": [_type_json(a) for a in t.args]}
    if t.kind == "record":
        shape.update(name=t.name, fields=list(t.fields))
    return shape


@dataclass
class PyOutcome:
    args: list[Any]
    out: Any = None
    raised: str | None = None
    message: str = ""
    timeout: bool = False

    @property
    def ok(self) -> bool:
        return self.raised is None and not self.timeout


class PyRunner:
    def __init__(self, source_path: Path, function: str, types: list, timeout: float = 2.0, workdir: Path | None = None,
                 *, return_type=None, snapshot: Snapshot | None = None):
        self.path = Path(source_path).resolve()
        self.function = function
        self.types = types
        self.timeout = timeout
        self.return_type = return_type
        self.sandboxed = sandbox.enabled() and sandbox.prepare()
        src = snapshot.source.encode("utf-8") if snapshot is not None else self.path.read_bytes()
        key = hashlib.sha256(src + function.encode()).hexdigest()[:16]
        root = sandbox.work_root() / "py" if self.sandboxed else Path(workdir or (Path.cwd() / ".attest" / "build" / "py"))
        root.mkdir(parents=True, exist_ok=True)
        # Windows tempfile directories are owner-only. Inherit the sandbox work root's ACL instead.
        self.dir = root / f"{key}-{secrets.token_hex(8)}"
        self.dir.mkdir()
        self.entry = snapshot.entry if snapshot is not None else ""
        self.target = self.dir / "target_module.py"
        if self.entry:
            project = self.dir / "project"
            for name, source in snapshot.modules.items():
                path = project / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source, encoding="utf-8", newline="\n")
            self.target = project / self.entry
            self.target.parent.mkdir(parents=True, exist_ok=True)
        self.target.write_bytes(src)
        (self.dir / "worker.py").write_text(WORKER, encoding="utf-8")

    def _exec(self, stdin: str, timeout: float) -> tuple[int, str, str, bool]:
        args = ["worker.py", str(self.target.relative_to(self.dir)), self.function,
                json.dumps([_type_json(t) for t in self.types]), str(self.timeout),
                json.dumps(_type_json(self.return_type) if self.return_type else None), self.entry]
        if self.sandboxed:
            code, out, err, to, _ = sandbox.run([str(sandbox.python_exe()), "-I", *args], self.dir,
                                                {"PYTHONHASHSEED": "0", "PYTHONIOENCODING": "utf-8"}, timeout, stdin)
            return code, out, err, to
        env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("ANTHROPIC", "CLAUDE"))}
        env.update({"PYTHONHASHSEED": "0", "PYTHONIOENCODING": "utf-8"})
        try:
            p = subprocess.run([sys.executable, "-I", *args], cwd=self.dir, input=stdin, capture_output=True,
                               text=True, encoding="utf-8", errors="replace", timeout=timeout, env=env)
            return p.returncode, p.stdout, p.stderr, False
        except subprocess.TimeoutExpired as e:
            out = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
            return -1, out, "", True

    def run(self, cases: list[list[Any]]) -> list[PyOutcome]:
        results: list[PyOutcome] = []
        pending = list(cases)
        while pending:
            batch = pending[:2000]
            stdin = "".join(json.dumps({"args": a}) + "\n" for a in batch)
            code, out, err, timed_out = self._exec(stdin, timeout=30 + len(batch) * (self.timeout + 0.05))
            lines = [json.loads(l) for l in out.splitlines() if l.startswith("{")]
            if not lines or not lines[0].get("ready", False):
                msg = (lines[0].get("error") if lines else None) or err.strip()[-500:] or "worker did not start"
                raise RuntimeError(f"could not load {self.path.name}::{self.function}: {msg}")
            got = lines[1:]
            for a, r in zip(batch, got):
                if r.get("timeout"):
                    results.append(PyOutcome(a, timeout=True))
                elif "out" in r:
                    results.append(PyOutcome(a, out=r["out"]))
                else:
                    results.append(PyOutcome(a, raised=r.get("raised"), message=r.get("message", "")))
            done = len(got)
            if done < len(batch):
                # The worker died or hung on batch[done]: record it as a timeout and resume after it.
                results.append(PyOutcome(batch[done], timeout=True, message=err[-200:]))
                done += 1
            pending = pending[done:] if done < len(batch) else pending[len(batch):]
        return results

    def close(self) -> None:
        shutil.rmtree(self.dir)

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
