"""Run the CLI's developer dialogue as a resumable local build for MCP clients."""

from __future__ import annotations

import json
import os
import secrets
import signal
import subprocess
import sys
from collections import deque
from pathlib import Path
from threading import Condition, Thread


class BuildSession:
    def __init__(self, task: Path, agent: str, *, replay: bool, prove: bool):
        self.id = secrets.token_hex(8)
        self._condition = Condition()
        self._request: dict | None = None
        self._result: dict | None = None
        self._exit: int | None = None
        self._cancelled = False
        self._logs: deque[str] = deque(maxlen=12)
        args = [sys.executable, "-c", "from attest.cli import app; app()", "build", "--task", str(task),
                "--agent", agent, "--json-dialogue"]
        if replay:
            args.append("--replay")
            if agent == "scripted":
                args.append("--fresh-replay")
        if not prove:
            args.append("--no-prove")
        self._process = subprocess.Popen(args, cwd=task.parent, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, encoding="utf-8", errors="replace",
                                         creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0,
                                         start_new_session=os.name != "nt")
        Thread(target=self._read_requests, name=f"attest-build-{self.id}", daemon=True).start()
        Thread(target=self._read_logs, name=f"attest-build-logs-{self.id}", daemon=True).start()

    def _read_requests(self) -> None:
        assert self._process.stdout is not None
        with self._process.stdout as stream:
            for line in stream:
                try:
                    message = json.loads(line)
                except ValueError:
                    continue
                if not isinstance(message, dict):
                    continue
                with self._condition:
                    if message.get("kind") == "result":
                        self._result = message
                    elif message.get("kind") in ("question", "rule", "contract"):
                        self._request = message
                    self._condition.notify_all()
        code = self._process.wait()
        if self._process.stdin is not None:
            self._process.stdin.close()
        with self._condition:
            self._exit = code
            self._condition.notify_all()

    def _read_logs(self) -> None:
        assert self._process.stderr is not None
        with self._process.stderr as stream:
            for line in stream:
                with self._condition:
                    self._logs.append(line.rstrip())

    def status(self, wait_seconds: float = 0.0) -> dict:
        with self._condition:
            self._condition.wait_for(lambda: self._request or self._result is not None or self._exit is not None
                                     or self._cancelled, timeout=min(max(wait_seconds, 0), 20))
            common = {"session_id": self.id}
            if self._result is not None:
                return {**common, "status": "completed", "result": self._result}
            if self._cancelled:
                return {**common, "status": "cancelled"}
            if self._exit is not None:
                return {**common, "status": "error", "exit_code": self._exit, "details": list(self._logs)}
            if self._request is not None:
                return {**common, "status": "needs_developer", "request": self._request}
            return {**common, "status": "running"}

    def answer(self, request: int, reply: dict) -> None:
        with self._condition:
            if self._cancelled or self._result is not None or self._exit is not None:
                raise ValueError("the build has already ended")
            if self._request is None or self._request.get("request") != request:
                raise ValueError("use the current developer request number")
            assert self._process.stdin is not None
            self._process.stdin.write(json.dumps({**reply, "request": request}) + "\n")
            self._process.stdin.flush()
            self._request = None

    def cancel(self) -> None:
        with self._condition:
            if self._exit is not None or self._result is not None or self._cancelled:
                return
            self._cancelled = True
            self._condition.notify_all()
        proc = self._process
        if proc.poll() is not None:
            return
        if os.name == "nt":
            result = subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"], capture_output=True,
                                    creationflags=subprocess.CREATE_NO_WINDOW)
            if result.returncode and proc.poll() is None:
                proc.kill()
        else:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
