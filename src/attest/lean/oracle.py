"""Evaluate contracts (and Lean models) on concrete cases by running Lean."""

from __future__ import annotations

import json
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ..pytypes import from_lean_json, parse_type, to_lean_json, to_python
from ..records import Contract, LeanModel, sha
from . import templates, toolchain


@dataclass
class OracleVerdict:
    args: list[Any]
    in_domain: bool
    clauses: dict[str, bool] = field(default_factory=dict)  # postcondition clause -> holds
    pre_clauses: dict[str, bool] = field(default_factory=dict)
    model_ok: Any = None
    model_error: str | None = None
    has_model: bool = False
    error: str | None = None

    @property
    def failed(self) -> list[str]:
        return [k for k, v in self.clauses.items() if not v]


class OracleError(RuntimeError):
    pass


class Oracle:
    """Compiles a contract (and optionally a model) into a Lean oracle program."""

    def __init__(self, contract: Contract, model: LeanModel | None, build_root: Path, runner=None):
        self.contract = contract
        self.model = model
        self.runner = runner
        self.process_seconds = 0.0
        self.process_calls = 0
        types = [parse_type(p.py_type) for p in contract.signature.params]
        self.dict_args = [(i, t) for i, t in enumerate(types) if t.contains_dict]
        self.tuple_args = [(i, t) for i, t in enumerate(types) if t.needs_product_codec]
        self.checked_args = [(i, t) for i, t in enumerate(types)
                             if t.contains_dict or t.contains_record or t.needs_product_codec]
        self.output_type = parse_type(contract.signature.returns)
        self.wide_output = self.output_type.needs_product_codec
        self.checked_output = self.output_type.contains_dict or self.output_type.contains_record or self.wide_output
        key = sha({"c": contract.model_dump(mode="json"), "m": model.text if model else None,
                   "lib": toolchain.library_hash()})
        self.dir = build_root / f"oracle-{key}"
        self.dir.mkdir(parents=True, exist_ok=True)
        self.file = self.dir / "Oracle.lean"
        self.file.write_text(templates.oracle_program(contract, model), encoding="utf-8")

    def compile_check(self) -> toolchain.LeanRun:
        """Elaborate the oracle program (catches clause type errors) without running it."""
        return toolchain.check_file(self.file, runner=self.runner)

    def evaluate(self, cases: list[tuple[list[Any], Any, bool]], timeout: float = 90.0) -> list[OracleVerdict]:
        """cases: (args, python output or None, also-evaluate-model).

        Batches that exceed the timeout (a model loop that runs very long) are split until the
        slow cases are isolated; those get their clause verdicts without a model result.
        """
        if not self.checked_args and not self.checked_output:
            return self._evaluate_valid(cases, timeout)

        invalid: dict[int, OracleVerdict] = {}
        valid = []
        for index, (args, out, include_model) in enumerate(cases):
            try:
                for i, t in self.checked_args:
                    to_python(t, args[i])
                if out is not None and self.checked_output:
                    to_python(self.output_type, out)
            except (IndexError, TypeError, ValueError) as e:
                invalid[index] = OracleVerdict(args, False, error=str(e))
            else:
                valid.append((args, out, include_model))
        verdicts = iter(self._evaluate_valid(valid, timeout))
        return [invalid[i] if i in invalid else next(verdicts) for i in range(len(cases))]

    def _evaluate_valid(self, cases: list[tuple[list[Any], Any, bool]], timeout: float) -> list[OracleVerdict]:
        out: list[OracleVerdict] = []
        chunk = 3000
        for i in range(0, len(cases), chunk):
            out.extend(self._batch(cases[i:i + chunk], timeout))
        return out

    def _batch(self, cases, timeout) -> list[OracleVerdict]:
        lines = []
        for args, out, include_model in cases:
            if self.tuple_args:
                args = list(args)
                for i, t in self.tuple_args:
                    args[i] = to_lean_json(t, args[i])
            if self.wide_output and out is not None:
                out = to_lean_json(self.output_type, out)
            lines.append(json.dumps({"args": args, "out": out, "model": bool(include_model and self.model)}))
        started = time.perf_counter()
        run = toolchain.run_main(self.file, "\n".join(lines) + "\n", timeout=timeout, runner=self.runner)
        self.process_seconds += time.perf_counter() - started
        self.process_calls += 1
        if run.timed_out:
            if len(cases) == 1:
                a, o, m = cases[0]
                if m:
                    v = self._batch([(a, o, False)], timeout)[0]
                    v.model_error = "Timeout"
                    v.has_model = True
                    return [v]
                return [OracleVerdict(a, False, error="the contract took too long to evaluate")]
            mid = len(cases) // 2
            return self._batch(cases[:mid], timeout / 2 + 5) + self._batch(cases[mid:], timeout / 2 + 5)
        if not run.ok:
            raise OracleError("the Lean oracle failed:\n" + (run.stderr or run.stdout)[-4000:])
        outs = [ln for ln in run.stdout.splitlines() if ln.startswith("{")]
        if len(outs) != len(lines):
            raise OracleError(f"the Lean oracle returned {len(outs)} verdicts for {len(lines)} cases:\n"
                              + run.stdout[-2000:] + run.stderr[-2000:])
        verdicts = []
        post_ids = [c.id for c in self.contract.post]
        pre_ids = [c.id for c in self.contract.pre]
        for (args, _o, _m), ln in zip(cases, outs):
            j = json.loads(ln)
            if "error" in j:
                verdicts.append(OracleVerdict(args, False, error=j["error"]))
                continue
            model_ok = j.get("model_ok")
            if self.wide_output and model_ok is not None:
                model_ok = from_lean_json(self.output_type, model_ok)
            verdicts.append(OracleVerdict(
                args=args,
                in_domain=bool(j["pre"]),
                clauses={k: bool(j[k]) for k in post_ids if k in j},
                pre_clauses={k: bool(j[k]) for k in pre_ids if k in j},
                model_ok=model_ok,
                model_error=j.get("model_error"),
                has_model="model_ok" in j or "model_error" in j,
            ))
        return verdicts
