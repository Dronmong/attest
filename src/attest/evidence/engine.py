"""The evidence ladder below proof: named examples (L1), random tests (L2), exhaustive tests (L3),
plus the translation check that compares the Lean model with CPython."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from time import perf_counter
from typing import Any

from ..lean.oracle import Oracle, OracleVerdict
from ..pytypes import STRING_ALPHABET, Domain, PyType, exhaustive, fit_domain, parse_type, random_cases, shrink_candidates, show, to_python
from ..records import Contract, LeanModel, Snapshot, TestRun, TranslationCheck, Witness
from .pyrunner import PyOutcome, PyRunner


@dataclass
class EvidenceConfig:
    domain: Domain = field(default_factory=Domain)
    random_cases: int = 2000
    seed: int = 7
    exhaustive_cap: int = 40000
    timeout: float = 2.0
    max_witnesses: int = 3
    max_abs: int = 10**18  # largest random int (edge values up to 2**63 are included when allowed)
    check_determinacy: bool = False


def _key(args: list[Any]) -> str:
    import json
    return json.dumps(args, sort_keys=True)


@dataclass
class CaseResult:
    py: PyOutcome
    verdict: OracleVerdict


class Evidence:
    def __init__(self, contract: Contract, source_path: Path, model: LeanModel | None, build_root: Path,
                 cfg: EvidenceConfig | None = None, oracle_runner=None, *, snapshot: Snapshot | None = None):
        self.contract = contract
        self.cfg = cfg or EvidenceConfig()
        self.types: list[PyType] = [parse_type(p.py_type) for p in contract.signature.params]
        self.return_type = parse_type(contract.signature.returns)
        self.source_path = source_path
        self.snapshot = snapshot
        self.model = model
        self.oracle = Oracle(contract, model, build_root, runner=oracle_runner)
        self.cache: dict[str, CaseResult] = {}
        self.python_seconds = 0.0
        self.python_runs = 0
        self.first_witness_seconds: float | None = None
        self._run_started: float | None = None

    # -------------------------------------------------------------------- running

    def evaluate(self, cases: list[list[Any]]) -> list[CaseResult]:
        todo = []
        seen = set()
        for a in cases:
            k = _key(a)
            if k not in self.cache and k not in seen:
                seen.add(k)
                todo.append(a)
        if todo and (self.contract.pre or self.oracle.dict_args):
            # Check the precondition first: inputs outside the domain affect no verdict, and running them can
            # be pathological (e.g. a loop with step 0 never ends). They are recorded but never executed.
            pre = self.oracle.evaluate([(a, None, False) for a in todo])
            inside = []
            for a, v in zip(todo, pre):
                if v.in_domain or (v.error and not self.oracle.dict_args):
                    inside.append(a)
                else:
                    self.cache[_key(a)] = CaseResult(PyOutcome(a, message=v.error or "not run: outside the domain"), v)
            todo = inside
        if todo:
            started = perf_counter()
            with PyRunner(self.source_path, self.contract.function, self.types, timeout=self.cfg.timeout,
                          return_type=self.return_type, snapshot=self.snapshot) as r:
                outs = r.run(todo)
            self.python_seconds += perf_counter() - started
            self.python_runs += 1
            verdicts = self.oracle.evaluate([(o.args, o.out if o.ok else None, not o.timeout) for o in outs])
            for o, v in zip(outs, verdicts):
                if o.ok and v.in_domain and not v.error and len(v.clauses) != len(self.contract.post):
                    v.error = "the Python return value did not produce postcondition verdicts"
                self.cache[_key(o.args)] = CaseResult(o, v)
        return [self.cache[_key(a)] for a in cases]

    # -------------------------------------------------------------------- classification

    @staticmethod
    def failure_of(cr: CaseResult, accepted: list[Any] | None = None) -> list[str] | None:
        """None if the case passes (or is out of domain); otherwise the reasons it fails."""
        if cr.verdict.error:
            return [f"oracle error: {cr.verdict.error}"]
        if not cr.verdict.in_domain:
            return None
        if cr.py.timeout:
            return ["timeout"]
        if cr.py.raised:
            return [f"raised {cr.py.raised}"]
        reasons = list(cr.verdict.failed)
        if accepted is not None and accepted and cr.py.out not in accepted:
            reasons.append("example")
        return reasons or None

    def witness(self, cr: CaseResult, accepted: list[Any] | None = None) -> Witness:
        fails = self.failure_of(cr, accepted) or []
        expected = []
        for f in fails:
            if f == "example":
                expected.append("confirmed example: " + (" or ".join(show(a) for a in accepted)))
            elif f.startswith("raised") or f == "timeout":
                expected.append("a normal return for an in-domain input")
            elif not f.startswith("oracle"):
                expected.append(f"{f}: {self.contract.clause(f).english}")
        return Witness(args=cr.py.args, python_output=cr.py.out if cr.py.ok else None,
                       python_raised=cr.py.raised or ("Timeout" if cr.py.timeout else None),
                       failed_clauses=[f for f in fails if f != "example"] + (["example"] if "example" in fails else []),
                       expected="; ".join(expected))

    def shrink(self, cr: CaseResult) -> CaseResult:
        """Greedily shrink a failing case while it keeps failing the same way."""
        target = set(self.failure_of(cr) or [])
        best = cr
        for _ in range(25):
            cands = []
            for i, (t, v) in enumerate(zip(self.types, best.py.args)):
                for s in list(shrink_candidates(t, v))[:12]:
                    a = list(best.py.args)
                    a[i] = s
                    cands.append(a)
            if not cands:
                break
            res = self.evaluate(cands)
            nxt = next((r for r in res if set(self.failure_of(r) or []) & target), None)
            if nxt is None:
                break
            best = nxt
        return best

    # -------------------------------------------------------------------- the ladder

    def _summarise(self, level, name, domain, results: list[CaseResult], accepted_for=None) -> TestRun:
        tr = TestRun(level=level, name=name, domain=domain, cases=len(results), in_domain=0, out_of_domain=0,
                     passed=0, failed=0, raised=0, timeouts=0)
        failing = []
        for i, cr in enumerate(results):
            acc = accepted_for[i] if accepted_for else None
            if cr.verdict.error:
                tr.failed += 1
                failing.append((cr, acc))
                continue
            if not cr.verdict.in_domain:
                tr.out_of_domain += 1
                continue
            tr.in_domain += 1
            if cr.py.timeout:
                tr.timeouts += 1
            elif cr.py.raised:
                tr.raised += 1
            f = self.failure_of(cr, acc)
            if f:
                tr.failed += 1
                failing.append((cr, acc))
            else:
                tr.passed += 1
        # Smallest witnesses first, shrunk (named examples are reported exactly as written).
        failing.sort(key=lambda p: len(_key(p[0].py.args)))
        if self.first_witness_seconds is None and self._run_started is not None and any(
            not case.verdict.error and case.verdict.in_domain for case, _ in failing
        ):
            self.first_witness_seconds = perf_counter() - self._run_started
        seen: set[str] = set()
        for cr, acc in failing[: self.cfg.max_witnesses * 4]:
            if acc is None and level != "L1":
                cr = self.shrink(cr)
            if _key(cr.py.args) in seen:
                continue
            seen.add(_key(cr.py.args))
            tr.witnesses.append(self.witness(cr, acc))
            if len(tr.witnesses) >= self.cfg.max_witnesses:
                break
        return tr

    def run(self, extra_examples: list[tuple[list[Any], list[Any]]] = (), *,
            review_cases: list[list[Any]] | None = None) -> list[TestRun]:
        self._run_started = perf_counter()
        runs: list[TestRun] = []
        named = [(e.args, e.accepted) for e in self.contract.examples if not e.out_of_domain] + list(extra_examples)
        if named:
            res = self.evaluate([a for a, _ in named])
            runs.append(self._summarise("L1", "named examples", f"{len(named)} confirmed examples", res,
                                        [acc for _, acc in named]))
        if review_cases:
            for args in review_cases:
                if not isinstance(args, list) or len(args) != len(self.types):
                    raise ValueError(f"each review input needs {len(self.types)} positional arguments")
                for kind, arg in zip(self.types, args, strict=True):
                    to_python(kind, arg)
            res = self.evaluate(review_cases)
            runs.append(self._summarise("L1", "review inputs", f"{len(res)} reviewer-supplied inputs checked against the contract", res))
        rc = random_cases(self.types, self.cfg.random_cases, self.cfg.seed, self.cfg.max_abs)
        res = self.evaluate(rc)
        scope = f"{len(rc)} generated inputs, ints up to ±{min(self.cfg.max_abs, 10**6):,} plus edge values"
        if any(t.has_kind("str") for t in self.types):
            scope += f", strings over {STRING_ALPHABET!r} up to length 31"
        runs.append(self._summarise("L2", f"random (seed {self.cfg.seed})",
                                    scope, res))
        d = fit_domain(self.types, self.cfg.domain, self.cfg.exhaustive_cap)
        cases, complete = exhaustive(self.types, d, cap=self.cfg.exhaustive_cap)
        res = self.evaluate(cases)
        runs.append(self._summarise("L3" if complete else "L2",
                                    "exhaustive" if complete else "bounded enumeration (capped)",
                                    d.describe(self.types) + ("" if complete else f" (first {len(cases)} cases)"),
                                    res))
        return runs

    def translation_check(self) -> TranslationCheck | None:
        """Compare the Lean model with CPython on every case evaluated so far."""
        if self.model is None:
            return None
        agreed, mism, total = 0, [], 0
        for cr in self.cache.values():
            v = cr.verdict
            if not v.has_model or cr.py.timeout or v.model_error == "Timeout":
                continue
            total += 1
            if cr.py.raised:
                same = v.model_error == cr.py.raised
            else:
                same = v.model_error is None and v.model_ok == cr.py.out
            if same:
                agreed += 1
            elif len(mism) < 5:
                mism.append({"args": cr.py.args, "python": cr.py.out if not cr.py.raised else f"raises {cr.py.raised}",
                             "model": v.model_ok if v.model_error is None else f"raises {v.model_error}"})
        return TranslationCheck(model_revision=self.model.revision, provenance=self.model.provenance, cases=total,
                                agreed=agreed, mismatches=mism,
                                domain=f"{total} cases from the evidence runs above")
