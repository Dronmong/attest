"""Empirical specification signals from the existing test cases and Lean oracle."""

from __future__ import annotations

import random
from collections import Counter

from ..pytypes import nearby_values, parse_type
from .engine import Evidence, _key


def behavior_gap(ev: Evidence) -> tuple[dict, list[dict]]:
    """Group observed failures and count the available evidence for each clause."""
    rows = [dict(id=clause.id, kind=kind, passed=0, failed=0)
            for kind, clauses in (("pre", ev.contract.pre), ("post", ev.contract.post))
            for clause in clauses]
    by_id = {row["id"]: row for row in rows}
    examples = {}
    for ex in ev.contract.examples:
        if not ex.out_of_domain and ex.accepted:
            examples.setdefault(_key(ex.args), []).append({_key(out) for out in ex.accepted})

    counts: Counter = Counter()
    clusters: dict[tuple, dict] = {}
    for input_key, case in ev.cache.items():
        py, verdict = case.py, case.verdict
        if not verdict.error:
            counts["in_domain" if verdict.in_domain else "out_of_domain"] += 1
            for cid, holds in verdict.pre_clauses.items():
                by_id[cid]["passed" if holds else "failed"] += 1
            if not verdict.in_domain:
                continue

        failed_clauses = []
        detail = ""
        if verdict.error:
            kind, detail = "oracle_error", verdict.error
        elif not py.ok:
            kind, detail = "execution_failure", py.raised or "Timeout"
        elif len(verdict.clauses) != len(ev.contract.post):
            kind, detail = "oracle_error", "missing postcondition verdict"
        else:
            failed_clauses = verdict.failed
            for cid, holds in verdict.clauses.items():
                by_id[cid]["passed" if holds else "failed"] += 1
            expected = examples.get(input_key, ())
            if any(_key(py.out) not in accepted for accepted in expected):
                failed_clauses.append("example")
            kind = "violation" if failed_clauses else "passed"

        counts[kind] += 1
        if kind == "passed":
            continue
        key = (kind, tuple(failed_clauses), detail)
        cluster = clusters.setdefault(key, dict(kind=kind, failed_clauses=failed_clauses, detail=detail, count=0,
                                                args=py.args, output=py.out if py.ok else None))
        cluster["count"] += 1
        if len(_key(py.args)) < len(_key(cluster["args"])):
            cluster.update(args=py.args, output=py.out if py.ok else None)

    gap = {k: counts[k] for k in ("in_domain", "out_of_domain", "passed", "violation", "execution_failure", "oracle_error")}
    gap.update(inputs=len(ev.cache), cluster_count=len(clusters),
               clusters=sorted(clusters.values(), key=lambda c: (-c["count"], len(_key(c["args"]))))[:8])
    return gap, rows


def determinacy(ev: Evidence, max_inputs: int = 80) -> dict:
    """Look for two outputs accepted by the complete postcondition on one input."""
    ret = parse_type(ev.contract.signature.returns)
    rng = random.Random(ev.cfg.seed)
    excluded = {_key(q.args) for q in ev.contract.open_questions}
    excluded.update(_key(ex.args) for ex in ev.contract.examples if len({_key(v) for v in ex.accepted}) > 1)
    eligible = [c.py for c in ev.cache.values() if c.py.ok and c.verdict.in_domain and not c.verdict.error
                and len(c.verdict.clauses) == len(ev.contract.post) and not c.verdict.failed]
    inputs = sorted((py for py in eligible if _key(py.args) not in excluded), key=lambda py: len(_key(py.args)))
    probes = []
    originals = {}
    for py in inputs[:max_inputs]:
        distinct = {_key(out): out for out in nearby_values(ret, py.out, rng)}
        distinct.pop(_key(py.out), None)
        probes.extend((py.args, out, False) for out in distinct.values())
        originals[_key(py.args)] = py.out

    checked_inputs = set()
    witnesses = {}
    checked = errors = 0
    for (args, out, _), verdict in zip(probes, ev.oracle.evaluate(probes)):
        if verdict.error or not verdict.in_domain or len(verdict.clauses) != len(ev.contract.post):
            errors += 1
            continue
        key = _key(args)
        checked_inputs.add(key)
        checked += 1
        if not verdict.failed:
            witnesses.setdefault(key, dict(args=args, observed=originals[key], alternative=out))
    return dict(inputs=len(checked_inputs), alternatives=checked, errors=errors,
                excluded_inputs=len(eligible) - len(inputs), ambiguous_inputs=len(witnesses),
                witnesses=list(witnesses.values())[:5])
