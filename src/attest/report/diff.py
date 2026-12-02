"""Semantic contract diff: what changed, and a concrete input whose verdict changed."""

from __future__ import annotations

import json
import random
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ..lean.oracle import Oracle
from ..pytypes import Domain, exhaustive, fit_domain, parse_type, random_cases, random_value, to_json
from ..records import Contract


@dataclass
class ContractDiff:
    added: list[str] = field(default_factory=list)
    removed: list[str] = field(default_factory=list)
    changed: list[str] = field(default_factory=list)
    formulas: list[dict[str, str]] = field(default_factory=list)
    domain_lost: list[Any] = field(default_factory=list)     # inputs the old contract accepted, the new one excludes
    domain_gained: list[Any] = field(default_factory=list)
    verdict_changes: list[dict] = field(default_factory=list)  # (args, output, old verdict, new verdict)


def diff(old: Contract, new: Contract, build_root: Path, outputs: dict[str, Any] | None = None,
         *, probe: bool = True) -> ContractDiff:
    d = ContractDiff()
    o = {c.id: (kind, c) for kind, group in (("precondition", old.pre), ("postcondition", old.post)) for c in group}
    n = {c.id: (kind, c) for kind, group in (("precondition", new.pre), ("postcondition", new.post)) for c in group}
    for cid in sorted(n.keys() - o.keys()):
        kind, clause = n[cid]
        d.added.append(f"{cid} · {kind} · {clause.english}")
        d.formulas.append({"id": cid, "before": "", "after": clause.lean})
    for cid in sorted(o.keys() - n.keys()):
        kind, clause = o[cid]
        d.removed.append(f"{cid} · {kind} · {clause.english}")
        d.formulas.append({"id": cid, "before": clause.lean, "after": ""})
    for cid in sorted(o.keys() & n.keys()):
        old_kind, before = o[cid]
        new_kind, after = n[cid]
        changed_formula = before.lean.strip() != after.lean.strip() or old_kind != new_kind
        if changed_formula or before.english.strip() != after.english.strip():
            d.changed.append(f"{cid} · {old_kind} {before.english} → {new_kind} {after.english}")
        if changed_formula:
            d.formulas.append({"id": cid, "before": before.lean, "after": after.lean})
    if not probe:
        return d
    types = [parse_type(p.py_type) for p in new.signature.params]
    ret = parse_type(new.signature.returns)
    inputs, _ = exhaustive(types, fit_domain(types, Domain(-3, 3, 3), 4000), cap=4000)
    inputs += random_cases(types, 300, seed=9, max_abs=100)
    outs = outputs or {}
    pairs = [(a, outs.get(json.dumps(a))) for a in inputs]
    for c in (old, new):
        for e in c.examples:
            for acc in e.accepted:
                pairs.append((e.args, acc))
    # Search a small independent sample even when no concrete Python outputs were supplied.
    rng = random.Random(17)
    sample = inputs if len(inputs) <= 300 else rng.sample(inputs, 300)
    for args in sample:
        pairs.extend((args, to_json(random_value(ret, rng, 3, max_abs=9))) for _ in range(4))
    pairs = list({json.dumps(pair): pair for pair in pairs}.values())
    vo = Oracle(old, None, build_root).evaluate([(a, out, False) for a, out in pairs])
    vn = Oracle(new, None, build_root).evaluate([(a, out, False) for a, out in pairs])
    for (a, out), x, y in zip(pairs, vo, vn):
        if x.error or y.error:
            continue
        if x.in_domain and not y.in_domain and a not in d.domain_lost:
            d.domain_lost.append(a)
        elif y.in_domain and not x.in_domain and a not in d.domain_gained:
            d.domain_gained.append(a)
        elif out is not None and x.in_domain and y.in_domain and bool(x.failed) != bool(y.failed):
            d.verdict_changes.append({"args": a, "output": out, "old": "rejects" if x.failed else "accepts",
                                      "new": "rejects" if y.failed else "accepts"})
    key = lambda a: len(json.dumps(a))
    d.domain_lost.sort(key=key)
    d.domain_gained.sort(key=key)
    d.verdict_changes.sort(key=lambda v: key(v["args"]))
    return d
