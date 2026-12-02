"""Evaluate the observed effect of a proposed rule using only intent-side evidence."""

from __future__ import annotations

import random
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from ..lean.gate import GateError
from ..lean.oracle import Oracle, OracleError
from ..pytypes import nearby_values, parse_type, to_python
from ..records import Clause, Contract, OpenQuestion
from .engine import _key


@dataclass(frozen=True)
class RuleWitness:
    args: list[Any]
    allowed: Any
    alternative: Any


@dataclass(frozen=True)
class RulePreview:
    checked_inputs: int = 0
    changed: RuleWitness | None = None  # a previously allowed alternative now fails
    open: RuleWitness | None = None  # both outputs still pass
    problem: str = ""


@dataclass(frozen=True)
class ExampleNarrowing:
    args: list[Any]
    before: list[Any]
    after: list[Any]
    source: str = "inferred"


def narrow_inferred_examples(contract: Contract, clause_id: str,
                             build_root: Path) -> tuple[Contract, list[ExampleNarrowing]]:
    """Prepare reviewable edits to generated examples, leaving confirmed examples intact."""
    draft = [(index, ex) for index, ex in enumerate(contract.examples)
             if ex.source in {"inferred", "brief", "docstring"} and not ex.out_of_domain and ex.accepted]
    if not draft:
        return contract, []
    rows = [(ex.args, out, False) for _, ex in draft for out in ex.accepted]
    try:
        verdicts = iter(Oracle(contract, None, build_root).evaluate(rows))
    except (GateError, OracleError, ValueError):
        return contract, []  # The draft validator reports the failure.
    ids = {c.id for c in contract.post}
    changes = {}
    for index, ex in draft:
        checks = [next(verdicts) for _ in ex.accepted]
        if any(v.error or not v.in_domain or v.clauses.keys() != ids
               or (v.failed and v.failed != [clause_id]) for v in checks):
            continue
        remaining = [out for out, v in zip(ex.accepted, checks) if not v.failed]
        if len(remaining) < len(ex.accepted):
            changes[index] = ExampleNarrowing(ex.args, ex.accepted, remaining, ex.source)
    examples = []
    for index, ex in enumerate(contract.examples):
        change = changes.get(index)
        if change is None:
            examples.append(ex)
        elif change.after:
            examples.append(ex.model_copy(update={"accepted": change.after}))
    return contract.model_copy(update={"examples": examples}).finalize(), list(changes.values())


def declined_outputs(q: OpenQuestion, accepted: list[Any]) -> list[Any]:
    keys = {_key(out) for out in accepted}
    return [c.output for c in q.candidates if _key(c.output) not in keys]


def preview_rule(contract: Contract, q: OpenQuestion, accepted: list[Any], clause: Clause,
                 build_root: Path) -> RulePreview:
    """Check the answer and compare the original and strengthened clauses on nearby cases."""
    rng = random.Random(13)
    rejected = declined_outputs(q, accepted)
    known = [*accepted, *rejected]
    try:
        types = [parse_type(p.py_type) for p in contract.signature.params]
        ret = parse_type(contract.signature.returns)
        for t, arg in zip(types, q.args, strict=True):
            to_python(t, arg)
        for out in known:
            to_python(ret, out)
        outputs = list({_key(out): out for out in [*known, *nearby_values(ret, accepted[0], rng)]}.values())
        fixed = {_key(ex.args) for ex in contract.examples} | {_key(q.args)}
        neighbors = {}
        for i, (t, arg) in enumerate(zip(types, q.args)):
            values = nearby_values(t, arg, rng)
            if t.kind == "int":
                values = iter([-arg, *values])
            for value in values:
                args = [*q.args[:i], value, *q.args[i + 1:]]
                neighbors[_key(args)] = args
        neighbors = [args for key, args in neighbors.items() if key not in fixed][:32]
        rows = [(q.args, out, False) for out in known]
        rows += [(args, out, False) for args in neighbors for out in outputs]
        trial = contract.model_copy(update={"post": [*contract.post, clause], "open_questions": []})
        verdicts = Oracle(trial.finalize(), None, build_root).evaluate(rows)
    except (GateError, OracleError, ValueError, TypeError, IndexError) as e:
        return RulePreview(problem=f"Could not evaluate the proposed rule. {str(e)[:250]}")

    ids = {c.id for c in trial.post}
    for i, v in enumerate(verdicts[:len(known)]):
        if v.error or not v.in_domain or v.clauses.keys() != ids:
            return RulePreview(problem="The rule could not be checked on the answered input.")
        if i < len(accepted) and v.failed:
            return RulePreview(problem=f"The resulting contract rejects the accepted output {known[i]!r}.")
        if i >= len(accepted) and v.clauses[clause.id]:
            return RulePreview(problem=f"The rule still permits the declined output {known[i]!r} at the answered input.")

    checked = 0
    changed = remains_open = None
    for i, args in enumerate(neighbors):
        start = len(known) + i * len(outputs)
        pairs = [(out, v) for out, v in zip(outputs, verdicts[start:start + len(outputs)])
                 if v.in_domain and not v.error and v.clauses.keys() == ids]
        if not pairs:
            continue
        checked += 1
        allowed = [out for out, v in pairs if not v.failed]
        removed = [out for out, v in pairs if v.failed == [clause.id]]
        if changed is None and allowed and removed:
            changed = RuleWitness(args, allowed[0], removed[0])
        if remains_open is None and len(allowed) >= 2:
            remains_open = RuleWitness(args, allowed[0], allowed[1])
    return RulePreview(checked, changed, remains_open)
