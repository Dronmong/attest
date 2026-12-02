"""The candidate ensemble and disagreement search (signal S1).

Several implementation-blind drafts are made with different framings. Their
clauses are compared by behaviour, not text: an acceptance matrix records which
draft accepts which (input, output) pair. The smallest input on which drafts
disagree about an output becomes a question, ranked by whether the answer would
change the verdict on the current implementation.
"""

from __future__ import annotations

import json
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from ..lean.oracle import Oracle
from ..pytypes import exhaustive, fit_domain, parse_type, random_cases
from ..pytypes import Domain
from ..records import Candidate, Contract, EvidenceBundle, OpenQuestion, Signature
from . import spec

FRAMINGS = [
    "",
    "Read the evidence as a careful tester would: list the edge cases first (empty inputs, duplicates, "
    "boundaries, negative numbers), decide what the evidence says about each, then write the contract.",
    "Read the evidence as the end user of this function would: what would surprise them? Write the contract "
    "that rules out surprising results, and ask about anything the evidence leaves open.",
    "Write the strongest contract the evidence justifies. Prefer clauses that pin down the result exactly "
    "where the evidence does, and ask where it does not.",
]


@dataclass
class Disagreement:
    args: list[Any]
    outputs: dict[str, list[int]]  # output json -> indices of drafts that accept it
    flips_current: bool


def draft_ensemble(bundle: EvidenceBundle, sig: Signature, cache_dir: Path, n: int, *, replay: bool) -> list[Contract]:
    framings = (FRAMINGS * ((n // len(FRAMINGS)) + 1))[:n]

    def one(k: int) -> Contract | None:
        try:
            c, _, _ = spec.draft_contract(bundle, sig, cache_dir, replay=replay, variant=framings[k])
            return c if not spec.check_draft(c) else None
        except Exception:
            return None
    with ThreadPoolExecutor(max_workers=n) as ex:
        drafts = [c for c in ex.map(one, range(n)) if c is not None]
    return drafts


def disagreements(drafts: list[Contract], build_root: Path, current: dict[str, Any] | None = None,
                  limit_inputs: int = 3000) -> list[Disagreement]:
    """Inputs (smallest first) where drafts disagree about whether an output is acceptable.

    Candidate outputs come from every draft's examples, from the current implementation (if any),
    and from the drafts' open-question candidates.
    """
    if len(drafts) < 2:
        return []
    types = [parse_type(p.py_type) for p in drafts[0].signature.params]
    d = fit_domain(types, Domain(-3, 3, 3), limit_inputs)
    inputs, _ = exhaustive(types, d, cap=limit_inputs)
    inputs += random_cases(types, 200, seed=5, max_abs=50)
    outputs_for: dict[str, set[str]] = {}

    def add(args, out):
        outputs_for.setdefault(json.dumps(args), set()).add(json.dumps(out))
    for c in drafts:
        for e in c.examples:
            for o in e.accepted:
                add(e.args, o)
        for q in c.open_questions:
            for cand in q.candidates:
                add(q.args, cand.output)
    if current:
        for k, v in current.items():
            outputs_for.setdefault(k, set()).add(json.dumps(v))
    # Only inputs with at least two distinct candidate outputs (or one output and several drafts) matter.
    pairs = [(json.loads(a), json.loads(o)) for a, outs in outputs_for.items() for o in outs]
    if not pairs:
        return []
    verdicts = []
    for c in drafts:
        oracle = Oracle(c, None, build_root)
        vs = oracle.evaluate([(a, o, False) for a, o in pairs])
        verdicts.append([(v.in_domain and not v.failed and not v.error) for v in vs])
    found: dict[str, Disagreement] = {}
    for i, (a, o) in enumerate(pairs):
        acc = [k for k in range(len(drafts)) if verdicts[k][i]]
        if 0 < len(acc) < len(drafts):
            key = json.dumps(a)
            dis = found.setdefault(key, Disagreement(a, {}, False))
            dis.outputs[json.dumps(o)] = acc
            if current and current.get(key) is not None and json.dumps(current[key]) == json.dumps(o):
                dis.flips_current = True
    ranked = sorted(found.values(), key=lambda x: (not x.flips_current, len(json.dumps(x.args))))
    return ranked


def to_questions(dis: list[Disagreement], drafts: list[Contract], max_questions: int = 2) -> list[OpenQuestion]:
    out = []
    for k, d in enumerate(dis[:max_questions]):
        cands = []
        for o_json, accepted_by in d.outputs.items():
            others = [i for i in range(len(drafts)) if i not in accepted_by]
            desc = (f"accepted by {len(accepted_by)} of {len(drafts)} independent drafts"
                    + (f"; rejected by draft {', '.join(str(i + 1) for i in others)}" if others else ""))
            cands.append(Candidate(output=json.loads(o_json), description=desc))
        out.append(OpenQuestion(
            id=f"ens{k + 1}",
            question="Independent readings of the evidence disagree about this input. Which result is correct?",
            args=d.args, candidates=cands,
            why_it_matters=("The answer changes the verdict on the current implementation." if d.flips_current
                            else "The drafts encode different requirements here.")))
    return out


def merge(drafts: list[Contract], questions: list[OpenQuestion]) -> Contract:
    """Use the first draft as the base contract; attach ensemble questions (deduplicated by input)."""
    base = drafts[0].model_copy(deep=True)
    seen = {json.dumps(q.args) for q in base.open_questions}
    for q in questions:
        if json.dumps(q.args) not in seen:
            base.open_questions.append(q)
            seen.add(json.dumps(q.args))
    base.drafted_by += f" + ensemble of {len(drafts)}"
    return base.finalize()
