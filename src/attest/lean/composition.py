"""Compile approved helper equations as lemmas about the caller's exact model."""

from __future__ import annotations

import re
from dataclasses import dataclass

from ..records import CheckedHelper, Contract, LeanModel, Snapshot
from ..pysource import signature_of
from ..pytypes import UnsupportedType
from ..translate.py2lean import translate_snapshot_with_components
from . import gate
from .loop_proofs import plan_for
from .templates import Lemma, ProofAttempt, Sig, check_clause


@dataclass
class Composition:
    lemmas: list[Lemma]
    equations: list[str]
    checked_helpers: list[CheckedHelper]

    def attempt(self, contract: Contract, clause: str) -> ProofAttempt:
        unfold = ", ".join(["model", "pre", clause, *(c.id for c in contract.pre), *self.equations])
        simplify = _simplify(unfold)
        tactics = simplify
        sig = Sig.of(contract)
        if len(sig.types) == 1 and sig.types[0].kind == "list":
            # Length guards and singleton clauses often simplify by exposing the first two constructors.
            split = _simplify(f"{unfold}, py_getitem", splits=2, after_split=f"{clause}, py_getitem")
            tactics = f"""first
  | ({simplify}; done)
  | cases {sig.names[0]} with
    | nil => {split}
    | cons attestHead attestTail => cases attestTail <;> {split}"""
        return ProofAttempt(clause, tactics, self.lemmas)


def plan(snapshot: Snapshot, model: LeanModel, caller: Contract,
         approved: dict[tuple[str, str], Contract] | None) -> Composition | None:
    if not approved or model.provenance != "py2lean" or model.source_revision != snapshot.revision:
        return None
    translated, components = translate_snapshot_with_components(snapshot, caller.signature)
    if translated != model.text:
        return None

    lemmas: list[Lemma] = []
    equations: list[str] = []
    checked_helpers: list[CheckedHelper] = []
    reserved = {clause.id for clause in caller.pre + caller.post}
    for index, (key, (path, function, text)) in enumerate(components.items(), 1):
        contract = approved.get((path, function))
        if key == snapshot.function or contract is None:
            continue
        selected = next(((clause, eq) for clause in contract.post if (eq := _equation(clause.lean))), None)
        if selected is None:
            continue
        clause, (rhs, canonical) = selected
        name = f"attest_callee_{index}"
        if name in reserved:
            continue
        try:
            sig = Sig.of(contract)
        except UnsupportedType:
            continue
        source = snapshot.module_source(path)
        if "result" in sig.names or sig != Sig.of(signature_of(source, function)):
            continue
        callee = f"fn_{key}"
        hypotheses = "".join(f"(({clause.lean.strip()}) : Bool) = true → " for clause in contract.pre)
        bindings = f"∀ {sig.binders()}, " if sig.names else ""
        statement = f"{bindings}{hypotheses}({callee} {sig.args()}) = .ok ({rhs})"

        loop = None
        if not model.uses_named_errors:
            helper = Snapshot(path=path, source=source, function=function).finalize()
            fragment = model.model_copy(update={"text": text, "source_revision": helper.revision})
            loop = plan_for(helper, fragment, contract, stem=f"attest_dep_{index}")
        support = loop.lemmas if loop else ()
        unfold = ", ".join([callee, *([loop.normalizer] if loop else []), *equations])
        # Check in Lean that parenthesizing the extracted right side preserved the reviewed expression.
        binder = f"fun result : {sig.ret.lean()} => "
        intro = f"intro {sig.args()}\n" if sig.names else ""
        tactics = (f"{intro}have attestEqShape : ({binder}({clause.lean.strip()} : Bool)) = "
                   f"({binder}({canonical} : Bool)) := by rfl\nclear attestEqShape\nintros\n"
                   + _simplify(unfold))
        lemma = Lemma(name, statement, tactics)
        # Unsuitable optional equations should not block the usual proof search.
        try:
            for condition in [*contract.pre, clause]:
                check_clause(condition)
            for item in (*support, lemma):
                item.check()
        except gate.GateError:
            continue
        lemmas.extend((*support, lemma))
        equations.append(name)
        checked_helpers.append(CheckedHelper(function=function, contract_revision=contract.revision, clause_id=clause.id,
                                             source=path if path != snapshot.entry else ""))
    return Composition(lemmas, equations, checked_helpers) if equations else None


def _simplify(unfold: str, *, splits: int = 1, after_split: str = "") -> str:
    branches = " <;> (try split)" * splits
    later = f"simp_all [{after_split}]" if after_split else "simp_all"
    return f"simp_all [{unfold}]{branches} <;> (try {later}) <;> omega"


def _equation(expression: str) -> tuple[str, str] | None:
    text = expression.strip()
    if "\n" in text or "--" in text or "/-" in text:
        return None
    for pattern, form in ((r"result\s*==\s*(.+)", "result == ({})"),
                          (r"decide\s*\(result\s*=(?!=)\s*(.+)\)", "decide (result = ({}))")):
        match = re.fullmatch(pattern, text)
        if match:
            return match[1], form.format(match[1])
    return None
