"""Generate checked induction attempts for local list-accumulation loops."""

from __future__ import annotations

import ast
import re
from dataclasses import dataclass

from ..pysource import find_function
from ..pytypes import PyType
from ..records import Contract, LeanModel, Snapshot
from .gate import lean_ident
from .templates import Lemma, ProofAttempt, Sig


@dataclass(frozen=True)
class LoopProof:
    kind: str
    source: str
    lemmas: tuple[Lemma, ...]

    @property
    def normalizer(self) -> str:
        return self.lemmas[-1].name

    def attempt(self, contract: Contract, clause: str) -> ProofAttempt:
        definitions = ", ".join([clause, "pre", *(p.id for p in contract.pre)])
        simplify = f"simp_all [{definitions}, py_getitem]"
        if self.kind == "adjacent pairs":
            tactics = f"""unfold model
simp only [{self.normalizer}, List.nil_append]
first
  | ({simplify}; done)
  | (cases {self.source} with
    | nil => {simplify}
    | cons attestHead attestTail =>
      cases attestTail <;> {simplify}
      split <;> (try split) <;> {simplify} <;> omega)"""
        else:
            tactics = f"simp_all [model, {definitions}, {self.normalizer}] <;> (congr 2 <;> norm_cast)"
        return ProofAttempt(clause, tactics, list(self.lemmas))


def _empty_accumulator(stmt: ast.stmt, name: str) -> bool:
    match stmt:
        case ast.AnnAssign(target=ast.Name(id=target), value=ast.List(elts=[])):
            return target == name
        case ast.Assign(targets=[ast.Name(id=target)], value=ast.List(elts=[])):
            return target == name
    return False


def _append(stmt: ast.stmt, name: str) -> ast.expr | None:
    match stmt:
        case ast.Expr(value=ast.Call(func=ast.Attribute(value=ast.Name(id=target), attr="append"),
                                    args=[item], keywords=[])) if target == name:
            return item
    return None


def _adjacent(iterable: ast.expr, item: ast.expr, source: str, index: str) -> bool:
    match iterable, item:
        case (ast.Call(func=ast.Name(id="range"),
                       args=[ast.BinOp(left=ast.Call(func=ast.Name(id="len"), args=[ast.Name(id=s0)], keywords=[]),
                                       op=ast.Sub(), right=ast.Constant(value=1))], keywords=[]),
              ast.Tuple(elts=[ast.Subscript(value=ast.Name(id=s1), slice=ast.Name(id=i1)),
                              ast.Subscript(value=ast.Name(id=s2),
                                            slice=ast.BinOp(left=ast.Name(id=i2), op=ast.Add(),
                                                            right=ast.Constant(value=1)))])):
            return s0 == s1 == s2 == source and i1 == i2 == index
    return False


def plan_for(snapshot: Snapshot, model: LeanModel, contract: Contract) -> LoopProof | None:
    if model.provenance != "py2lean" or model.uses_named_errors or model.source_revision != snapshot.revision:
        return None
    compiled = re.findall(r"^def (loop_\d+) [^\n]+\n(.*?)\npartial_fixpoint$", model.text, re.MULTILINE | re.DOTALL)
    if len(compiled) != 1:
        return None
    sig = Sig.of(contract)
    if len(sig.types) != 1 or sig.types[0].kind != "list" or sig.ret.kind != "list":
        return None
    source = sig.py_names[0]
    statements = find_function(snapshot.source, snapshot.function).body
    match statements:
        case [*before, init, ast.For(target=ast.Name(id=element), iter=iterable, body=[step], orelse=[]),
              ast.Return(value=ast.Name(id=accumulator))]:
            if not _empty_accumulator(init, accumulator) or len({source, element, accumulator}) != 3:
                return None
        case _:
            return None
    if any(not (isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str)
                or isinstance(stmt, ast.If) and not stmt.orelse and all(isinstance(s, ast.Return) for s in stmt.body))
           for stmt in before):
        return None

    loop, body = compiled[0]
    reserved = {c.id for c in contract.pre + contract.post}
    stem = "attest_induct"
    while {stem + "_step", stem + "_root"} & reserved:
        stem += "x"
    if (value := _append(step, accumulator)) is not None and _adjacent(iterable, value, source, element):
        elem = sig.types[0].args[0]
        if sig.ret.args[0] == PyType("tuple", (elem, elem)):
            return _adjacent_proof(loop, sig, stem)

    if not isinstance(iterable, ast.Name) or iterable.id != source or "| .error" in body:
        return None
    condition = None
    predicate_expr = None
    if isinstance(step, ast.If) and len(step.body) == 1 and not step.orelse:
        predicate = re.search(r"^    if (.+) then \($", body, re.MULTILINE)
        if predicate is None:
            return None
        predicate_expr = step.test
        condition, step = predicate[1], step.body[0]
    item = _append(step, accumulator)
    if item is None:
        return None
    expressions = (item,) if predicate_expr is None else (item, predicate_expr)
    if any(isinstance(node, ast.Name) and node.id in (source, accumulator)
           for expr in expressions for node in ast.walk(expr)):
        return None
    name = re.escape(lean_ident(accumulator))
    append = re.findall(rf"^\s+let {name} : [^\n]+ := {name} \+\+ \[(.+)\]$", body, re.MULTILINE)
    if len(append) != 1 or lean_ident(element) in {"attestFixed", "attestRest", "attestAcc", "attestIH", "attestKeep"}:
        return None
    return _map_proof(loop, sig, stem, lean_ident(element), append[0], condition)


def _map_proof(loop: str, sig: Sig, stem: str, elem: str, value: str, predicate: str | None) -> LoopProof:
    name = stem + "_root"
    selected = f"(attestRest.filter (fun {elem} => decide ({predicate})))" if predicate is not None else "attestRest"
    statement = f"""∀ (attestFixed attestRest : {sig.types[0].lean()}) (attestAcc : {sig.ret.lean()}),
  {loop} attestFixed attestRest attestAcc =
    .ok (.inr (attestAcc ++ ({selected}.map (fun {elem} => {value}))))"""
    tactics = f"""intro attestFixed attestRest
induction attestRest with
| nil =>
  intro attestAcc
  rw [{loop}.eq_1]
  simp
| cons {elem} attestRest attestIH =>
  intro attestAcc
  rw [{loop}.eq_2]
  try dsimp only"""
    if predicate is None:
        tactics += "\n  rw [attestIH]\n  simp [List.append_assoc]"
    else:
        tactics += f"""
  by_cases attestKeep : {predicate}
  · rw [if_pos attestKeep, attestIH]
    simp_all [List.filter_cons, List.append_assoc]
  · rw [if_neg attestKeep, attestIH]
    simp_all [List.filter_cons]"""
    return LoopProof("list accumulation", sig.names[0], (Lemma(name, statement, tactics),))


def _adjacent_proof(loop: str, sig: Sig, stem: str) -> LoopProof:
    invariant = stem + "_step"
    statement = f"""∀ (ys pref : {sig.types[0].lean()}) (acc : {sig.ret.lean()}),
  {loop} (pref ++ ys) ((pref ++ ys).length - (1 : Int)) (pref.length : Int) acc =
    .ok (.inr (acc ++ ys.zip ys.tail))"""
    tactics = f"""intro ys
induction ys with
| nil =>
  intro pref acc
  rw [{loop}.eq_1]
  simp only [List.append_nil, List.tail_nil, List.zip_nil_left]
  split
  · omega
  · rfl
| cons a ys ih =>
  intro pref acc
  cases ys with
  | nil =>
    rw [{loop}.eq_1]
    simp only [List.length_append, List.length_cons, List.length_nil, Int.natCast_add, Int.natCast_zero, Int.natCast_one]
    split
    · omega
    · simp
  | cons b tail =>
    rw [{loop}.eq_1]
    have active : (pref.length : Int) < ((pref ++ a :: b :: tail).length : Int) - 1 := by
      simp only [List.length_append, List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
    rw [if_pos active]
    have get_a : py_getitem (pref ++ a :: b :: tail) (pref.length : Int) = .ok a := by
      rw [py_getitem_of_bounds _ _ (by omega) (by omega)]
      simp [List.getElem_append_right]
    have get_b : py_getitem (pref ++ a :: b :: tail) ((pref.length : Int) + 1) = .ok b := by
      rw [py_getitem_of_bounds _ _ (by omega) (by omega)]
      simp [List.getElem_append_right, Int.toNat_add]
    dsimp only
    rw [get_a, get_b]
    simpa [List.append_assoc, List.length_append, Int.natCast_add, List.zip_cons_cons] using
      ih (pref ++ [a]) (acc ++ [(a, b)])"""
    specialized = f"""∀ (xs : {sig.types[0].lean()}) (acc : {sig.ret.lean()}),
  {loop} xs ((xs.length : Int) - 1) 0 acc = .ok (.inr (acc ++ xs.zip xs.tail))"""
    root = f"intro xs acc\nsimpa only [List.nil_append, List.length_nil, Int.natCast_zero] using {invariant} xs [] acc"
    return LoopProof("adjacent pairs", sig.names[0], (Lemma(invariant, statement, tactics),
                                                       Lemma(stem + "_root", specialized, root)))
