"""Normalize indexed searches that pair each position with a later position."""

from __future__ import annotations

import ast

from ..pytypes import BOOL, INT, PyType
from .templates import Lemma, Sig


def _range_loop(stmt: ast.stmt) -> tuple[str, list[ast.expr], ast.stmt] | None:
    match stmt:
        case ast.For(target=ast.Name(id=index), iter=ast.Call(func=ast.Name(id="range"), args=bounds, keywords=[]),
                     body=[step], orelse=[]):
            return index, bounds, step
    return None


def _length_of(expr: ast.expr, source: str) -> bool:
    match expr:
        case ast.Call(func=ast.Name(id="len"), args=[ast.Name(id=name)], keywords=[]):
            return name == source
    return False


def _literal(expr: ast.expr | None, value: int | bool) -> bool:
    return isinstance(expr, ast.Constant) and type(expr.value) is type(value) and expr.value == value


def _index_of(expr: ast.expr, source: str) -> str | None:
    match expr:
        case ast.Subscript(value=ast.Name(id=name), slice=ast.Name(id=index)) if name == source:
            return index
    return None


def plan(search: ast.stmt, final: ast.stmt, loops: tuple[str, str], sig: Sig, stem: str) -> tuple[Lemma, ...]:
    if sig.types != [PyType("list", (INT,)), INT] or sig.ret != BOOL:
        return ()
    if not isinstance(final, ast.Return) or not _literal(final.value, False):
        return ()
    source, target = sig.py_names
    outer = _range_loop(search)
    if outer is None:
        return ()
    first, outer_bounds, inner_body = outer
    if len(outer_bounds) == 2 and _literal(outer_bounds[0], 0):
        outer_bounds = outer_bounds[1:]
    if len(outer_bounds) != 1 or not _length_of(outer_bounds[0], source):
        return ()
    inner = _range_loop(inner_body)
    if inner is None:
        return ()
    second, inner_bounds, test = inner
    if len({first, second, source, target}) != 4 or len(inner_bounds) != 2 or not _length_of(inner_bounds[1], source):
        return ()
    match inner_bounds[0], test:
        case (ast.BinOp(left=ast.Name(id=index), op=ast.Add(), right=start),
              ast.If(test=ast.Compare(left=lhs, ops=[ast.Eq()], comparators=[rhs]),
                     body=[ast.Return(value=found)], orelse=[])):
            if index != first or not _literal(start, 1) or not _literal(found, True):
                return ()
        case _:
            return ()
    if isinstance(lhs, ast.Name) and lhs.id == target:
        lhs, rhs = rhs, lhs
    if not isinstance(rhs, ast.Name) or rhs.id != target or not isinstance(lhs, ast.BinOp):
        return ()
    op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(lhs.op))
    operands = (_index_of(lhs.left, source), _index_of(lhs.right, source))
    if op is None or operands not in ((first, second), (second, first)):
        return ()
    return _lemmas(*loops, stem, op, swapped=operands[0] == second)


def _lemmas(inner: str, outer: str, stem: str, op: str, *, swapped: bool) -> tuple[Lemma, ...]:
    head_tail, suffix, entry = f"{stem}_pairs", f"{stem}_outer", f"{stem}_root"
    tail_search = f"{stem}_inner"
    x_y = f"y {op} x" if swapped else f"x {op} y"
    a_y = f"y {op} a" if swapped else f"a {op} y"

    def pairs(items: str) -> str:
        return f"({items}.zipIdx.flatMap (fun (x, i) => ({items}.drop (i + 1)).map (fun y => {x_y})))"

    return (
        Lemma(head_tail, f"""∀ (a : Int) (ys : List Int),
  {pairs('(a :: ys)')} = ys.map (fun y => {a_y}) ++ {pairs('ys')}""", """intro a ys
simp only [List.zipIdx_cons, List.flatMap_cons, List.drop_succ_cons, List.drop_zero]
rw [List.zipIdx_succ, List.flatMap_map]"""),
        Lemma(tail_search, f"""∀ (ys pref : List Int) (target i x : Int),
  py_getitem (pref ++ ys) i = .ok x →
  {inner} (pref ++ ys) target i ((pref ++ ys).length : Int) (pref.length : Int) =
    if (ys.map (fun y => {x_y})).contains target then .ok (.inl true) else .ok (.inr ())""", f"""intro ys
induction ys with
| nil =>
  intro pref target i x hLeft
  rw [{inner}.eq_1]
  simp
| cons y ys ih =>
  intro pref target i x hLeft
  have active : (pref.length : Int) < ((pref ++ y :: ys).length : Int) := by simp <;> omega
  have getRight : py_getitem (pref ++ y :: ys) (pref.length : Int) = .ok y := by
    rw [py_getitem_of_bounds _ _ (by omega) active]
    simp [List.getElem_append_right]
  rw [{inner}.eq_1, if_pos active]
  dsimp only
  rw [hLeft, getRight]
  by_cases found : {x_y} = target
  · simp [found]
  · have recur := ih (pref ++ [y]) target i x (by simpa [List.append_assoc] using hLeft)
    simpa [found, Ne.symm found, List.append_assoc, List.length_append] using recur"""),
        Lemma(suffix, f"""∀ (ys pref : List Int) (target : Int),
  {outer} (pref ++ ys) target ((pref ++ ys).length : Int) (pref.length : Int) =
    if {pairs('ys')}.contains target then .ok (.inl true) else .ok (.inr ())""", f"""intro ys
induction ys with
| nil =>
  intro pref target
  rw [{outer}.eq_1]
  simp
| cons a ys ih =>
  intro pref target
  have active : (pref.length : Int) < ((pref ++ a :: ys).length : Int) := by simp <;> omega
  have getLeft : py_getitem (pref ++ a :: ys) (pref.length : Int) = .ok a := by
    rw [py_getitem_of_bounds _ _ (by omega) active]
    simp [List.getElem_append_right]
  have inner := {tail_search} ys (pref ++ [a]) target (pref.length : Int) a
    (by simpa [List.append_assoc] using getLeft)
  have advance : ((pref ++ [a]).length : Int) = (pref.length : Int) + 1 := by simp
  rw [{outer}.eq_1, if_pos active]
  dsimp only
  simp only [List.append_assoc, List.singleton_append, advance] at inner
  rw [inner, {head_tail}, List.contains_append]
  by_cases found : (ys.map (fun y => {a_y})).contains target = true
  · rw [if_pos found, found] <;> rfl
  · rw [if_neg found, Bool.eq_false_iff.mpr found]
    simpa only [Bool.false_or, List.append_assoc, List.singleton_append, advance] using ih (pref ++ [a]) target"""),
        Lemma(entry, f"""∀ (xs : List Int) (target : Int),
  ((match {outer} xs target (xs.length : Int) 0 with
  | .error err => .error err
  | .ok (.inl r) => .ok r
  | .ok (.inr ()) => .ok false) : Except PyError Bool) = .ok ({pairs('xs')}.contains target)""", f"""intro xs target
have normalized := {suffix} xs [] target
simp only [List.nil_append, List.length_nil, Int.natCast_zero] at normalized
rw [normalized]
by_cases found : {pairs('xs')}.contains target = true
· rw [if_pos found, found]
· rw [if_neg found, Bool.eq_false_iff.mpr found]"""),
    )
