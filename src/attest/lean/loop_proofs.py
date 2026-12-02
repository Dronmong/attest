"""Generate checked induction attempts for local list-accumulation loops."""

from __future__ import annotations

import ast
import re
from dataclasses import dataclass

from ..pysource import find_function
from ..pytypes import INT, PyType
from ..records import Contract, LeanModel, Snapshot
from . import pair_search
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


def _assignment(stmt: ast.stmt) -> tuple[str, ast.expr] | None:
    match stmt:
        case (ast.Assign(targets=[ast.Name(id=name)], value=value)
              | ast.AnnAssign(target=ast.Name(id=name), value=value)
              | ast.AugAssign(target=ast.Name(id=name), value=value)) if value is not None:
            return name, value
    return None


def _integer_seed(stmt: ast.stmt, name: str) -> bool:
    if isinstance(stmt, ast.AugAssign) or (assignment := _assignment(stmt)) is None or assignment[0] != name:
        return False
    value = assignment[1]
    if isinstance(value, ast.UnaryOp) and isinstance(value.op, (ast.UAdd, ast.USub)):
        value = value.operand
    return isinstance(value, ast.Constant) and type(value.value) is int


def _entry_guards(statements: list[ast.stmt]) -> bool:
    return all(isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str)
               or isinstance(stmt, ast.If) and not stmt.orelse and all(isinstance(s, ast.Return) for s in stmt.body)
               for stmt in statements)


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


def plan_for(snapshot: Snapshot, model: LeanModel, contract: Contract, *, stem: str = "attest_induct") -> LoopProof | None:
    if model.provenance != "py2lean" or model.uses_named_errors or model.source_revision != snapshot.revision:
        return None
    compiled = re.findall(r"^def (loop_\d+) [^\n]+\n(.*?)\npartial_fixpoint$", model.text, re.MULTILINE | re.DOTALL)
    if len(compiled) not in (1, 2):
        return None
    sig = Sig.of(contract)
    statements = find_function(snapshot.source, snapshot.function).body
    reserved = {c.id for c in contract.pre + contract.post}
    while any(f"{stem}_{part}" in reserved for part in ("step", "root", "pairs", "inner", "outer")):
        stem += "x"
    if len(compiled) == 2:
        if len(statements) < 2 or not _entry_guards(statements[:-2]):
            return None
        inner, outer = compiled[0][0], compiled[1][0]
        lemmas = pair_search.plan(statements[-2], statements[-1], (inner, outer), sig, stem)
        return LoopProof("pair search", sig.names[0], lemmas) if lemmas else None
    if len(sig.types) != 1 or sig.types[0].kind != "list":
        return None
    source = sig.py_names[0]
    loop, body = compiled[0]
    stateful = _scalar_plan(statements, loop, body, sig, stem)
    if stateful is not None:
        return stateful
    if sig.ret.kind != "list":
        return None
    match statements:
        case [*before, init, ast.For(target=ast.Name(id=element), iter=iterable, body=steps, orelse=[]),
              ast.Return(value=ast.Name(id=accumulator))]:
            if not _empty_accumulator(init, accumulator) or len({source, element, accumulator}) != 3:
                return None
        case _:
            return None
    if not _entry_guards(before):
        return None

    direct = isinstance(iterable, ast.Name) and iterable.id == source and "| .error" not in body
    if direct and sig.ret == sig.types[0] and _dedupe_steps(steps, element, accumulator):
        return _dedupe_proof(loop, sig, stem)
    if len(steps) != 1:
        return None
    step = steps[0]
    if (value := _append(step, accumulator)) is not None and _adjacent(iterable, value, source, element):
        elem = sig.types[0].args[0]
        if sig.ret.args[0] == PyType("tuple", (elem, elem)):
            return _adjacent_proof(loop, sig, stem)

    if not direct:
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


def _dedupe_steps(steps: list[ast.stmt], element: str, output: str) -> bool:
    match steps:
        case [ast.If(test=guard, body=[append], orelse=[])]:
            comparison = ast.NotIn
        case [ast.If(test=guard, body=[ast.Continue()], orelse=[]), append]:
            comparison = ast.In
        case _:
            return False
    item = _append(append, output)
    match guard:
        case ast.Compare(left=ast.Name(id=value), ops=[op], comparators=[ast.Name(id=seen)]):
            return (isinstance(item, ast.Name) and item.id == element and value == element
                    and seen == output and isinstance(op, comparison))
    return False


def _scalar_plan(statements: list[ast.stmt], loop: str, body: str, sig: Sig, stem: str) -> LoopProof | None:
    source = sig.py_names[0]
    match statements:
        case [*before, ast.For(target=ast.Name(id=element), iter=ast.Name(id=items), body=steps, orelse=[]),
              ast.Return(value=ast.Name(id=output))] if items == source and steps and before:
            pass
        case _:
            return None
    if "| .error" in body or (assignment := _assignment(steps[0])) is None:
        return None
    state, _ = assignment
    if len({source, state, element}) != 3:
        return None
    if len(steps) == 1 and output == state and sig.ret == INT and _integer_seed(before[-1], state):
        guards = before[:-1]
        emitted = ""
        extra_arg = ""
    elif len(steps) == 2 and sig.ret == PyType("list", (INT,)) and len(before) >= 2 and output not in {source, state, element}:
        init, seed = before[-2:]
        if _integer_seed(init, state):
            init, seed = seed, init
        appended = _append(steps[1], output)
        if not (_empty_accumulator(init, output) and _integer_seed(seed, state)
                and isinstance(appended, ast.Name) and appended.id == state):
            return None
        guards = before[:-2]
        target = re.escape(lean_ident(output))
        emitted = rf"    let {target} : List Int := {target} \+\+ \[{re.escape(lean_ident(state))}\]\n"
        extra_arg = f" {target}"
    else:
        return None
    if not _entry_guards(guards):
        return None

    # Use the compiler's actual expression and require the recursive branch to pass exactly the updated state.
    fixed, item, acc = map(lean_ident, (source, element, state))
    names = {fixed, item, acc}
    if len(names) != 3 or names & {"attestRest", "attestIH", "attestOut"}:
        return None
    branch = (rf"^  \| {re.escape(item)} :: (?P<tail>tl_\d+) =>\n"
              rf"    let {re.escape(acc)} : Int := (?P<update>.+)\n{emitted}"
              rf"    {loop} {re.escape(fixed)} (?P=tail) {re.escape(acc)}{extra_arg}$")
    match = re.search(branch, body, re.MULTILINE)
    if match is None:
        return None
    update = match["update"]
    if extra_arg:
        return _scan_proof(loop, sig, stem, item, acc, update)
    sum_update = sig.types[0].args[0] == INT and update in (f"({acc} + {item})", f"({item} + {acc})")
    return _fold_proof(loop, sig, stem, item, acc, update, integer_sum=sum_update)


def _fold_proof(loop: str, sig: Sig, stem: str, item: str, state: str, update: str,
                *, integer_sum: bool = False) -> LoopProof:
    name = stem + "_root"
    result = (f"{state} + attestRest.sum" if integer_sum else
              f"attestRest.foldl (fun {state} {item} => {update}) {state}")
    fixed = sig.names[0]
    statement = f"""∀ ({fixed} attestRest : {sig.types[0].lean()}) ({state} : {sig.ret.lean()}),
  {loop} {fixed} attestRest {state} = .ok (.inr ({result}))"""
    tactics = f"""intro {fixed} attestRest
induction attestRest with
| nil =>
  intro {state}
  rw [{loop}.eq_1]
  simp
| cons {item} attestRest attestIH =>
  intro {state}
  rw [{loop}.eq_2]
  try dsimp only
  rw [attestIH]"""
    tactics += " <;> simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]" if integer_sum else " <;> rfl"
    return LoopProof("fold", sig.names[0], (Lemma(name, statement, tactics),))


def _scan_proof(loop: str, sig: Sig, stem: str, item: str, state: str, update: str) -> LoopProof:
    name = stem + "_root"
    step = f"(fun {state} {item} => {update})"
    fixed = sig.names[0]
    statement = f"""∀ ({fixed} attestRest : {sig.types[0].lean()}) ({state} : Int) (attestOut : List Int),
  {loop} {fixed} attestRest {state} attestOut =
    .ok (.inr (attestRest.foldl {step} {state}, attestOut ++ (attestRest.scanl {step} {state}).tail))"""
    tactics = f"""intro {fixed} attestRest
induction attestRest with
| nil =>
  intro {state} attestOut
  rw [{loop}.eq_1]
  simp
| cons {item} attestRest attestIH =>
  intro {state} attestOut
  rw [{loop}.eq_2]
  try dsimp only
  rw [attestIH] <;> cases attestRest <;> simp [List.append_assoc]"""
    return LoopProof("scan", sig.names[0], (Lemma(name, statement, tactics),))


def _dedupe_proof(loop: str, sig: Sig, stem: str) -> LoopProof:
    name = stem + "_root"
    statement = f"""∀ (attestFixed attestRest attestOut : {sig.types[0].lean()}),
  {loop} attestFixed attestRest attestOut =
    .ok (.inr (attestRest.foldl (fun kept x => if kept.contains x then kept else kept ++ [x]) attestOut))"""
    tactics = f"""intro attestFixed attestRest
induction attestRest with
| nil =>
  intro attestOut
  rw [{loop}.eq_1]
  rfl
| cons attestItem attestRest attestIH =>
  intro attestOut
  rw [{loop}.eq_2]
  by_cases attestMember : attestItem ∈ attestOut
  · simpa [attestMember] using attestIH attestOut
  · simpa [attestMember] using attestIH (attestOut ++ [attestItem])"""
    return LoopProof("stable dedupe", sig.names[0], (Lemma(name, statement, tactics),))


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
