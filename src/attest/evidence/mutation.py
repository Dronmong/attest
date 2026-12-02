"""Mutation testing for contract completeness (signal S3).

Small, plausible bugs are injected into the function. A mutant that changes the
output on some in-domain input while the contract still accepts the new output
"survives": either that output is genuinely acceptable (the contract allows several
outputs) or the contract is missing a requirement. Survivors are reported with the
distinguishing input so a person can decide; they make good intent questions.
"""

from __future__ import annotations

import ast
import copy
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .engine import Evidence, _key
from .pyrunner import PyRunner

CMP_SWAPS = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt, ast.Eq: ast.NotEq, ast.NotEq: ast.Eq}
BIN_SWAPS = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.FloorDiv: ast.Mult, ast.Mod: ast.FloorDiv}


@dataclass
class Mutant:
    id: str
    description: str
    line: int
    source: str


@dataclass
class Survivor:
    mutant: Mutant
    args: list[Any]
    original: Any
    mutated: Any


@dataclass
class MutationReport:
    total: int = 0
    killed: int = 0
    equivalent: int = 0  # no output change on any tested input
    inconclusive: int = 0
    rejected_by_clause: dict[str, int] = field(default_factory=dict)
    survivors: list[Survivor] = field(default_factory=list)

    @property
    def score(self) -> float:
        denom = self.killed + len(self.survivors)
        return self.killed / denom if denom else 1.0

    def as_dict(self) -> dict:
        return {"total": self.total, "killed": self.killed, "equivalent": self.equivalent,
                "inconclusive": self.inconclusive, "rejected_by_clause": self.rejected_by_clause,
                "survived": len(self.survivors), "score": round(self.score, 3),
                "survivors": [{"mutant": s.mutant.description, "line": s.mutant.line, "args": s.args,
                               "original": s.original, "mutated": s.mutated} for s in self.survivors]}


class _Collect(ast.NodeVisitor):
    def __init__(self):
        self.sites: list[tuple[str, ast.AST, Any]] = []

    def visit_Compare(self, n):
        for i, op in enumerate(n.ops):
            if type(op) in CMP_SWAPS:
                self.sites.append(("cmp", n, i))
        self.generic_visit(n)

    def visit_BinOp(self, n):
        if type(n.op) in BIN_SWAPS:
            self.sites.append(("bin", n, None))
        self.generic_visit(n)

    def visit_Constant(self, n):
        if isinstance(n.value, int) and not isinstance(n.value, bool):
            self.sites.append(("const+", n, None))
            self.sites.append(("const-", n, None))

    def visit_BoolOp(self, n):
        self.sites.append(("boolop", n, None))
        self.generic_visit(n)

    def visit_If(self, n):
        self.sites.append(("negate-if", n, None))
        self.generic_visit(n)


def mutants(source: str, function: str, limit: int = 40) -> list[Mutant]:
    tree = ast.parse(source)
    fn_index = next(i for i, n in enumerate(tree.body) if isinstance(n, ast.FunctionDef) and n.name == function)
    col = _Collect()
    fn = tree.body[fn_index]
    body = fn.body[1:] if ast.get_docstring(fn) else fn.body
    for stmt in body:
        col.visit(stmt)
    out: list[Mutant] = []
    for k, (kind, node, extra) in enumerate(col.sites):
        t2 = copy.deepcopy(tree)
        # locate the same node in the copy by walking in the same order
        nodes1 = list(ast.walk(tree.body[fn_index]))
        nodes2 = list(ast.walk(t2.body[fn_index]))
        n2 = nodes2[nodes1.index(node)]
        if kind == "cmp":
            old = type(n2.ops[extra]).__name__
            n2.ops[extra] = CMP_SWAPS[type(n2.ops[extra])]()
            desc = f"comparison {old} → {type(n2.ops[extra]).__name__}"
        elif kind == "bin":
            old = type(n2.op).__name__
            n2.op = BIN_SWAPS[type(n2.op)]()
            desc = f"operator {old} → {type(n2.op).__name__}"
        elif kind in ("const+", "const-"):
            d = 1 if kind == "const+" else -1
            desc = f"constant {n2.value} → {n2.value + d}"
            n2.value = n2.value + d
        elif kind == "boolop":
            old = type(n2.op).__name__
            n2.op = ast.Or() if isinstance(n2.op, ast.And) else ast.And()
            desc = f"{old.lower()} → {type(n2.op).__name__.lower()}"
        else:
            n2.test = ast.UnaryOp(op=ast.Not(), operand=n2.test)
            desc = "negated if-condition"
        try:
            src = ast.unparse(ast.fix_missing_locations(t2))
        except Exception:
            continue
        out.append(Mutant(id=f"m{k + 1}", description=desc, line=getattr(node, "lineno", 0), source=src))
        if len(out) >= limit:
            break
    return out


def run_mutation(ev: Evidence, source_path: Path, limit: int = 40, max_cases: int = 3000) -> MutationReport:
    """Use the in-domain cases already evaluated by `ev` as the test set."""
    base = [cr for cr in ev.cache.values() if cr.verdict.in_domain and cr.py.ok and not cr.verdict.error]
    base.sort(key=lambda cr: len(_key(cr.py.args)))
    base = base[:max_cases]
    cases = [cr.py.args for cr in base]
    rep = MutationReport()
    if not cases:
        return rep
    orig = {_key(cr.py.args): cr.py.out for cr in base}
    src = ev.snapshot.source if ev.snapshot is not None else source_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="attest-mutants-") as work:
        for m in mutants(src, ev.contract.function, limit):
            rep.total += 1
            f = Path(work) / f"{m.id}.py"
            f.write_text(m.source, encoding="utf-8")
            try:
                snap = ev.snapshot.model_copy(update={"source": m.source}) if ev.snapshot is not None else None
                with PyRunner(f, ev.contract.function, ev.types, timeout=1.0, return_type=ev.return_type, snapshot=snap) as r:
                    outs = r.run(cases)
            except RuntimeError:
                rep.inconclusive += 1
                continue
            changed = [o for o in outs if not o.ok or _key(o.out) != _key(orig[_key(o.args)])]
            if not changed:
                rep.equivalent += 1
                continue
            verdicts = ev.oracle.evaluate([(o.args, o.out, False) for o in changed if o.ok])
            rejected = {cid for v in verdicts if v.in_domain and not v.error for cid in v.failed}
            for cid in rejected:
                rep.rejected_by_clause[cid] = rep.rejected_by_clause.get(cid, 0) + 1
            if rejected or any(not o.ok for o in changed):
                rep.killed += 1
            elif any(v.error or not v.in_domain or len(v.clauses) != len(ev.contract.post) for v in verdicts):
                rep.inconclusive += 1
            else:
                first = min(changed, key=lambda o: len(_key(o.args)))
                rep.survivors.append(Survivor(m, first.args, orig[_key(first.args)], first.out))
    return rep
