"""Trusted templates that assemble every Lean file Attest compiles.

Model-written text enters only through `gate.check`-ed slots.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from ..pytypes import PyType, parse_type
from ..records import Clause, Contract, LeanModel
from . import gate

HEADER = "import Attest\nopen Attest\n\nset_option linter.unusedVariables false\nset_option maxRecDepth 4000\n\n"

CLAUSE_ID = re.compile(r"^[a-z][a-z0-9_]{0,30}$")


@dataclass
class Sig:
    names: list[str]          # Lean identifiers
    py_names: list[str]
    types: list[PyType]
    ret: PyType

    @classmethod
    def of(cls, contract_or_sig) -> "Sig":
        sig = contract_or_sig.signature if isinstance(contract_or_sig, Contract) else contract_or_sig
        return cls(
            names=[gate.lean_ident(p.name) for p in sig.params],
            py_names=[p.name for p in sig.params],
            types=[parse_type(p.py_type) for p in sig.params],
            ret=parse_type(sig.returns),
        )

    def binders(self) -> str:
        return " ".join(f"({n} : {t.lean()})" for n, t in zip(self.names, self.types))

    def args(self) -> str:
        return " ".join(self.names)


def check_clause(c: Clause) -> None:
    if not CLAUSE_ID.match(c.id):
        raise gate.GateError(f"clause id `{c.id}` must match [a-z][a-z0-9_]*")
    if c.id in ("pre", "post", "model", "result") or c.id.endswith("_holds"):
        raise gate.GateError(f"clause id `{c.id}` is reserved")
    gate.check(c.lean, "expr")


def render_contract(contract: Contract) -> str:
    """`pre`, one Bool def per clause, and `post`. Raises GateError on bad clause text."""
    s = Sig.of(contract)
    out = [f"-- contract for {contract.function} (revision {contract.revision or 'draft'})"]
    for c in contract.pre:
        check_clause(c)
        out.append(f"/-- {c.english.replace('-/', '- /')} -/")
        out.append(f"def {c.id} {s.binders()} : Bool :=\n  {c.lean.strip()}")
    pre_body = " && ".join(f"{c.id} {s.args()}" for c in contract.pre) or "true"
    out.append(f"def pre {s.binders()} : Bool :=\n  {pre_body}")
    for c in contract.post:
        check_clause(c)
        out.append(f"/-- {c.english.replace('-/', '- /')} -/")
        out.append(f"def {c.id} {s.binders()} (result : {s.ret.lean()}) : Bool :=\n  {c.lean.strip()}")
    post_body = " && ".join(f"{c.id} {s.args()} result" for c in contract.post) or "true"
    out.append(f"def post {s.binders()} (result : {s.ret.lean()}) : Bool :=\n  {post_body}")
    return "\n\n".join(out) + "\n"


def contract_module(contract: Contract, model: LeanModel | None = None, extra: str = "") -> str:
    body = render_contract(contract)
    if model is not None:
        body += f"\n-- model of {model.function}: {model.provenance} {model.translator_version} (source {model.source_revision})\n"
        body += model.text.strip() + "\n"
    if extra:
        body += "\n" + extra.strip() + "\n"
    return HEADER + "namespace AttestTask\n\n" + body + "\nend AttestTask\n"


def refactor_file(domain: Contract, old: LeanModel, new: LeanModel, *, old_lemmas: tuple[Lemma, ...] = (),
                  new_lemmas: tuple[Lemma, ...] = ()) -> str:
    """A checked theorem comparing complete translated outcomes on the approved domain."""
    sig = Sig.of(domain)
    args = sig.args()
    pre = f"AttestRefactor.pre {args} = true"
    old_ns = "AttestOld.AttestTask"
    new_ns = "AttestNew.AttestTask"
    lhs = f"{old_ns}.model {args}"
    rhs = f"{new_ns}.model {args}"
    if old.uses_named_errors != new.uses_named_errors:
        if old.uses_named_errors:
            rhs = f"(({rhs}).mapError Attest.PyError.name)"
        else:
            lhs = f"(({lhs}).mapError Attest.PyError.name)"
    target = "AttestRefactor.same_behavior"
    bindings = sig.binders()
    quantifier = f"∀ {bindings}, " if bindings else ""
    helpers = [f"{ns}.{name}" for ns, model in ((old_ns, old), (new_ns, new))
               for name in re.findall(r"^def (attest[A-Z][a-zA-Z]+) ", model.text, flags=re.M)]
    unfold = ", ".join([f"{old_ns}.model", f"{new_ns}.model", "AttestRefactor.pre", *helpers,
                        *(f"AttestRefactor.{c.id}" for c in domain.pre)])
    models = []
    normalizers = []
    for ns, model, lemmas in ((old_ns, old, old_lemmas), (new_ns, new, new_lemmas)):
        for lemma in lemmas:
            lemma.check()
        extra = "\n\n".join(lemma.render() for lemma in lemmas)
        if lemmas:
            normalizers.append(f"{ns}.{lemmas[-1].name}")
            extra += "\n"
        models.append(f"namespace {ns}\n{model.text}\n{extra}end {ns}\n\n")
    normalize = ""
    if normalizers:
        rules = ", ".join([*normalizers, "List.nil_append"])
        normalize = (f"  | (unfold {old_ns}.model {new_ns}.model; simp only [{rules}] <;> "
                     f"simp_all [{unfold}]; done)\n")
    return (HEADER + "".join(models) +
            f"namespace AttestRefactor\n{render_contract(domain)}\n"
            f"theorem same_behavior {bindings} (hpre : {pre}) : {lhs} = {rhs} := by\n"
            f"  first\n  | rfl\n{normalize}  | (simp_all [{unfold}]; done)\n"
            f"  | (simp only [{unfold}] at *; split <;> (try split) <;> simp_all <;> omega)\n"
            f"  | (grind [{unfold}])\n"
            f"end AttestRefactor\n\n-- independent statement check\n"
            f"example : {quantifier}{pre} → {lhs} = {rhs} := {target}\n\n#print axioms {target}\n")


# --------------------------------------------------------------------------- oracle

def oracle_program(contract: Contract, model: LeanModel | None) -> str:
    """A Lean program that reads JSON cases on stdin and prints verdicts.

    Input line:  {"args": [...], "out": <json or null>, "model": true|false}
    Output line: {"pre": bool, "<clause>": bool, ..., "model_ok": <json>, "model_error": "IndexError"}
    """
    s = Sig.of(contract)
    decode = []
    for i, (n, t) in enumerate(zip(s.names, s.types)):
        decode.append(f"  let {n} ← fromJson? (α := {t.lean()}) (args.getD {i} Json.null)")
    clause_fields = "\n".join(
        f'      fields := fields ++ [("{c.id}", toJson ({c.id} {s.args()} result))]' for c in contract.post)
    pre_fields = "\n".join(
        f'  fields := fields ++ [("{c.id}", toJson ({c.id} {s.args()}))]' for c in contract.pre)
    model_part = ""
    if model is not None:
        error = "e" if model.uses_named_errors else "e.name"
        model_part = f"""
  if (j.getObjValD "model") == Json.bool true then
    match model {s.args()} with
    | .ok r => fields := fields ++ [("model_ok", toJson r)]
    | .error e => fields := fields ++ [("model_error", toJson {error})]"""
    program = f"""
open Lean in
def runCase (j : Json) : Except String Json := do
  let args ← j.getObjValAs? (Array Json) "args"
  if args.size != {len(s.names)} then throw "wrong number of arguments"
{chr(10).join(decode)}
  let mut fields : List (String × Json) := [("pre", toJson (pre {s.args()}))]
{pre_fields}
  match j.getObjVal? "out" with
  | .ok .null => pure ()
  | .ok out =>
      let result ← fromJson? (α := {s.ret.lean()}) out
{clause_fields if clause_fields else '      pure ()'}
  | .error _ => pure (){model_part}
  return Json.mkObj fields

open Lean in
partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if t.isEmpty then loop stdin stdout else
  let out := match Json.parse t >>= runCase with
    | .ok v => v
    | .error e => Json.mkObj [("error", toJson e)]
  stdout.putStrLn out.compress
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
"""
    # The oracle is ours: it is assembled from gated clause text and trusted code only.
    body = render_contract(contract)
    if model is not None:
        body += "\n" + model.text.strip() + "\n"
    return ("import Lean.Data.Json\n" + HEADER + "namespace AttestTask\n\n" + body + program
            + "\nend AttestTask\n\ndef main : IO Unit := AttestTask.main\n")


# --------------------------------------------------------------------------- proofs

@dataclass
class Lemma:
    name: str
    statement: str
    tactics: str

    def check(self) -> None:
        if not re.match(r"^[a-z][A-Za-z0-9_']{0,40}$", self.name):
            raise gate.GateError(f"lemma name `{self.name}` is not allowed")
        if self.name in ("pre", "post", "model") or self.name.endswith("_holds") or re.match(r"^[pc]\d+$", self.name):
            raise gate.GateError(f"lemma name `{self.name}` is reserved")
        gate.check(self.statement, "stmt")
        gate.check(self.tactics, "tactics")

    def render(self) -> str:
        return f"theorem {self.name} :\n{gate.indent(self.statement, 4)} := by\n{gate.indent(self.tactics, 2)}"


@dataclass
class Assumption:
    """An approved Phase 9 assumption: a named Prop passed to theorems as a hypothesis."""
    id: str
    statement: str

    def __post_init__(self) -> None:
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,60}", self.id):
            raise ValueError(f"invalid assumption identifier: {self.id!r}")


def theorem_statement(contract: Contract, clause: Clause, assumptions: list[Assumption] = (), *,
                      model: LeanModel | None = None) -> str:
    s = Sig.of(contract)
    hyps = " ".join(f"(h{a.id} : {a.id})" for a in assumptions)
    sat = "AttestTask.attestModelSat" if model is not None and model.uses_named_errors else "PyResult.sat"
    return (f"{hyps + ' ' if hyps else ''}{s.binders()} (hpre : pre {s.args()} = true) :\n"
            f"    {sat} (model {s.args()}) ({clause.id} {s.args()}) = true")


def theorem_type(contract: Contract, clause: Clause, assumptions: list[Assumption] = (), qualify: bool = False, *,
                 model: LeanModel | None = None) -> str:
    s = Sig.of(contract)
    q = "AttestTask." if qualify else ""
    hyps = "".join(f"{q}{a.id} → " for a in assumptions)
    binders = " ".join(f"({n} : {t.lean()})" for n, t in zip(s.names, s.types))
    sat = "AttestTask.attestModelSat" if model is not None and model.uses_named_errors else "PyResult.sat"
    return (f"{hyps}∀ {binders}, {q}pre {s.args()} = true → "
            f"{sat} ({q}model {s.args()}) ({q}{clause.id} {s.args()}) = true")


@dataclass
class ProofAttempt:
    clause_id: str
    tactics: str
    lemmas: list[Lemma] = field(default_factory=list)
    assumptions: list[Assumption] = field(default_factory=list)


def proof_file(contract: Contract, model: LeanModel, attempt: ProofAttempt,
               assumptions: list[Assumption] = (), with_check: bool = True) -> str:
    """A complete Lean file: frozen contract + model, gated lemmas and tactics, and the check."""
    clause = contract.clause(attempt.clause_id)
    assumptions = list(assumptions) or list(attempt.assumptions)
    for lm in attempt.lemmas:
        lm.check()
    gate.check(attempt.tactics, "tactics")
    parts = []
    for a in assumptions:
        gate.check(a.statement, "stmt")
        parts.append(f"/-- approved assumption {a.id} -/\ndef {a.id} : Prop :=\n{gate.indent(a.statement, 2)}")
    parts += [lm.render() for lm in attempt.lemmas]
    parts.append(f"theorem {clause.id}_holds {theorem_statement(contract, clause, assumptions, model=model)} := by\n"
                 f"{gate.indent(attempt.tactics, 2)}")
    text = contract_module(contract, model, extra="\n\n".join(parts))
    if with_check:
        text += (f"\n-- independent statement check (names fully qualified)\n"
                 f"example : {theorem_type(contract, clause, assumptions, qualify=True, model=model)} :=\n"
                 f"  AttestTask.{clause.id}_holds\n\n#print axioms AttestTask.{clause.id}_holds\n")
    return text


def discharged_proof_file(contract: Contract, model: LeanModel, attempt: ProofAttempt,
                          tactics: dict[str, str]) -> tuple[str, list[Assumption]]:
    """Apply checked assumption proofs to the existing conditional theorem."""
    clause = contract.clause(attempt.clause_id)
    remaining, premises, lemmas = [], [], []
    for assumption in attempt.assumptions:
        proof = tactics.get(assumption.id)
        if proof is None:
            remaining.append(assumption)
            premises.append(f"h{assumption.id}")
            continue
        gate.check(proof, "tactics")
        name = f"attestProved_{assumption.id}"
        lemmas.append(f"theorem {name} : {assumption.id} := by\n  unfold {assumption.id}\n{gate.indent(proof, 2)}")
        premises.append(name)
    s = Sig.of(contract)
    args = " ".join(p for p in [*premises, s.args(), "hpre"] if p)
    target = f"AttestTask.{clause.id}_discharged"
    text = proof_file(contract, model, attempt, with_check=False)
    text += ("\nnamespace AttestTask\n\n" + "\n\n".join(lemmas) + "\n\n"
             f"theorem {clause.id}_discharged {theorem_statement(contract, clause, remaining, model=model)} := by\n"
             f"  exact {clause.id}_holds {args}\n\nend AttestTask\n\n"
             f"-- independent statement check\nexample : {theorem_type(contract, clause, remaining, qualify=True, model=model)} :=\n"
             f"  {target}\n\n#print axioms {target}\n")
    return text, remaining
