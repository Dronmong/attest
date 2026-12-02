"""Intent questions: asking, answering (by a person or a simulated user), and recording decisions.

A decision is recorded at the scope the developer confirmed: an answer about one
input is an *example*; it becomes a *rule* (a contract clause) only when the
developer says so explicitly.
"""

from __future__ import annotations

import importlib.util
import json
import secrets
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Callable, TextIO

from .evidence.engine import _key
from .evidence.rules import ExampleNarrowing, RulePreview
from .pytypes import parse_type, show_args, to_json, to_python
from .records import Clause, Contract, Decision, Example, OpenQuestion


@dataclass
class Answer:
    accepted: list[Any] | None  # None = deferred
    scope: str = "example"      # "example" | "rule"
    rule_english: str = ""
    rule_lean: str = ""
    answered_by: str = "user"
    note: str = ""


@dataclass
class ApprovalChoice:
    approve: bool
    drop: list[str] = field(default_factory=list)
    approved_by: str = "user"


class Asker:
    """Interface: ask questions and approve contracts."""

    name = "user"

    def answer(self, q: OpenQuestion, contract: Contract) -> Answer:  # pragma: no cover
        raise NotImplementedError

    def approve(self, contract: Contract) -> ApprovalChoice:  # pragma: no cover
        raise NotImplementedError

    def approve_rule(self, contract: Contract, clause: Clause, preview: RulePreview,
                     narrowed: list[ExampleNarrowing]) -> bool:  # pragma: no cover
        return False


def _fmt(v: Any, t=None) -> str:
    from .report.terminal import _show
    return _show(v)


class ConsoleAsker(Asker):
    name = "user (terminal)"

    def __init__(self, auto_approve: bool = False):
        self.auto_approve = auto_approve

    def answer(self, q: OpenQuestion, contract: Contract) -> Answer:
        from rich.prompt import Prompt
        from .report.terminal import console
        types = [parse_type(p.py_type) for p in contract.signature.params]
        console.print()
        console.print(f"  [bold cyan]Question[/bold cyan] {q.question}")
        if q.why_it_matters:
            console.print(f"  [dim]{q.why_it_matters}[/dim]")
        console.print(f"  Input: [bold]{show_args(contract.function, q.args, types)}[/bold]")
        for i, c in enumerate(q.candidates, 1):
            console.print(f"   [{i}] returns {_fmt(c.output)}  [dim]{c.description}[/dim]")
        n = len(q.candidates)
        console.print(f"   [{n + 1}] any of these is acceptable")
        console.print(f"   [{n + 2}] something else (type the expected value as JSON)")
        console.print(f"   [{n + 3}] defer: decide later")
        choice = Prompt.ask("  Your answer", default="1")
        try:
            k = int(choice)
        except ValueError:
            k = -1
        if 1 <= k <= n:
            accepted = [q.candidates[k - 1].output]
            cand = q.candidates[k - 1]
        elif k == n + 1:
            accepted = [c.output for c in q.candidates]
            cand = None
        elif k == n + 2:
            accepted = [json.loads(Prompt.ask("  Expected value (JSON)"))]
            cand = None
        else:
            return Answer(None, answered_by=self.name)
        return Answer(accepted, rule_english=(cand.clause_english or cand.description) if cand else "",
                      rule_lean=cand.clause_lean if cand else "", answered_by=self.name)

    def approve_rule(self, contract: Contract, clause: Clause, preview: RulePreview,
                     narrowed: list[ExampleNarrowing]) -> bool:
        from rich.prompt import Confirm
        from .report.terminal import console
        console.print("  Proposed general rule", style="bold")
        console.print(f"  {clause.english}\n  {clause.lean}", markup=False)
        types = [parse_type(p.py_type) for p in contract.signature.params]
        if preview.changed:
            w = preview.changed
            call = show_args(contract.function, w.args, types)
            console.print(f"  With the rule, {call} can return {_fmt(w.allowed)} and cannot return "
                          f"{_fmt(w.alternative)}.", markup=False)
        if preview.open:
            w = preview.open
            call = show_args(contract.function, w.args, types)
            console.print(f"  Still open under the contract: {call} can return either {_fmt(w.allowed)} "
                          f"or {_fmt(w.alternative)}.", markup=False)
        if not preview.changed:
            console.print(f"  No change with a surviving output found on {preview.checked_inputs} nearby inputs.",
                          style="yellow")
        for ex in narrowed:
            call = show_args(contract.function, ex.args, types)
            change = (f"narrows from {_fmt(ex.before)} to {_fmt(ex.after)}" if ex.after else
                      f"would be removed (the rule excludes {_fmt(ex.before)})")
            console.print(f"  Draft example from {ex.source}: {call} {change}.", markup=False)
        prompt = "  Save the rule and these draft example changes?" if narrowed else "  Save this as a rule for future checks?"
        return Confirm.ask(prompt, default=False)

    def approve(self, contract: Contract) -> ApprovalChoice:
        if self.auto_approve:
            return ApprovalChoice(True, approved_by="user (--approve flag)")
        from rich.prompt import Prompt
        ans = Prompt.ask("  Approve this contract? [y]es / [n]o / drop clause ids (e.g. 'drop c3')", default="y")
        if ans.lower().startswith("y"):
            return ApprovalChoice(True, approved_by=self.name)
        if ans.lower().startswith("drop"):
            return ApprovalChoice(True, drop=ans.split()[1:], approved_by=self.name)
        return ApprovalChoice(False, approved_by=self.name)


class DialogueAsker(Asker):
    """JSON-lines intent prompts for an editor client, with one pending request at a time."""

    name = "developer (editor dialogue)"

    def __init__(self, reader: TextIO | None = None, writer: TextIO | None = None):
        self.reader = reader if reader is not None else sys.stdin
        self.writer = writer if writer is not None else sys.stdout
        self.sequence = 0

    def _ask(self, kind: str, **data: Any) -> dict:
        self.sequence += 1
        print(json.dumps({"kind": kind, "request": self.sequence, **data}), file=self.writer, flush=True)
        try:
            reply = json.loads(self.reader.readline())
        except (ValueError, OSError):
            return {}
        return reply if isinstance(reply, dict) and reply.get("request") == self.sequence else {}

    def answer(self, q: OpenQuestion, contract: Contract) -> Answer:
        response = self._ask("question", function=contract.function, question=q.model_dump(mode="json"))
        accepted = response.get("accepted")
        if not isinstance(accepted, list) or not accepted:
            return Answer(None, answered_by=self.name)
        try:
            t = parse_type(contract.signature.returns)
            for value in accepted:
                to_python(t, value)
        except (TypeError, ValueError):
            return Answer(None, answered_by=self.name)
        chosen = next((c for c in q.candidates if _key([c.output]) == _key(accepted)), None)
        return Answer(accepted, rule_english=(chosen.clause_english or chosen.description) if chosen else "",
                      rule_lean=chosen.clause_lean if chosen else "", answered_by=self.name)

    def approve_rule(self, contract: Contract, clause: Clause, preview: RulePreview,
                     narrowed: list[ExampleNarrowing]) -> bool:
        response = self._ask("rule", function=contract.function, clause=clause.model_dump(mode="json"),
                             preview=asdict(preview), narrowed=[asdict(example) for example in narrowed])
        return response.get("apply") is True

    def approve(self, contract: Contract) -> ApprovalChoice:
        response = self._ask("contract", contract=contract.model_dump(mode="json"))
        return ApprovalChoice(response.get("approve") is True, approved_by=self.name)


class SimulatedUser(Asker):
    """Answers from a reference implementation of the intended behaviour (for demos and evaluation).

    The intent file defines the function with the intended behaviour and may define
    `ATTEST_POLICY = {"scope": "rule" | "example"}`.
    """

    def __init__(self, intent_file: Path, function: str):
        spec = importlib.util.spec_from_file_location(f"attest_intent_{secrets.token_hex(4)}", intent_file)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        try:
            spec.loader.exec_module(mod)
        finally:
            sys.modules.pop(spec.name, None)
        self.module = mod
        self.fn: Callable = getattr(mod, function)
        self.policy = getattr(mod, "ATTEST_POLICY", {"scope": "rule"})
        self.name = f"simulated user ({intent_file.name})"

    def _intended(self, contract: Contract, args: list[Any]) -> Any:
        types = [parse_type(p.py_type) for p in contract.signature.params]
        def record(t, values):
            return getattr(self.module, t.name)(*values)

        return to_json(self.fn(*[to_python(t, a, record) for t, a in zip(types, args)]))

    def rule_agrees(self, contract: Contract, clause_lean: str, samples: int = 150) -> bool:
        """Like a careful reader: does the rule hold for the intended behaviour on other inputs too?"""
        from .lean.oracle import Oracle
        from .pytypes import random_cases
        types = [parse_type(p.py_type) for p in contract.signature.params]
        cases = random_cases(types, samples, seed=13, max_abs=20)
        probe = contract.model_copy(deep=True)
        probe.post = [Clause(id="rprobe", english="probe", lean=clause_lean)]
        probe.open_questions = []
        rows = []
        for a in cases:
            try:
                rows.append((a, self._intended(contract, a), False))
            except Exception:
                continue
        try:
            import tempfile
            vs = Oracle(probe.finalize(), None, Path(tempfile.gettempdir()) / "attest-simuser").evaluate(rows)
        except Exception:
            return False
        observed = [v for v in vs if v.in_domain and not v.error and "rprobe" in v.clauses]
        return bool(observed) and all(not v.failed for v in observed)

    def answer(self, q: OpenQuestion, contract: Contract) -> Answer:
        want = self._intended(contract, q.args)
        cand = next((c for c in q.candidates if _key(c.output) == _key(want)), None)
        if cand:
            return Answer([want], rule_english=cand.clause_english or cand.description,
                          rule_lean=cand.clause_lean, answered_by=self.name)
        return Answer([want], "example", answered_by=self.name, note="none of the offered outputs; gave the intended one")

    def approve_rule(self, contract: Contract, clause: Clause, preview: RulePreview,
                     narrowed: list[ExampleNarrowing]) -> bool:
        return self.policy.get("scope", "rule") == "rule" and self.rule_agrees(contract, clause.lean)

    def approve(self, contract: Contract) -> ApprovalChoice:
        return ApprovalChoice(True, approved_by=self.name)


def apply_answer(contract: Contract, q: OpenQuestion, a: Answer, run_id: str) -> tuple[Contract, Decision | None]:
    """Fold an answer into the contract and produce the decision record."""
    if a.accepted is None:
        return contract, None
    d = Decision(id=secrets.token_hex(3), function=contract.function, question=q.question, args=q.args,
                 accepted=a.accepted, scope=a.scope, rule_english=a.rule_english if a.scope == "rule" else "",
                 rule_lean=a.rule_lean if a.scope == "rule" else "",
                 answered_by=a.answered_by, contract_revision=contract.revision, run_id=run_id)
    c = contract.model_copy(deep=True)
    # The decision supersedes any draft example for the same input (drafts list every reading while undecided).
    c.examples = [e for e in c.examples if e.args != q.args or e.source in {"user", "decision", "test"}]
    c.examples.append(Example(args=q.args, accepted=a.accepted, scope=a.scope, source="user",
                              note=f"decision {d.id}: {q.question}"))
    if a.scope == "rule" and a.rule_lean:
        nid = f"c{len(c.post) + 1}"
        while any(x.id == nid for x in c.pre + c.post):
            nid = nid + "b"
        c.post.append(Clause(id=nid, english=a.rule_english or q.question, lean=a.rule_lean, source="user",
                             source_detail=f"decision {d.id}, answered by {a.answered_by}"))
    c.open_questions = [x for x in c.open_questions if x.id != q.id]
    return c.finalize(), d
