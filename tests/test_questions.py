"""Questions must be able to tell their readings apart (the round_div lesson from the vague evaluation)."""

from __future__ import annotations

import json
from pathlib import Path

import anyio

from attest.agents import session, spec
from attest.agents.spec import check_questions
from attest.evidence.rules import narrow_inferred_examples, preview_rule
from attest.pysource import signature_of
from attest.questions import Answer, ApprovalChoice, Asker
from attest.records import Candidate, Clause, Contract, Decision, Example, OpenQuestion
from attest.store import Store

SIG = signature_of("def round_div(num: int, den: int) -> int:\n    ...\n", "round_div")
HALF_UP = "decide (-den ≤ 2 * (num - result * den) ∧ 2 * (num - result * den) < den)"
AWAY = ("decide (2 * py_abs (num - result * den) < den ∨ (2 * py_abs (num - result * den) = den ∧ "
        "py_abs result * den > py_abs num))")


def contract(args):
    q = OpenQuestion(id="q1", question="Which way do halves round?", args=args, candidates=[
        Candidate(output=1 if args == [1, 2] else 0, description="half up", clause_lean=HALF_UP),
        Candidate(output=1 if args == [1, 2] else -1, description="away from zero", clause_lean=AWAY)])
    return Contract(function="round_div", signature=SIG, pre=[Clause(id="p1", english="den > 0", lean="decide (den > 0)")],
                    post=[Clause(id="c1", english="near", lean="decide (2 * py_abs (num - result * den) ≤ den)")],
                    open_questions=[q]).finalize()


def test_question_on_a_non_distinguishing_input_is_rejected():
    probs = check_questions(contract([1, 2]), Path(".attest/build/test-questions"))
    assert probs and "same output" in probs[0]


def test_question_on_a_distinguishing_input_passes():
    assert check_questions(contract([-1, 2]), Path(".attest/build/test-questions")) == []


def bucket_draft():
    sig = signature_of("def bucket(x: int, width: int) -> int:\n    ...\n", "bucket")
    q = OpenQuestion(id="q1", question="Where does zero go?", args=[0, 10], candidates=[
        Candidate(output=0, description="first bucket"), Candidate(output=1, description="second bucket")])
    return Contract(function="bucket", signature=sig, post=[], open_questions=[q], pre=[
        Clause(id="p1", english="positive width", lean="decide (width > 0)")]).finalize(), q


def test_rule_preview_reveals_one_sided_generalization(tmp_path):
    c, q = bucket_draft()
    partial = Clause(id="c1", english="Half-open buckets", lean="decide (x >= 0 → result = x / width)")
    preview = preview_rule(c, q, [0], partial, tmp_path)
    assert not preview.problem
    assert preview.changed and preview.changed.args == [1, 10]
    assert preview.changed.allowed == 0 and preview.changed.alternative == 1
    assert preview.open and preview.open.args == [-1, 10]
    assert (preview.open.allowed, preview.open.alternative) == (0, 1)


def test_rule_that_permits_a_declined_output_stays_an_example(tmp_path, monkeypatch):
    c, q = bucket_draft()
    ineffective = Clause(id="c1", english="Negative inputs go to negative buckets", lean="decide (x < 0 → result < 0)")
    monkeypatch.setattr(spec, "propose_rule", lambda *a, **kw: ineffective)

    class ExampleAsker(Asker):
        def answer(self, q, contract):
            return Answer([0])

        def approve_rule(self, contract, clause, preview, narrowed):
            raise AssertionError("A rule that still permits the declined output must never reach approval")

        def approve(self, contract):
            return ApprovalChoice(True)

    store = Store(tmp_path)
    events = []
    settled, approved = session.settle(store, "test", c, ExampleAsker(),
                                       lambda name, **data: events.append((name, data)), rule_context="test")
    assert approved and not settled.post and not settled.open_questions
    assert settled.examples[0].accepted == [0] and store.decisions("bucket")[0].scope == "example"
    assert any(name == "rule_rejected" and "declined output 1" in data["problems"][0] for name, data in events)


def test_pending_question_cannot_invalidate_an_unrelated_rule(tmp_path):
    c, q = bucket_draft()
    pending = OpenQuestion(id="ens1", question="Does this output work?", args=[-5, 2],
                           candidates=[Candidate(output=-3, description="one draft allows this")])
    c.open_questions.append(pending)
    rule = "decide (result = x / width)"

    class RuleAsker(Asker):
        def answer(self, q, contract):
            if q.id == "ens1":
                return Answer(None)
            return Answer([0], rule_english="Use floor division", rule_lean=rule)

        def approve_rule(self, contract, clause, preview, narrowed):
            return True

        def approve(self, contract):
            return ApprovalChoice(True)

    store = Store(tmp_path)
    settled, approved = session.settle(store, "test", c, RuleAsker(), lambda *a, **kw: None)
    assert approved and settled.post[0].lean == rule and settled.open_questions == [pending]
    assert store.decisions("bucket")[0].scope == "rule"


def test_rule_can_narrow_inferred_readings_and_preserves_evidence(tmp_path):
    c, _ = bucket_draft()
    c.post = [Clause(id="c1", english="Use floor division", lean="decide (result = x / width)")]
    c.examples = [Example(args=[-3, 2], accepted=[-1, -2]),
                  Example(args=[-3, 2], accepted=[-1, -2], source="test"),
                  Example(args=[-4, 2], accepted=[0, 1]),
                  Example(args=[-4, 2], accepted=[0])]
    updated, narrowed = narrow_inferred_examples(c, "c1", tmp_path)
    assert [x.after for x in narrowed] == [[-2], [], []]
    assert updated.examples[0].accepted == [-2] and updated.examples[1:] == c.examples[1:2]
    assert c.examples[0].accepted == [-1, -2]


def test_rule_review_shows_brief_conflicts_and_protects_saved_answers(tmp_path, monkeypatch):
    c, _ = bucket_draft()
    c.examples = [Example(args=[-3, 2], accepted=[-1, -2], source="brief"),
                  Example(args=[-6, 2], accepted=[-2], source="docstring")]
    rule = Clause(id="c1", english="Use floor division", lean="decide (result = x / width)")
    monkeypatch.setattr(spec, "propose_rule", lambda *a, **kw: rule)

    class Reviewer(Asker):
        def __init__(self, confirm):
            self.confirm = confirm
            self.changes = []

        def answer(self, q, contract):
            return Answer([0])

        def approve_rule(self, contract, clause, preview, narrowed):
            self.changes = [(e.source, e.before, e.after) for e in narrowed]
            return self.confirm

        def approve(self, contract):
            return ApprovalChoice(True)

    for confirm in (False, True):
        store = Store(tmp_path / str(confirm))
        reviewer = Reviewer(confirm)
        settled, approved = session.settle(store, "test", c, reviewer, lambda *a, **kw: None, rule_context="brief")
        assert reviewer.changes == [("brief", [-1, -2], [-2]), ("docstring", [-2], [])]
        assert approved and bool(settled.post) == confirm
        assert settled.examples[:-1] == ([c.examples[0].model_copy(update={"accepted": [-2]})] if confirm else c.examples)
        assert store.decisions("bucket")[0].scope == ("rule" if confirm else "example")

    store = Store(tmp_path / "existing")
    prior = Decision(id="prior", function="bucket", question="Where is -3?", args=[-3, 2], accepted=[-1],
                     scope="example", answered_by="developer", contract_revision=c.revision, run_id="old")
    store.save_decision(prior)
    reviewer = Reviewer(True)
    settled, _ = session.settle(store, "test", c, reviewer, lambda *a, **kw: None, rule_context="brief")
    assert not reviewer.changes and not settled.post and settled.examples[:-1] == c.examples
    assert {d.id for d in store.decisions("bucket")} >= {prior.id}


def test_mcp_requires_explicit_review_of_example_changes(tmp_path, monkeypatch):
    from attest import mcp_server

    c, q = bucket_draft()
    q.candidates[0].clause_lean = "decide (result = x / width)"
    c.examples = [Example(args=[-3, 2], accepted=[-1, -2], source="brief")]
    store = Store(tmp_path)
    monkeypatch.setattr(mcp_server, "_store", lambda _: store)
    artifact = mcp_server._draft_path(store, "bucket")
    artifact.parent.mkdir(parents=True)
    artifact.write_text(c.finalize().model_dump_json(), encoding="utf-8")
    server = mcp_server.build_server()
    request = dict(target=f"{tmp_path / 'bucket.py'}::bucket", question_id=q.id, accepted_json="[0]", scope="rule")

    async def call(**changes):
        response = await server.call_tool("attest_answer", {**request, **changes})
        assert not response.is_error, response
        return response.structured_content or json.loads(response.content[0].text)

    async def smoke():
        proposed = await call()
        assert proposed["status"] == "needs_developer" and not store.decisions("bucket")
        assert proposed["narrowed_examples"][0]["after"] == [-2]
        c.examples.append(Example(args=[-5, 2], accepted=[-3], source="user"))
        artifact.write_text(c.finalize().model_dump_json(), encoding="utf-8")
        fresh = await call(approve_example_changes=proposed["review_id"])
        assert fresh["status"] == "needs_developer" and fresh["review_id"] != proposed["review_id"]
        approved = await call(approve_example_changes=fresh["review_id"])
        assert approved["scope"] == "rule" and len(store.decisions("bucket")) == 1

    anyio.run(smoke)
