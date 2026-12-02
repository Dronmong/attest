"""The implementation-blind specification agent.

It sees only an EvidenceBundle. Its single tool, `lean_compile`, renders a draft
through the trusted templates and the syntax gate, elaborates it in a scratch
directory outside the repository, and runs consistency and non-vacuity checks.
The same-session evaluation explicitly supplies the coding history and candidate.
"""

from __future__ import annotations

import json
import random
import tempfile
from pathlib import Path
from typing import Any

from ..lean import gate, templates, toolchain
from ..lean.oracle import Oracle, OracleError
from ..pytypes import parse_type, random_cases, random_value, to_json
from ..records import Candidate, Clause, Contract, EvidenceBundle, Example, OpenQuestion, Signature
from .llm import Conversation, Session, ToolDef, ToolError, run_session

def spec_build_root() -> Path:
    """Never inside a repository; inside the sandbox work area when isolation is on."""
    from .. import sandbox
    if sandbox.enabled() and sandbox.prepare():
        return sandbox.work_root() / "spec"
    return Path(tempfile.gettempdir()) / "attest-spec-builds"

CLAUSE_SCHEMA = {
    "type": "object",
    "properties": {
        "id": {"type": "string", "description": "short id: c1, c2, ... for postconditions; p1, p2, ... for preconditions"},
        "english": {"type": "string", "description": "one plain-English sentence a non-expert can check"},
        "lean": {"type": "string", "description": "a Lean Bool expression over the parameters (and `result` for postconditions)"},
        "source": {"type": "string", "enum": ["brief", "docstring", "test", "decision", "inferred"]},
        "source_detail": {"type": "string", "description": "the words in the evidence this clause comes from"},
    },
    "required": ["id", "english", "lean", "source", "source_detail"],
    "additionalProperties": False,
}

DRAFT_SCHEMA = {
    "type": "object",
    "properties": {
        "preconditions": {"type": "array", "items": CLAUSE_SCHEMA},
        "postconditions": {"type": "array", "items": CLAUSE_SCHEMA},
        "examples": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "args_json": {"type": "string", "description": "JSON array of argument values"},
                "accepted_json": {"type": "string", "description": "JSON array of every acceptable return value ([] if out of domain)"},
                "out_of_domain": {"type": "boolean"},
                "source": {"type": "string", "enum": ["brief", "docstring", "test", "decision", "inferred"]},
            },
            "required": ["args_json", "accepted_json", "out_of_domain", "source"],
            "additionalProperties": False}},
        "assumptions": {"type": "array", "items": {"type": "string"}},
        "open_questions": {"type": "array", "items": {
            "type": "object",
            "properties": {
                "id": {"type": "string"},
                "question": {"type": "string", "description": "a concrete question for the developer"},
                "args_json": {"type": "string", "description": "JSON array: the smallest input where the answer matters"},
                "candidates": {"type": "array", "items": {
                    "type": "object",
                    "properties": {
                        "output_json": {"type": "string", "description": "JSON of the return value under this reading"},
                        "description": {"type": "string"},
                        "clause_lean": {"type": "string", "description": "a Lean Bool postcondition that holds exactly under this reading (may be empty)"},
                        "clause_english": {"type": "string"},
                    },
                    "required": ["output_json", "description", "clause_lean", "clause_english"],
                    "additionalProperties": False}},
                "why_it_matters": {"type": "string"},
            },
            "required": ["id", "question", "args_json", "candidates", "why_it_matters"],
            "additionalProperties": False}},
    },
    "required": ["preconditions", "postconditions", "examples", "assumptions", "open_questions"],
    "additionalProperties": False,
}


def vocabulary_text() -> str:
    lean = toolchain.lean_project() / "Attest"
    v = (lean / "Vocab.lean").read_text(encoding="utf-8")
    p = (lean / "PyPrelude.lean").read_text(encoding="utf-8")
    return v.split("namespace Attest", 1)[1].rsplit("end Attest", 1)[0].strip() + "\n\n-- from PyPrelude\n" + \
        "\n".join(l for l in p.splitlines() if l.startswith(("def py_abs", "def py_len", "/-- Python `abs`", "/-- Python `len`")))


SYSTEM = """You are the specification agent of Attest, a tool that checks whether Python code does what its author meant.

Your job: turn the developer's intent into a formal contract for one Python function. You never see the implementation. That is deliberate: a contract derived from code describes its bugs. Work only from the evidence you are given.

A contract is a list of clauses. Each clause is a Lean 4 expression of type Bool:
* preconditions (ids p1, p2, ...) mention only the parameters, and describe the inputs the function is meant to handle;
* postconditions (ids c1, c2, ...) mention the parameters and `result`, the return value.
The same text is used to test the real Python and to state the theorem Lean proves, so every clause must be executable:
* write Bool expressions; a decidable proposition may be wrapped in `decide (...)`;
* quantify only over finite things, e.g. `xs.all (fun v => ...)`, `(List.range n).all (fun i => ...)`;
* Python ints are Lean `Int`, lists are `List`, tuples are products (`p.1`, `p.2`); use `(xs.length : Int)` for len;
* use the vocabulary below where it fits: contracts written with it are shorter, clearer and easier to prove;
* no `by`, no commands, no `#`-directives, no `sorry`; just expressions.

Write clauses that are:
* faithful: each traces to words in the evidence (say which in source_detail); mark guesses as source "inferred";
* strong: together they should pin down the behaviour the developer asked for (a clause that accepts any result is useless);
* separate: one idea per clause, so failures point to one requirement;
* honest about the domain: put real input requirements in preconditions, never to dodge a hard case.

Give 3-6 small examples with every acceptable output.

When the evidence leaves a behaviour undecided and the choice changes what correct code must return, do not pick silently. Add an open question with the smallest input where the readings differ, one candidate per reading (with the output and, if you can, a clause that holds exactly under that reading), and leave the undecided behaviour out of your clauses. Only ask about material choices; never ask about things the evidence already settles.

Before answering, call lean_compile with your draft and fix every problem it reports. Your final answer is the draft that compiled.

Vocabulary (namespace Attest, already open):
```lean
{vocab}
```"""


def render_bundle(b: EvidenceBundle) -> str:
    parts = [f"## Task brief\n{b.brief.strip()}", f"## Signature\n```python\n{b.signature}\n```"]
    if "dict[" in b.signature.lower():
        parts.append("Python dictionaries are Lean lists of key-value pairs in insertion order. In JSON, use "
                     "arrays of `[key, value]` pairs with unique keys. Dictionary equality in Python ignores order.")
    if b.docstring:
        parts.append(f"## Docstring\n{b.docstring.strip()}")
    if b.tests:
        parts.append("## Existing tests (written by the developer)\n" + "\n\n".join(f"```python\n{t}\n```" for t in b.tests))
    if b.decisions:
        parts.append("## Decisions the developer already made\n" + "\n".join(f"- {d}" for d in b.decisions))
    if b.confirmed_requirements:
        parts.append("## Requirements the developer confirmed\n" + "\n".join(f"- {d}" for d in b.confirmed_requirements))
    if b.approved_examples:
        parts.append("## Approved contracts for other functions\nUse these as examples of Lean contract style. "
                     "Ground this task's requirements in its own evidence.\n\n" + "\n\n".join(b.approved_examples))
    parts.append("Draft the contract. Call lean_compile, fix what it reports, then answer with the final draft.")
    return "\n\n".join(parts)


def draft_to_contract(d: dict, sig: Signature, drafted_by: str) -> Contract:
    def clauses(items):
        return [Clause(id=c["id"].strip(), english=c["english"].strip(), lean=c["lean"].strip(),
                       source=c.get("source", "inferred"), source_detail=c.get("source_detail", "")) for c in items]

    def load(s, what):
        try:
            return json.loads(s)
        except json.JSONDecodeError as e:
            raise ToolError(f"{what} is not valid JSON: {s!r} ({e})")

    ex = [Example(args=load(e["args_json"], "args_json"), accepted=load(e["accepted_json"], "accepted_json"),
                  out_of_domain=bool(e.get("out_of_domain")), source=e.get("source", "inferred"))
          for e in d.get("examples", [])]
    qs = []
    for q in d.get("open_questions", []):
        cands = [Candidate(output=load(c["output_json"], "output_json"), description=c["description"],
                           clause_lean=c.get("clause_lean", ""), clause_english=c.get("clause_english", ""))
                 for c in q.get("candidates", [])]
        qs.append(OpenQuestion(id=q["id"], question=q["question"], args=load(q["args_json"], "args_json"),
                               candidates=cands, why_it_matters=q.get("why_it_matters", "")))
    return Contract(function=sig.function, signature=sig, pre=clauses(d.get("preconditions", [])),
                    post=clauses(d.get("postconditions", [])), examples=ex, assumptions=d.get("assumptions", []),
                    open_questions=qs, drafted_by=drafted_by).finalize()


def check_draft(c: Contract, build_root: Path | None = None, sample: int = 300) -> list[str]:
    """Problems with a draft: gate, Lean errors, inconsistent examples, vacuity. Empty list = OK."""
    problems: list[str] = []
    try:
        types = [parse_type(p.py_type) for p in c.signature.params]
        ret = parse_type(c.signature.returns)
    except Exception as e:
        return [f"unsupported type: {e}"]
    if not c.post:
        return ["the contract has no postconditions"]
    ids = [x.id for x in c.pre + c.post]
    if len(set(ids)) != len(ids):
        problems.append("clause ids must be unique")
    try:
        for cl in c.pre + c.post:
            templates.check_clause(cl)
    except gate.GateError as e:
        return problems + [f"rejected by the syntax gate: {e}"]
    for cl in c.pre:
        if "result" in cl.lean.replace("results", ""):
            problems.append(f"{cl.id}: a precondition cannot mention `result`")
    build_root = build_root or spec_build_root()
    build_root.mkdir(parents=True, exist_ok=True)
    try:
        oracle = Oracle(c, None, build_root)
        run = oracle.compile_check()
    except gate.GateError as e:
        return problems + [f"rejected by the syntax gate: {e}"]
    if not run.ok:
        return problems + ["Lean reported errors (line numbers refer to the generated file):\n" + run.error_text(4000)
                           + "\n\nGenerated contract section:\n" + templates.render_contract(c)]
    # Consistency of examples with clauses.
    cases = []
    for e in c.examples:
        if e.out_of_domain or not e.accepted:
            cases.append((e.args, None, False, e))
        else:
            for out in e.accepted:
                cases.append((e.args, out, False, e))
    rng = random.Random(1)
    rc = random_cases(types, sample, seed=3)
    probe = [(a, to_json(random_value(ret, rng, 6)), False, None) for a in rc for _ in range(3)]
    try:
        verdicts = oracle.evaluate([(a, o, m) for a, o, m, _ in cases + probe])
    except (OracleError, ValueError) as e:
        return problems + [f"evaluating the clauses failed: {e}"]
    for (args, out, _, e), v in zip(cases, verdicts[: len(cases)]):
        if v.error:
            problems.append(f"example {args}: could not decode ({v.error}); check the argument and result JSON types")
        elif e.out_of_domain or not e.accepted:
            if v.in_domain:
                problems.append(f"example {args} is marked out of domain but the preconditions accept it")
        elif not v.in_domain:
            problems.append(f"example {args} -> {out}: the preconditions reject this input "
                            f"({', '.join(k for k, ok in v.pre_clauses.items() if not ok)})")
        elif v.failed:
            problems.append(f"example {args} -> {out}: the clauses {', '.join(v.failed)} reject an output the "
                            f"example says is acceptable")
    pv = verdicts[len(cases):]
    dom = [v for v in pv if v.in_domain and not v.error]
    if not dom and pv:
        problems.append(f"the preconditions rejected all {len(pv)} sampled inputs; they may be unsatisfiable")
    for cl in c.post:
        if dom and all(v.clauses.get(cl.id, True) for v in dom):
            problems.append(f"{cl.id} accepted every one of {len(dom)} random outputs; it may be vacuous "
                            f"(this is fine only if it constrains something random outputs rarely violate)")
    problems += check_questions(c, build_root)
    return problems


def check_questions(c: Contract, build_root: Path) -> list[str]:
    """Each question must separate its options on its own input: distinct outputs, and each option's rule
    accepts its own output and rejects the others'. Otherwise the answer cannot tell the readings apart."""
    import json as _json
    out: list[str] = []
    for q in c.open_questions:
        outs = [_json.dumps(cd.output, sort_keys=True) for cd in q.candidates]
        if len(q.candidates) < 2:
            out.append(f"question {q.id}: offer at least two readings")
            continue
        if len(set(outs)) < len(outs):
            out.append(f"question {q.id}: two readings give the same output on the input {q.args}, so the answer "
                       f"cannot distinguish them; choose an input where every reading gives a different result")
            continue
        for k, cd in enumerate(q.candidates):
            if not cd.clause_lean:
                continue
            probe = c.model_copy(deep=True)
            probe.post = [Clause(id="qprobe", english="probe", lean=cd.clause_lean)]
            probe.open_questions = []
            try:
                templates.check_clause(probe.post[0])
                vs = Oracle(probe.finalize(), None, build_root).evaluate(
                    [(q.args, other.output, False) for other in q.candidates])
            except Exception as e:
                out.append(f"question {q.id}, reading {k + 1}: its clause does not compile ({str(e)[:200]})")
                continue
            for j, v in enumerate(vs):
                accepts = v.in_domain and not v.failed and not v.error
                if j == k and not accepts:
                    out.append(f"question {q.id}, reading {k + 1}: its clause rejects its own output {q.candidates[j].output}")
                if j != k and accepts:
                    out.append(f"question {q.id}, reading {k + 1}: its clause also accepts the output of reading "
                               f"{j + 1} ({q.candidates[j].output}), so choosing it would not settle the question")
    return out


def make_tools(sig: Signature, state: dict) -> list[ToolDef]:
    async def lean_compile(args: dict) -> str:
        import anyio
        try:
            draft = json.loads(args["draft_json"]) if isinstance(args.get("draft_json"), str) else args
            c = draft_to_contract(draft, sig, "draft")
        except ToolError:
            raise
        except Exception as e:
            raise ToolError(f"could not read the draft: {e}")
        problems = await anyio.to_thread.run_sync(lambda: check_draft(c))
        state["compiles"] = state.get("compiles", 0) + 1
        if problems:
            raise ToolError("The draft has problems:\n- " + "\n- ".join(problems))
        state["last_ok"] = c.revision
        return ("The draft compiles, its examples agree with its clauses, and no clause looked vacuous on "
                "random outputs. Generated Lean:\n" + templates.render_contract(c))

    return [ToolDef(
        name="lean_compile",
        description=("Compile a draft contract with Lean and check it. Pass the whole draft as a JSON string in "
                     "`draft_json`, in the same shape as your final answer."),
        input_schema={"type": "object", "properties": {"draft_json": {"type": "string"}}, "required": ["draft_json"]},
        handler=lean_compile)]


def _system(conversation: Conversation | None) -> str:
    system = SYSTEM
    if conversation is not None:
        if conversation.last is None:
            raise ValueError("the same-session specification needs a preceding coding turn")
        system = system.replace(
            "You never see the implementation. That is deliberate: a contract derived from code describes its bugs. "
            "Work only from the evidence you are given.",
            "You are continuing the conversation in which you wrote the implementation. Treat it as a candidate "
            "that may be wrong. Work from the developer's evidence when deciding the intended behavior. "
            "Leave the source file as it is while drafting or revising the contract.",
        )
    return system.replace("{vocab}", vocabulary_text())


def draft_contract(bundle: EvidenceBundle, sig: Signature, cache_dir: Path, *, replay: bool = False,
                   model: str | None = None, variant: str = "", log=None,
                   conversation: Conversation | None = None, implementation: str | None = None
                   ) -> tuple[Contract, Session, dict]:
    from .llm import DEFAULT_MODEL
    model = model or DEFAULT_MODEL
    system = _system(conversation)
    prompt = render_bundle(bundle)
    if variant:
        prompt = variant + "\n\n" + prompt
    if conversation is not None:
        if implementation is None:
            raise ValueError("the same-session specification needs the exact candidate source")
        prompt += "\n\n## Candidate you wrote\n```python\n" + implementation + "\n```"
    state: dict[str, Any] = {}
    try:
        sess = run_session(cache_dir, "spec", system, prompt, schema=DRAFT_SCHEMA, tools=make_tools(sig, state),
                           model=model, effort="high", max_turns=40, replay=replay, conversation=conversation,
                           permission_mode="dontAsk" if conversation is not None else None)
    except RuntimeError:
        if replay or conversation is not None:
            raise
        # Occasionally a session ends without structured output; one fresh attempt.
        sess = run_session(cache_dir, "spec", system, prompt, schema=DRAFT_SCHEMA, tools=make_tools(sig, state),
                           model=model, effort="high", max_turns=40, replay=replay, cache_salt="retry")
    origin = f"spec-agent:{model}" + (" (same conversation as coder)" if conversation is not None else "")
    c = draft_to_contract(sess.output, sig, origin + (" (replayed)" if sess.replayed else ""))
    request = {"system": system, "prompt": prompt, "tools": ["lean_compile"], "builtin_tools": [],
               "bundle_hash": bundle.hash, "request_hash": sess.request_hash}
    if conversation is not None:
        request["continued_from"] = sess.continued_from
    return c, sess, request


RULE_SCHEMA = {"type": "object", "properties": {
    "clause_english": {"type": "string"}, "clause_lean": {"type": "string"},
    "reasoning": {"type": "string"}},
    "required": ["clause_english", "clause_lean", "reasoning"], "additionalProperties": False}


def propose_rule(contract: Contract, question: str, args: list, accepted: list, bundle_text: str, cache_dir: Path,
                 *, replay: bool, attempts: int = 3, conversation: Conversation | None = None, log=None) -> Clause | None:
    """Turn one confirmed answer into a general postcondition clause, or None.

    The clause must compile, pass the gate, accept every confirmed example (including this answer), and not be
    vacuous. The default session sees the evidence, current contract, and decision.
    The same-session evaluation keeps the previous coding and drafting context."""
    import json as _json
    from ..evidence.rules import narrow_inferred_examples
    from .llm import run_session
    clauses = "\n".join(f"- {c.id}: {c.english}  [{c.lean}]" for c in contract.pre + contract.post)
    base = (f"{bundle_text}\n\n## Current contract\n{clauses}\n\n## The developer's answer\nQuestion: {question}\n"
            f"Input: {_json.dumps(args)}\nAcceptable result(s): {_json.dumps(accepted)}\n\n"
            "Write ONE general postcondition (a Lean Bool expression over the parameters and `result`) that captures "
            "the rule behind this answer for every input, using the vocabulary. It must accept the answer above and "
            "every other confirmed example, and it should rule out the alternatives the question was about.")
    feedback = ""
    for k in range(attempts):
        sess = run_session(cache_dir, "rule", _system(conversation),
                           base + (f"\n\nYour previous attempt failed:\n{feedback}" if feedback else ""),
                           schema=RULE_SCHEMA, effort="high", max_turns=4, replay=replay, cache_salt=str(k),
                           conversation=conversation, permission_mode="dontAsk" if conversation is not None else None)
        if log is not None:
            log("rule_session", request_hash=sess.request_hash, continued_from=sess.continued_from,
                turns=sess.turns, cost_usd=sess.cost_usd, replayed=sess.replayed)
        out = sess.output or {}
        cid = f"c{len(contract.post) + 1}"
        while any(x.id == cid for x in contract.pre + contract.post):
            cid += "r"
        clause = Clause(id=cid, english=out.get("clause_english", "").strip(), lean=out.get("clause_lean", "").strip(),
                        source="user", source_detail="generalized from the developer's answer")
        trial = contract.model_copy(deep=True)
        trial.post.append(clause)
        trial.open_questions = []
        build_root = spec_build_root()
        checked, _ = narrow_inferred_examples(trial.finalize(), clause.id, build_root)
        problems = check_draft(checked, build_root)
        if not problems:
            return clause
        feedback = "\n".join(problems)[:3000]
    return None
