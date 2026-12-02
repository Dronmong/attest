"""Records exchanged between Attest components.

Every record that matters for a verdict is content-hashed so results can name
the exact artifacts they were computed from.
"""

from __future__ import annotations

import hashlib
import json
import time
from pathlib import PurePosixPath
from typing import Any, Literal

from pydantic import BaseModel, Field, model_validator


def sha(obj: Any) -> str:
    """Stable short hash of a JSON-serializable object or string."""
    if isinstance(obj, BaseModel):
        obj = obj.model_dump(mode="json", exclude={"revision"})
    data = obj if isinstance(obj, str) else json.dumps(obj, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(data.encode("utf-8")).hexdigest()[:16]


def now() -> float:
    return time.time()


# --------------------------------------------------------------------------- types

class Param(BaseModel):
    name: str
    py_type: str


class Signature(BaseModel):
    function: str
    params: list[Param]
    returns: str

    def render(self) -> str:
        from .pytypes import parse_type

        def display(annotation: str) -> str:
            return str(parse_type(annotation)) if "AttestRecord[" in annotation else annotation

        args = ", ".join(f"{p.name}: {display(p.py_type)}" for p in self.params)
        return f"def {self.function}({args}) -> {display(self.returns)}"

    def record_context(self) -> str:
        from .pytypes import parse_type

        known = {}

        def visit(t):
            for child in t.args:
                visit(child)
            if t.kind == "record":
                known[t.name] = ", ".join(f"{name}: {kind}" for name, kind in zip(t.fields, t.args))

        for annotation in [*(p.py_type for p in self.params), self.returns]:
            if "AttestRecord[" in annotation:
                visit(parse_type(annotation))
        if not known:
            return ""
        layout = ", ".join(f"{name}({fields})" for name, fields in known.items())
        return ("\n# Frozen records use Lean products in field order and JSON field arrays. "
                "One-field records use their value directly in Lean.\n# " + layout)


# --------------------------------------------------------------------------- intent

ClauseSource = Literal["brief", "docstring", "test", "decision", "inferred", "user"]


class Clause(BaseModel):
    id: str
    english: str
    lean: str  # a Lean Bool expression over the parameters (and `result` for postconditions)
    source: ClauseSource = "inferred"
    source_detail: str = ""


class Example(BaseModel):
    """A concrete case. `accepted` lists every acceptable output; empty means 'out of domain'."""

    args: list[Any]
    accepted: list[Any] = Field(default_factory=list)
    out_of_domain: bool = False
    scope: Literal["example", "rule"] = "example"
    source: ClauseSource = "inferred"
    note: str = ""


class Candidate(BaseModel):
    output: Any
    description: str
    clause_lean: str = ""  # optional clause that would hold if this outcome is chosen
    clause_english: str = ""


class OpenQuestion(BaseModel):
    id: str
    question: str
    args: list[Any]
    candidates: list[Candidate]
    why_it_matters: str = ""


class Contract(BaseModel):
    function: str
    signature: Signature
    pre: list[Clause] = Field(default_factory=list)
    post: list[Clause]
    examples: list[Example] = Field(default_factory=list)
    assumptions: list[str] = Field(default_factory=list)
    open_questions: list[OpenQuestion] = Field(default_factory=list)
    drafted_by: str = "unknown"  # e.g. "spec-agent:claude-opus-5-5", "fixture:hand-written"
    revision: str = ""

    def finalize(self) -> "Contract":
        self.revision = sha(self.model_dump(mode="json", exclude={"revision", "open_questions"}))
        return self

    def clause(self, cid: str) -> Clause:
        for c in self.pre + self.post:
            if c.id == cid:
                return c
        raise KeyError(cid)


# --------------------------------------------------------------------------- code

class Snapshot(BaseModel):
    path: str
    function: str
    source: str
    label: str = ""  # e.g. "scripted revision 1", "agent-sdk revision 2"
    revision: str = ""
    entry: str = ""  # import-root-relative path when local modules are needed
    modules: dict[str, str] = Field(default_factory=dict)

    @model_validator(mode="after")
    def validate_module_paths(self) -> "Snapshot":
        paths = [self.entry, *self.modules] if self.entry else []
        if bool(self.modules) != bool(self.entry):
            raise ValueError("a multi-file snapshot needs an entry and its local modules")
        keys = set()
        for name in paths:
            path = PurePosixPath(name)
            if (path.as_posix() != name or path.is_absolute() or path.suffix != ".py"
                    or not path.stem.isidentifier() or any(not part.isidentifier() for part in path.parts[:-1])
                    or name.casefold() in keys):
                raise ValueError(f"invalid or duplicate Python module path: {name!r}")
            keys.add(name.casefold())
        return self

    def module_source(self, name: str) -> str:
        return self.source if name == self.entry else self.modules[name]

    def finalize(self) -> "Snapshot":
        contents = {"function": self.function, "source": self.source}
        if self.entry:
            contents.update(entry=self.entry, modules=self.modules)
        self.revision = sha(contents)
        return self


NAMED_ERRORS_HEADER = "-- Attest model uses named Python errors\n"


class LeanModel(BaseModel):
    """A Lean model of a Python function. `text` defines `model` (and helpers)."""

    function: str
    text: str
    provenance: Literal["hand-written", "py2lean", "pastalean"]
    translator_version: str = ""
    source_revision: str = ""
    revision: str = ""

    @property
    def uses_named_errors(self) -> bool:
        return self.text.startswith(NAMED_ERRORS_HEADER)

    def finalize(self) -> "LeanModel":
        self.revision = sha(self.model_dump(mode="json", exclude={"revision"}))
        return self


# --------------------------------------------------------------------------- workflow

class Brief(BaseModel):
    task_id: str
    text: str
    signature: Signature
    target_file: str
    revision: int = 1


class EvidenceBundle(BaseModel):
    """Exactly what the spec agent is allowed to see."""

    brief: str
    signature: str
    docstring: str = ""
    tests: list[str] = Field(default_factory=list)
    decisions: list[str] = Field(default_factory=list)
    confirmed_requirements: list[str] = Field(default_factory=list)
    approved_examples: list[str] = Field(default_factory=list)
    hash: str = ""

    def finalize(self) -> "EvidenceBundle":
        excluded = {"hash"} if self.approved_examples else {"hash", "approved_examples"}
        self.hash = sha(self.model_dump(mode="json", exclude=excluded))
        return self


class Decision(BaseModel):
    id: str
    function: str
    question: str
    args: list[Any]
    accepted: list[Any]
    scope: Literal["example", "rule"]
    rule_english: str = ""
    rule_lean: str = ""
    answered_by: str = "user"
    contract_revision: str = ""
    run_id: str = ""
    created: float = Field(default_factory=now)


# --------------------------------------------------------------------------- evidence

Level = Literal["L1", "L2", "L3", "L4A", "L4"]


class Witness(BaseModel):
    args: list[Any]
    python_output: Any = None
    python_raised: str | None = None
    failed_clauses: list[str] = Field(default_factory=list)
    expected: str = ""


class TestRun(BaseModel):
    level: Level
    name: str  # "named examples", "random (seed 7)", "exhaustive"
    domain: str
    cases: int
    in_domain: int
    out_of_domain: int
    passed: int
    failed: int
    raised: int
    timeouts: int
    witnesses: list[Witness] = Field(default_factory=list)


class TranslationCheck(BaseModel):
    model_revision: str
    provenance: str
    cases: int
    agreed: int
    mismatches: list[dict[str, Any]] = Field(default_factory=list)
    domain: str = ""


class CheckedHelper(BaseModel):
    function: str
    contract_revision: str
    clause_id: str
    source: str = ""


class ProofResult(BaseModel):
    clause_id: str
    status: Literal["proved", "proved-assuming", "open", "refuted", "skipped", "rejected"]
    method: str = ""  # "tactic ladder: simp+omega", "proof agent (3 attempts)"
    tactics: str = ""
    axioms: list[str] = Field(default_factory=list)
    assumptions: list[str] = Field(default_factory=list)
    checked_helpers: list[CheckedHelper] = Field(default_factory=list)
    detail: str = ""
    seconds: float = 0.0


class Result(BaseModel):
    function: str
    contract_revision: str
    contract_approved: bool
    source_revision: str
    model_revision: str = ""
    model_provenance: str = ""
    tests: list[TestRun] = Field(default_factory=list)
    translation: TranslationCheck | None = None
    proofs: list[ProofResult] = Field(default_factory=list)
    decisions_checked: list[dict[str, Any]] = Field(default_factory=list)
    unsupported: list[str] = Field(default_factory=list)
    certificate: str = ""
    signals: dict[str, Any] = Field(default_factory=dict)
    timing: dict[str, float | int | None] = Field(default_factory=dict)
    verdict: Literal["verified", "violation", "tested", "open", "unsupported", "error"] = "open"
    summary: str = ""
    cost_usd: float = 0.0
