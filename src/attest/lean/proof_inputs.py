"""Developer-supplied Lean proof bodies. The normal proof audit checks every attempt."""

from __future__ import annotations

from pathlib import Path

from pydantic import BaseModel, ConfigDict, Field

from ..records import Contract
from .templates import Lemma, ProofAttempt


def _body(value: str | list[str]) -> str:
    return value if isinstance(value, str) else "\n".join(value)


class SuppliedLemma(BaseModel):
    model_config = ConfigDict(extra="forbid")

    name: str
    statement: str | list[str]
    tactics: str | list[str]


class ProofInputs(BaseModel):
    model_config = ConfigDict(extra="forbid")

    tactics: dict[str, str | list[str]]
    lemmas: list[SuppliedLemma] = Field(default_factory=list)

    @classmethod
    def load(cls, path: Path | None) -> ProofInputs | None:
        return cls.model_validate_json(path.read_text(encoding="utf-8")) if path is not None else None

    def attempts(self, contract: Contract) -> dict[str, ProofAttempt]:
        unknown = self.tactics.keys() - {clause.id for clause in contract.post}
        if unknown:
            raise ValueError(f"supplied proofs do not name postcondition clauses: {', '.join(sorted(unknown))}")
        lemmas = [Lemma(lemma.name, _body(lemma.statement), _body(lemma.tactics)) for lemma in self.lemmas]
        return {clause: ProofAttempt(clause, _body(tactics), lemmas) for clause, tactics in self.tactics.items()}
