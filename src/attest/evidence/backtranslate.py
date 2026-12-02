"""Back-translation (signal S6), cross-vendor.

1. OpenAI Codex sees only the Lean clauses (no English, no evidence) and writes what each one says.
2. Claude compares that reading with the clause's original English and the intent evidence, and flags
   clauses whose formal meaning differs from what the developer was told it means.
A formally valid clause that means something else is exactly what compilation and testing cannot catch.
"""

from __future__ import annotations

from pathlib import Path

from ..records import Contract, EvidenceBundle

READ_SCHEMA = {"type": "object", "properties": {"clauses": {"type": "array", "items": {
    "type": "object", "properties": {"id": {"type": "string"}, "meaning": {"type": "string"}},
    "required": ["id", "meaning"], "additionalProperties": False}}},
    "required": ["clauses"], "additionalProperties": False}

JUDGE_SCHEMA = {"type": "object", "properties": {"verdicts": {"type": "array", "items": {
    "type": "object", "properties": {"id": {"type": "string"}, "matches": {"type": "boolean"},
                                     "explanation": {"type": "string"}},
    "required": ["id", "matches", "explanation"], "additionalProperties": False}}},
    "required": ["verdicts"], "additionalProperties": False}


def back_translate(contract: Contract, bundle: EvidenceBundle | None, cache_dir: Path, *, replay: bool) -> list[dict]:
    from ..agents.codex import NO_TOOLS, run_codex
    from ..agents.llm import run_session
    from ..agents.spec import render_bundle, vocabulary_text
    sig = contract.signature.render()
    lean = "\n".join(f"{c.id} ({'precondition' if c in contract.pre else 'postcondition; `result` is the return value'}): "
                     f"{c.lean}" for c in contract.pre + contract.post)
    read = run_codex(cache_dir, "backtranslate",
                     f"{NO_TOOLS}\n\nFor the Python function `{sig}`, state in one plain-English sentence what each Lean "
                     f"clause below requires. Describe the formula literally, including edge cases it allows.\n\n"
                     f"Vocabulary:\n```lean\n{vocabulary_text()}\n```\n\nClauses:\n{lean}",
                     schema=READ_SCHEMA, effort="medium", replay=replay)
    if read.tool_items:
        return [{"id": "-", "matches": False, "explanation": "back-translation discarded: Codex used a tool"}]
    readings = {c["id"]: c["meaning"] for c in (read.output or {}).get("clauses", [])}
    rows = "\n".join(f"- {c.id}: stated meaning: {c.english} | literal reading of the formula: "
                     f"{readings.get(c.id, '(missing)')}" for c in contract.pre + contract.post)
    evidence = render_bundle(bundle) if bundle else ""
    judge = run_session(cache_dir, "backtranslate-judge",
                        "You check formal specifications. For each clause, decide whether the literal reading of the "
                        "formula means the same thing as its stated meaning, given the intent evidence. Be strict about "
                        "edge cases (empty inputs, equality, ties, off-by-one).",
                        f"{evidence}\n\n## Clauses\n{rows}", schema=JUDGE_SCHEMA, effort="medium", max_turns=3,
                        replay=replay)
    out = []
    for v in (judge.output or {}).get("verdicts", []):
        out.append({"id": v["id"], "matches": v["matches"], "explanation": v["explanation"],
                    "reading": readings.get(v["id"], "")})
    return out
