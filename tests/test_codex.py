"""Cross-vendor drafting: a Codex draft from a session that used any tool is discarded."""

from __future__ import annotations

from pathlib import Path

from attest.agents import codex
from attest.evidence.engine import EvidenceConfig
from attest.evaluate import run_task
from attest.pysource import signature_of
from attest.pytypes import Domain
from attest.records import EvidenceBundle

SIG = signature_of("def f(x: int) -> int:\n    ...\n", "f")
GOOD = {"preconditions": [], "postconditions": [
    {"id": "c1", "english": "returns x", "lean": "result == x", "source": "brief", "source_detail": "identity"}],
    "examples": [{"args_json": "[3]", "accepted_json": "[3]", "out_of_domain": False, "source": "brief"}],
    "assumptions": [], "open_questions": []}


def _fake(tool_items):
    def run(*a, **k):
        return codex.CodexSession(output=GOOD, text="", items=[], tool_items=tool_items, replayed=True)
    return run


def test_draft_discarded_when_codex_used_a_tool(monkeypatch, tmp_path):
    monkeypatch.setattr(codex, "run_codex", _fake([{"type": "command_execution", "command": "type search.py"}]))
    b = EvidenceBundle(brief="Return x unchanged.", signature="def f(x: int) -> int: ...").finalize()
    assert codex.draft_contract_codex(b, SIG, tmp_path, replay=True) is None


def test_draft_accepted_without_tools(monkeypatch, tmp_path):
    monkeypatch.setattr(codex, "run_codex", _fake([]))
    b = EvidenceBundle(brief="Return x unchanged.", signature="def f(x: int) -> int: ...").finalize()
    c = codex.draft_contract_codex(b, SIG, tmp_path, replay=True)
    assert c is not None and c.post[0].lean == "result == x" and "openai-codex" in c.drafted_by


def test_codex_is_found_or_absent_cleanly():
    p = codex.find_codex()
    assert p is None or Path(p).exists()


def test_eval_variant_e_uses_the_audited_codex_draft(monkeypatch, tmp_path):
    from attest.agents import spec
    from attest.records import Contract

    fixture = Path(__file__).resolve().parents[1] / "fixtures" / "clamp_nonnegative"
    intended = Contract.model_validate_json((fixture / "contract.json").read_text(encoding="utf-8"))
    output = dict(preconditions=[], postconditions=[c.model_dump() for c in intended.post],
                  examples=[], assumptions=[], open_questions=[])

    def codex_recording(cache, role, prompt, *, replay, **kw):
        assert replay and role == "spec" and "return 1 if" not in prompt
        return codex.CodexSession(output=output, text="", replayed=True)

    def unexpected_claude(*args, **kw):
        raise AssertionError("the Codex draft variant called the Claude drafter")

    monkeypatch.setattr(codex, "run_codex", codex_recording)
    monkeypatch.setattr(spec, "draft_contract", unexpected_claude)
    row = run_task(fixture, "e", tmp_path, replay=True, cfg=EvidenceConfig(domain=Domain(-1, 1), random_cases=0))
    assert row.variant == "e (Codex draft)" and row.caught_seeded_defect and row.final_verdict == "tested"
