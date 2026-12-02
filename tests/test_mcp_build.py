import json
import shutil
from pathlib import Path

import anyio
import pytest

from attest.mcp_server import build_server


def test_mcp_relays_developer_requests_and_returns_the_saved_report(tmp_path):
    fixture = Path(__file__).resolve().parents[1] / "fixtures" / "merge_ranges"
    if not (fixture / ".attest" / "llm-cache").is_dir():
        pytest.skip("recorded model sessions are not available in this checkout")
    task = tmp_path / "ranges"
    shutil.copytree(fixture, task, ignore=shutil.ignore_patterns("runs", "build", "replays", "certificates", "worktrees"))
    server = build_server()

    async def call(name, **kwargs):
        response = await server.call_tool(name, kwargs)
        assert not response.is_error, response
        return response.structured_content or json.loads(response.content[0].text)

    async def smoke():
        state = await call("attest_build_and_verify", task=str(task / "task.json"), prove=False, wait_seconds=15)
        session = state["session_id"]
        assert state["status"] == "needs_developer", state
        question = state["request"]
        assert question["kind"] == "question"
        stale = await call("attest_build_reply", session_id=session, request=question["request"] + 1,
                           reply={"accepted": [[[1, 5]]]})
        assert "error" in stale
        state = await call("attest_build_reply", session_id=session, request=question["request"],
                           reply={"accepted": [[[1, 5]]]}, wait_seconds=15)
        assert state["request"]["kind"] == "rule"
        state = await call("attest_build_reply", session_id=session, request=state["request"]["request"],
                           reply={"apply": True}, wait_seconds=15)
        assert state["request"]["kind"] == "contract"
        state = await call("attest_build_reply", session_id=session, request=state["request"]["request"],
                           reply={"approve": True}, wait_seconds=15)
        for _ in range(6):
            if state["status"] != "running":
                break
            state = await call("attest_build_status", session_id=session, wait_seconds=15)
        assert state["status"] == "completed", state
        result = state["result"]
        report = Path(result["report_path"])
        evidence = await call("attest_report", repo=str(report.parents[3]), run_id=result["run"])
        assert evidence["verdict"] == "tested" and evidence["contract_approved"]
        assert any(c["lean"] == "sortedSeparated result" for c in evidence["clauses"])
        from attest.workflow import snapshot_of
        candidate = Path(evidence["candidate_path"])
        assert candidate == Path(result["candidate_path"])
        assert snapshot_of(candidate, "merge_ranges").revision == evidence["source_revision"]

    anyio.run(smoke)
