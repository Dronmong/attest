"""The vision's acceptance criteria, run from recorded model sessions (no credentials, no cost).

Each test copies a fixture's recorded sessions into a fresh repository so earlier
decisions do not change the requests.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import zipfile
from pathlib import Path

import pytest
from typer.testing import CliRunner

from attest.coordinator import Task, build
from attest.evidence.engine import EvidenceConfig
from attest.pytypes import Domain
from attest.report.certificate import pack, replay
from attest.store import Store
from attest.workflow import check, standalone_verify

FIX = Path(__file__).resolve().parents[1] / "fixtures"
CFG = EvidenceConfig(domain=Domain(-6, 6, 4), random_cases=400)


def fresh_store(tmp_path: Path, fixture: str) -> Store:
    store = Store(tmp_path / "repo")
    src = FIX / fixture / ".attest" / "llm-cache"
    if not src.exists():
        pytest.skip(f"no recorded sessions for {fixture}")
    shutil.copytree(src, store.root / "llm-cache")
    return store


def events(store: Store, run_id: str) -> list[dict]:
    return [json.loads(l) for l in (store.run_dir(run_id) / "events.jsonl").read_text(encoding="utf-8").splitlines()]


def test_criteria_1_and_2_two_agent_build(tmp_path):
    store = fresh_store(tmp_path, "clamp_nonnegative")
    task = Task.load(FIX / "clamp_nonnegative" / "task.json")
    out, contract, run_id = build(store, task, agent="scripted", simulated_user=True, replay=True, cfg=CFG)
    assert out.result.verdict == "verified"
    ev = events(store, run_id)
    names = [e["event"] for e in ev]
    # Both jobs started from one brief; the spec agent saw only the evidence bundle.
    assert {"spec", "coding"} <= {e.get("job") for e in ev if e["event"] == "job_started"}
    req = json.loads((store.run_dir(run_id) / "spec-request.json").read_text(encoding="utf-8"))
    assert "return 1 if" not in json.dumps(req) and "return 0 if" not in json.dumps(req)
    # The seeded failure went back to the coding agent; the fix was checked against the same contract.
    assert names.count("witness_sent") == 1
    rounds = [e for e in ev if e["event"] == "check_round"]
    assert len(rounds) == 2 and len({r["contract"] for r in rounds}) == 1
    assert rounds[0]["source"] != rounds[1]["source"]
    # Proved with a translated model, and the certificate replays from scratch.
    assert out.result.model_provenance == "py2lean"
    assert all(p.status == "proved" for p in out.result.proofs)
    archive = tmp_path / "clamp.zip"
    pack(store.repo / out.result.certificate, archive)
    rep = replay(archive, store.build)
    assert rep.ok, rep.lines
    tampered = tmp_path / "tampered.zip"
    with zipfile.ZipFile(archive) as original, zipfile.ZipFile(tampered, "w") as edited:
        for name in original.namelist():
            data = original.read(name)
            edited.writestr(name, data + b"\n# source changed\n" if name == "source.py" else data)
        edited.writestr("../certificate-escape.txt", "ignored")
    bad = replay(tampered, store.build)
    assert not bad.ok and any("source hash" in line for line in bad.lines)
    assert not any("kernel-checked" in line for line in bad.lines)


def test_cli_builds_from_an_existing_typed_stub(tmp_path, monkeypatch):
    from attest import coordinator
    from attest.agents.coding import ScriptedCoder
    from attest.cli import app
    from attest.workflow import snapshot_of

    fixture = FIX / "clamp_nonnegative"
    store = fresh_store(tmp_path, "clamp_nonnegative")
    source = store.repo / "decision rules" / "math_utils.py"
    source.parent.mkdir()
    original = "def clamp_nonnegative(x: int) -> int:\n    ...\n"
    # Exercise the common Windows setup: a CRLF checkout and a candidate produced with LF.
    source.write_bytes(original.replace("\n", "\r\n").encode("utf-8"))
    subprocess.run(["git", "init", "-q"], cwd=store.repo, check=True, capture_output=True)

    def scripted_instead_of_sdk(worktree, target, function, cache, replay, log):
        assert (worktree / target).read_text(encoding="utf-8") == original
        assert not (worktree / ".git").exists()
        return ScriptedCoder(worktree, target, function, [fixture / "corrected" / "math_utils.py"])

    monkeypatch.setattr(coordinator, "SdkCoder", scripted_instead_of_sdk)
    args = ["build", "--target", f"{source}::clamp_nonnegative", "--brief", str(fixture / "brief.md"),
            "--approve", "--replay", "--no-prove", "--random-n", "0"]
    run = CliRunner().invoke(app, args)
    assert run.exit_code == 0, run.output
    assert source.read_text(encoding="utf-8") == original
    assert list(store.approved_functions()) == [("clamp_nonnegative", "decision rules/math_utils.py")]
    candidate, = (store.root / "runs").glob("*/candidate.py")
    report = json.loads(candidate.with_name("result.json").read_text(encoding="utf-8"))
    assert snapshot_of(candidate, "clamp_nonnegative").revision == report["source_revision"]

    args = ["patch", candidate.parent.name, "--repo", str(store.repo), "--json"]
    reviewed = CliRunner().invoke(app, args)
    assert reviewed.exit_code == 0, reviewed.output
    review = json.loads(reviewed.stdout)
    assert review["status"] == "matches-base" and review["contract_approved"]
    assert review["source_revision"] == report["source_revision"]
    patch = review["patch_path"]
    assert Path(review["decisions_path"]).is_file()
    source.write_text(original + "# Local edit made during verification.\n", encoding="utf-8")
    stale = CliRunner().invoke(app, args)
    assert stale.exit_code == 1 and json.loads(stale.stdout)["status"] == "stale"
    source.write_bytes(original.replace("\n", "\r\n").encode("utf-8"))
    subprocess.run(["git", "apply", "--check", patch], cwd=store.repo, check=True, capture_output=True)
    subprocess.run(["git", "apply", patch], cwd=store.repo, check=True, capture_output=True)
    assert source.read_bytes() == candidate.read_bytes()
    applied = CliRunner().invoke(app, args)
    assert applied.exit_code == 0 and json.loads(applied.stdout)["status"] == "already-applied"


def test_criterion_3_ambiguity_decision_and_later_check(tmp_path):
    store = fresh_store(tmp_path, "merge_ranges")
    task = Task.load(FIX / "merge_ranges" / "task.json")
    # The vision allows testing-only evidence for this criterion; proofs are covered elsewhere.
    out, contract, run_id = build(store, task, agent="scripted", simulated_user=True, replay=True, cfg=CFG,
                                  prove=False)
    assert out.result.verdict in ("tested", "verified", "open")
    decisions = store.decisions("merge_ranges")
    assert len(decisions) == 1
    d = decisions[0]
    assert d.args == [[[1, 3], [3, 5]]] and d.accepted == [[[1, 5]]] and d.scope == "rule"
    names = [e["event"] for e in events(store, run_id)]
    assert names.index("question_asked") < names.index("contract_frozen")
    assert names.index("intent_resolved") < names.index("requirements_sent")
    assert names.index("snapshot_handoff") < names.index("requirements_sent")
    # A later cleanup keeps touching ranges separate: the saved decision catches it.
    later = store.repo / "ranges.py"
    shutil.copy(FIX / "merge_ranges" / "revisions" / "2_cleanup_keeps_touching.py", later)
    res = check(store, later, "merge_ranges", cfg=CFG).result
    assert res.verdict == "violation"
    assert any(not x["ok"] and d.id == x["id"] for x in res.decisions_checked)


def test_binary_search_proof_replays(tmp_path):
    src = FIX / "insert_position" / "corrected" / ".attest" / "llm-cache"
    if not src.exists():
        pytest.skip("no recorded proof session")
    repo = tmp_path / "repo"
    repo.mkdir()
    shutil.copy(FIX / "insert_position" / "corrected" / "search.py", repo / "search.py")
    store = Store(repo)
    shutil.copytree(src, store.root / "llm-cache")
    out = standalone_verify(store, repo / "search.py", "insert_position",
                            contract_path=FIX / "insert_position" / "contract.json", replay=True,
                            cfg=EvidenceConfig(domain=Domain(-6, 6, 4), random_cases=500))
    assert out.result.verdict == "verified"
    assert {p.clause_id for p in out.result.proofs if p.status == "proved"} == {"c1", "c2", "c3"}
    rep = replay(store.repo / out.result.certificate, store.build)
    assert rep.ok, rep.lines
