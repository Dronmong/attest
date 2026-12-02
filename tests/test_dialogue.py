import json
import subprocess
import sys
from pathlib import Path

import pytest

from attest.store import Store


def test_recorded_build_accepts_an_editor_answer_and_rule_over_json(tmp_path):
    fixture = Path(__file__).resolve().parents[1] / "fixtures" / "merge_ranges"
    if not (fixture / ".attest" / "llm-cache").is_dir():
        pytest.skip("recorded model sessions are not available in this checkout")
    store = Store(tmp_path / "dialogue")
    answers = [{"request": 1, "accepted": [[[1, 5]]]}, {"request": 2, "apply": True}, {"request": 3, "approve": True}]
    args = [sys.executable, "-c", "from attest.cli import app; app()", "build", "--task", str(fixture / "task.json"),
            "--agent", "scripted", "--replay", "--fresh-replay", "--json-dialogue", "--repo", str(store.repo),
            "--int-range", "2", "--random-n", "20", "--max-len", "2"]
    run = subprocess.run(args, input="".join(json.dumps(a) + "\n" for a in answers),
                         capture_output=True, encoding="utf-8", timeout=200)
    assert run.returncode == 0, run.stdout + run.stderr
    question, rule, approve, result = [json.loads(line) for line in run.stdout.splitlines()]
    assert question["kind"] == "question" and question["question"]["args"] == [[[1, 3], [3, 5]]]
    assert rule["kind"] == "rule" and "sortedSeparated" in rule["clause"]["lean"]
    assert approve["kind"] == "contract" and result["contract_approved"] and result["verdict"] == "open"
    report = Path(result["report_path"])
    assert report.is_file() and report.is_relative_to(store.root / "replays")
    assert not store.decisions("merge_ranges")
    decision = Store(report.parents[3]).decisions("merge_ranges")[0]
    assert decision.scope == "rule" and "editor" in decision.answered_by
