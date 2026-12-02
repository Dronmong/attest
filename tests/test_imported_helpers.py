import json
import subprocess
from pathlib import Path

from attest.ci import check_refactors
from attest.evidence.engine import EvidenceConfig
from attest.pysource import signature_of
from attest.records import Clause, Contract
from attest.report.certificate import pack, replay
from attest.store import Store
from attest.workflow import check, reproduce, snapshot_of


FILTER = "scores.filter (fun x => decide (0 < x))"
CFG = EvidenceConfig(random_cases=0)
EXAMPLE = Path(__file__).resolve().parents[1] / "examples" / "ci"


def write(path, source):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding="utf-8")
    return path


def approve(store, path, function, spec):
    signature = signature_of(path.read_text(encoding="utf-8"), function)
    contract = Contract(function=function, signature=signature,
                        post=[Clause(id="c1", english=spec, lean=spec)]).finalize()
    store.save_contract(contract, approved=True, source=path)
    return contract


def test_imported_package_chain_is_proved_with_checked_helpers_and_frozen_for_replay(tmp_path):
    app = Store(tmp_path / "app")
    pkg = app.repo / "scoring"
    write(pkg / "__init__.py", "\"\"\"Scoring helpers.\"\"\"\n")
    helper = write(pkg / "rules.py", (EXAMPLE / "scoring_rules.py").read_text(encoding="utf-8"))
    middle = write(pkg / "scaled.py", "from .rules import positive_scores as positive\n\n"
                   "def triple(scores: list[int]) -> list[int]:\n    return [x * 3 for x in positive(scores)]\n")
    caller = write(pkg / "scoring.py", "import scoring.scaled as operations\n\n"
                   "def count_positive(scores: list[int]) -> int:\n    return len(operations.triple(scores))\n")
    first = approve(app, helper, "positive_scores", f"result == ({FILTER})")
    second = approve(app, middle, "triple", f"result == ({FILTER}).map (fun x => x * 3)")
    approve(app, caller, "count_positive", f"result == (({FILTER}).length : Int)")
    result = check(app, caller, "count_positive", cfg=CFG).result
    assert result.verdict == "verified" and result.translation.cases == result.translation.agreed > 0
    assert [(h.source, h.contract_revision) for h in result.proofs[0].checked_helpers] == [
        ("scoring/rules.py", first.revision), ("scoring/scaled.py", second.revision)]
    cert = app.repo / result.certificate
    packed = tmp_path / "portable.zip"
    pack(cert, packed)

    source = helper.read_text(encoding="utf-8")
    write(helper, source.replace("if score > 0:", "if score >= 0:"))
    changed = check(app, caller, "count_positive", cfg=CFG).result
    assert changed.source_revision != result.source_revision and changed.verdict == "violation"
    assert reproduce(app, caller, "count_positive", [[0]])["status"] == "violation"

    isolated = Store(tmp_path / "offline")
    report = replay(packed, isolated.build, strict_translation=True)
    assert report.ok and any("kernel-checked" in line for line in report.lines), report.lines
    manifest = cert / "modules.json"
    modules = json.loads(manifest.read_text(encoding="utf-8"))
    modules["modules"]["scoring/rules.py"] = helper.read_text(encoding="utf-8")
    manifest.write_text(json.dumps(modules), encoding="utf-8")
    bad = replay(cert, isolated.build, strict_translation=True)
    assert not bad.ok and any("source hash" in line for line in bad.lines), bad.lines


def test_refactor_baseline_compares_imported_python_from_base_commit(tmp_path):
    app = Store(tmp_path)
    target = write(app.repo / "caller.py", "from helper import adjust\n\ndef run(value: int) -> int:\n    return adjust(value)\n")
    helper = write(app.repo / "helper.py", "def adjust(value: int) -> int:\n    return value + 1\n")
    approve(app, target, "run", "result == value + 1")
    for args in [("init",), ("add", "caller.py", "helper.py", ".attest/contracts"),
                 ("-c", "user.name=Attest test", "-c", "user.email=attest@example.invalid", "commit", "-m", "baseline")]:
        subprocess.run(["git", *args], cwd=app.repo, check=True, capture_output=True)
    write(helper, "def adjust(value: int) -> int:\n    return value + 2\n")
    comparison, = check_refactors(app, "HEAD", CFG, prove=True)
    assert comparison.function == "run" and comparison.result.verdict == "changed"
    assert comparison.result.witness.after - comparison.result.witness.before == 1


def test_module_level_rebinding_falls_back_to_python_evidence(tmp_path):
    app = Store(tmp_path)
    target = write(app.repo / "caller.py", "from helper import adjust\n\ndef run(value: int) -> int:\n    return adjust(value)\n")
    write(app.repo / "helper.py", "def adjust(value: int) -> int:\n    return value + 1\n\nadjust = lambda value: value + 2\n")
    approve(app, target, "run", "result == value + 2")
    result = check(app, target, "run", cfg=CFG).result
    assert result.verdict == "tested" and result.translation is None and not result.proofs
    assert "module-level code" in result.unsupported[0]
    assert "helper.py" in snapshot_of(target, "run").modules
