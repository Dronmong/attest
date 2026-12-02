import json

from typer.testing import CliRunner

from attest.cli import app
from attest.pysource import signature_of
from attest.records import Clause, Contract, Decision
from attest.store import Store


def test_supplied_proof_is_checked_by_verify_check_and_required_ci(tmp_path, monkeypatch):
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    runner = CliRunner()
    store = Store(tmp_path)
    src = "def successor(x: int) -> int:\n    return x + 1\n"
    source = tmp_path / "counter.py"
    source.write_text(src, encoding="utf-8")
    contract = Contract(function="successor", signature=signature_of(src, "successor"), post=[
        Clause(id="c1", english="Advance by one", lean="result == x + 1")]).finalize()
    contract_path = tmp_path / "contract.json"
    contract_path.write_text(contract.model_dump_json(), encoding="utf-8")
    scripts = tmp_path / "proofs.json"
    scripts.write_text(json.dumps({"tactics": {"c1": ["simp [model, c1]"]}}), encoding="utf-8")

    target = f"{source}::successor"
    command = ["verify", target, "--contract", str(contract_path), "--proofs", str(scripts), "--no-agent",
               "--random-n", "0", "--json"]
    output = runner.invoke(app, command)
    assert output.exit_code == 0, output.output
    result = json.loads(output.stdout)
    assert result["verdict"] == "verified"
    assert result["proofs"][0]["method"] == "supplied tactics"
    assert (store.repo / result["certificate"]).is_dir()

    saved = store.root / "proofs" / "successor.json"
    saved.parent.mkdir()
    saved.write_bytes(scripts.read_bytes())
    ci = ["ci", "--repo", str(store.repo), "--require-proofs", "--random-n", "0"]
    passed = runner.invoke(app, ci)
    assert passed.exit_code == 0 and "✅ verified" in passed.output, passed.output

    saved.write_text(json.dumps({"tactics": {"c1": "sorry"}}), encoding="utf-8")
    checked = runner.invoke(app, ["check", target, "--random-n", "0", "--json"])
    result = json.loads(checked.stdout)
    assert result["proofs"][0]["status"] == "rejected" and "syntax gate" in result["proofs"][0]["detail"]
    assert result["verdict"] == "open" and not result["certificate"]
    failed = runner.invoke(app, ci)
    assert failed.exit_code == 1 and "Unconditional proofs" in failed.output, failed.output

    # A kernel-checked theorem over a narrowed domain cannot certify a contradictory saved decision.
    saved.write_bytes(scripts.read_bytes())
    narrowed = contract.model_copy(update={"pre": [Clause(id="p1", english="Positive input", lean="0 < x")]}).finalize()
    store.save_contract(narrowed, approved=True, source=source)
    store.save_decision(Decision(id="zero", function="successor", question="What does zero return?",
                                 args=[0], accepted=[1], scope="example"))
    checked = runner.invoke(app, ["check", target, "--random-n", "0", "--json"])
    assert checked.exit_code == 1, checked.output
    conflict = json.loads(checked.stdout)
    assert conflict["verdict"] == "violation" and conflict["proofs"][0]["status"] == "proved"
    assert "outside the current input domain" in conflict["decisions_checked"][0]["text"]
    assert not conflict["certificate"]
    assert len(list((store.root / "certificates").iterdir())) == 1
