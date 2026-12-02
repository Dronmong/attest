import json
import subprocess
import sys

import anyio
from typer.testing import CliRunner

from attest.cli import app
from attest.mcp_server import build_server
from attest.pysource import signature_of
from attest.records import Clause, Contract, Decision
from attest.store import Store


def test_reproduce_preserves_a_saved_example_while_iterating_on_a_fix(tmp_path):
    source = tmp_path / "adjust.py"
    buggy = "def adjust(x: int) -> int:\n    return x + 1\n"
    source.write_text(buggy, encoding="utf-8")
    store = Store(tmp_path)
    contract = Contract(function="adjust", signature=signature_of(buggy, "adjust"), pre=[
        Clause(id="p1", english="Input is nonnegative", lean="0 <= x")], post=[
        Clause(id="c1", english="Result is at least the input", lean="x <= result")]).finalize()
    store.save_contract(contract, approved=True, source=source)
    store.save_decision(Decision(id="base", function="adjust", question="What does adjust(3) return?",
                                 args=[3], accepted=[7], scope="example"))
    large = 2**53 + 1
    store.save_decision(Decision(id="large", function="adjust", question="What does the large input return?",
                                 args=[large], accepted=[large + 4], scope="example"))
    target = f"{source}::adjust"
    runner = CliRunner()

    def reproduce(args, code):
        invoked = runner.invoke(app, ["reproduce", target, "--args", args, "--json"])
        assert invoked.exit_code == code, invoked.output
        return json.loads(invoked.stdout)

    violation = reproduce("[3]", 1)
    assert violation["status"] == "violation" and violation["output"] == 4
    assert violation["checks"][1]["holds"]
    assert violation["examples"][0]["accepted"] == [7] and not violation["examples"][0]["holds"]
    outside = reproduce("[-1]", 2)
    assert outside["status"] == "outside-domain" and outside["output"] is None
    assert outside["checks"] == [{"id": "p1", "requirement": "Input is nonnegative",
                                   "kind": "precondition", "holds": False}]
    invalid = runner.invoke(app, ["reproduce", target, "--args", "[true]"])
    assert invalid.exit_code == 2 and "invalid argument x" in invalid.output
    full = runner.invoke(app, ["check", target, "--no-prove", "--random-n", "0", "--int-range", "1", "--json"])
    assert full.exit_code == 1, full.output
    witnesses = json.loads(full.stdout)["tests"][0]["witnesses"]
    witness = next(w for w in witnesses if w["args"] == [large])
    assert witness["args_json"] == f"[{large}]" and witness["output_json"] == str(large + 1)
    exact = reproduce(witness["args_json"], 1)
    assert exact["args"] == [large] and exact["output_json"] == str(large + 1)

    source.write_text(buggy.replace("+ 1", "+ 4"), encoding="utf-8")
    server = build_server()

    async def check_repair():
        response = await server.call_tool("attest_reproduce", {"target": target, "args": violation["args"]})
        assert not response.is_error, response
        repaired = response.structured_content or json.loads(response.content[0].text)
        assert repaired["status"] == "passed" and repaired["output"] == 7
        assert repaired["contract_revision"] == violation["contract_revision"]
        assert repaired["source_revision"] != violation["source_revision"]

    anyio.run(check_repair)


def test_export_runs_as_pytest_and_respects_multiple_confirmed_outputs(tmp_path):
    source = tmp_path / "lookup.py"
    initial = "def lookup(x: int) -> tuple[int, bool]:\n    return (0, False)\n"
    source.write_text(initial, encoding="utf-8")
    store = Store(tmp_path)
    contract = Contract(function="lookup", signature=signature_of(initial, "lookup"), post=[
        Clause(id="c1", english="The first field echoes the input", lean="result.1 == x")]).finalize()
    store.save_contract(contract, approved=True, source=source)
    store.save_decision(Decision(id="pair", function="lookup", question="Which pair is allowed?",
                                 args=[3], accepted=[[3, True], [3, False]], scope="example"))
    runner = CliRunner()
    destination = tmp_path / "test_lookup_regression.py"
    command = ["reproduce", f"{source}::lookup", "--args", "[3]", "--pytest", str(destination),
               "--module", "lookup", "--json"]
    invalid = runner.invoke(app, [*command, "--expect", "[0,false]"])
    assert invalid.exit_code == 2 and not destination.exists()
    exported = runner.invoke(app, command)
    assert exported.exit_code == 1 and json.loads(exported.stdout)["expected"] == [[3, True], [3, False]]
    artifact = destination.read_bytes()
    assert runner.invoke(app, command).exit_code == 2 and destination.read_bytes() == artifact

    def run_test():
        return subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", destination.name],
                              cwd=tmp_path, capture_output=True, text=True, timeout=20)

    assert run_test().returncode == 1
    source.write_text(initial.replace("(0, False)", "(x, True)"), encoding="utf-8")
    result = run_test()
    assert result.returncode == 0, result.stdout + result.stderr


def test_check_accepts_review_inputs_and_exposes_timing(tmp_path):
    source = tmp_path / "shape.py"
    program = "def valid(name: str) -> bool:\n    return True\n"
    source.write_text(program, encoding="utf-8")
    store = Store(tmp_path)
    contract = Contract(function="valid", signature=signature_of(program, "valid"), post=[
        Clause(id="c1", english="Reject trailing newline", lean="if name.toList.contains '\\n' then !result else true"),
    ]).finalize()
    store.save_contract(contract, approved=True, source=source)
    inputs = tmp_path / "cases.json"
    inputs.write_text(json.dumps([["a\n"]]), encoding="utf-8")
    command = ["check", f"{source}::valid", "--cases", str(inputs), "--no-prove", "--random-n", "0",
               "--max-len", "0", "--json"]
    result = CliRunner().invoke(app, command)
    assert result.exit_code == 1, result.output
    data = json.loads(result.stdout)
    assert data["tests"][0]["name"] == "review inputs"
    assert data["tests"][0]["witnesses"][0]["args"] == ["a\n"]
    assert data["timing"]["first_witness_seconds"] > 0
    assert data["timing"]["python_runs"] >= 1 and data["timing"]["oracle_runs"] >= 1
    inputs.write_text("[[true]]", encoding="utf-8")
    assert CliRunner().invoke(app, command).exit_code == 2


def test_ci_uses_the_separate_approved_contracts_and_requires_the_target(tmp_path):
    base = tmp_path / "base"
    proposed = tmp_path / "proposed"
    base.mkdir()
    proposed.mkdir()
    program = "def scale(x: int) -> int:\n    return x * 3\n"
    source = proposed / "logic.py"
    source.write_text(program, encoding="utf-8")
    baseline = base / source.name
    baseline.write_text(program.replace("* 3", "* 2"), encoding="utf-8")
    signature = signature_of(program, "scale")
    for root, target, multiplier in [(base, baseline, 2), (proposed, source, 3)]:
        c = Contract(function="scale", signature=signature, post=[
            Clause(id="c1", english="Scale the input", lean=f"result == x * {multiplier}")]).finalize()
        Store(root).save_contract(c, approved=True, source=target)
    cli = CliRunner()
    args = ["ci", "--repo", str(proposed), "--policy-repo", str(base), "--random-n", "0", "--no-prove"]
    outcome = cli.invoke(app, args)
    assert outcome.exit_code == 1 and "violation" in (base / ".attest/ci-summary.md").read_text(encoding="utf-8")
    source.unlink()
    missing = cli.invoke(app, args)
    assert missing.exit_code == 1 and "source not found" in (base / ".attest/ci-summary.md").read_text(encoding="utf-8")
