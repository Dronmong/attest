import json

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
