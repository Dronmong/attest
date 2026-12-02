from attest.agents.session import bundle_for_existing
from attest.agents.spec import render_bundle
from attest.records import Clause, Contract, Param, Signature, Snapshot
from attest.store import Store


def test_spec_examples_use_approved_contracts_without_reading_their_source(tmp_path):
    store = Store(tmp_path)
    target = tmp_path / "target.py"
    source = 'def increment(x: int) -> int:\n    """Return the incremented value."""\n    return x + 927\n'
    target.write_text(source, encoding="utf-8")
    snapshot = Snapshot(path=str(target), function="increment", source=source).finalize()
    other = tmp_path / "other.py"
    other.write_text("SECRET_IMPLEMENTATION_MARKER = True\n", encoding="utf-8")

    for name, approved, out_type, lean in [
        ("increment", True, "int", "result == 782"),
        ("increment_once", True, "int", "result == value + 1"),
        ("unapproved", False, "int", "result == 451"),
        ("outside_type", True, "bool", "result == true"),
    ]:
        sig = Signature(function=name, params=[Param(name="value", py_type="int")], returns=out_type)
        cl = Clause(id="c1", english="Return the incremented value.", lean=lean)
        store.save_contract(Contract(function=name, signature=sig, post=[cl]).finalize(), approved, other)

    default, _ = bundle_for_existing(store, target, "increment", snapshot)
    enriched, _ = bundle_for_existing(store, target, "increment", snapshot, reuse_specs=True)
    prompt = render_bundle(enriched)
    assert default.hash != enriched.hash and len(enriched.approved_examples) == 1
    assert "result == value + 1" in prompt
    for unrelated in ("SECRET_IMPLEMENTATION_MARKER", "return x + 927", "782", "451", "outside_type"):
        assert unrelated not in prompt
    assert "Approved contracts for other functions" not in render_bundle(default)
