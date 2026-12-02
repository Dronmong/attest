"""Replayable certificates.

A certificate directory holds the frozen artifacts and the proof scripts. Replay
never trusts stored Lean files: it re-renders every proof file from the frozen
contract, the frozen model, and the stored tactic text, checks all hashes, and
recompiles in a fresh directory with the pinned toolchain.
"""

from __future__ import annotations

import json
import shutil
import tempfile
import zipfile
from dataclasses import dataclass, field
from pathlib import Path

from ..evidence.engine import Evidence, EvidenceConfig
from ..lean import prover, toolchain
from ..lean.templates import Assumption, Lemma, ProofAttempt
from ..records import Contract, LeanModel, Result, Snapshot


REPLAY_FILES = ("manifest.json", "contract.json", "model.json", "source.py", "proofs.json", "assumptions.json",
                "cases.jsonl", "modules.json")
ARCHIVE_FILES = (*REPLAY_FILES, "lean-toolchain", "README.md")


def write_certificate(dest: Path, result: Result, contract: Contract, model: LeanModel | None,
                      snapshot: Snapshot, proofs: dict[str, ProofAttempt], cases: list[list],
                      assumptions: list[Assumption] = ()) -> Path:
    if dest.exists():
        shutil.rmtree(dest)
    (dest / "proofs").mkdir(parents=True)
    (dest / "source.py").write_text(snapshot.source, encoding="utf-8")
    if snapshot.entry:
        (dest / "modules.json").write_text(json.dumps({"entry": snapshot.entry, "modules": snapshot.modules}, indent=2),
                                           encoding="utf-8")
    (dest / "contract.json").write_text(contract.model_dump_json(indent=2), encoding="utf-8")
    if model:
        (dest / "model.json").write_text(model.model_dump_json(indent=2), encoding="utf-8")
    (dest / "lean-toolchain").write_text(toolchain.toolchain_name() + "\n", encoding="utf-8")
    shutil.copytree(toolchain.lean_project() / "Attest", dest / "library" / "Attest")
    shutil.copy(toolchain.lean_project() / "Attest.lean", dest / "library" / "Attest.lean")
    proof_meta = {}
    for cid, att in proofs.items():
        proof_meta[cid] = {"tactics": att.tactics,
                           "lemmas": [{"name": l.name, "statement": l.statement, "tactics": l.tactics} for l in att.lemmas],
                           "assumptions": [{"id": a.id, "statement": a.statement} for a in att.assumptions]}
        if model:
            from ..lean.templates import proof_file
            (dest / "proofs" / f"{cid}.lean").write_text(proof_file(contract, model, att, assumptions), encoding="utf-8")
    (dest / "proofs.json").write_text(json.dumps(proof_meta, indent=2), encoding="utf-8")
    (dest / "assumptions.json").write_text(json.dumps([a.__dict__ for a in assumptions], indent=2), encoding="utf-8")
    with (dest / "cases.jsonl").open("w", encoding="utf-8") as f:
        for a in cases:
            f.write(json.dumps(a) + "\n")
    manifest = {
        "function": contract.function,
        "contract_revision": contract.revision,
        "model_revision": model.revision if model else None,
        "model_provenance": model.provenance if model else None,
        "source_revision": snapshot.revision,
        "lean_toolchain": toolchain.toolchain_name(),
        "lean_library": toolchain.library_hash(),
        "proved": [p.clause_id for p in result.proofs if p.status in ("proved", "proved-assuming")],
        "verdict": result.verdict,
        "replay": f"attest replay {dest}",
    }
    (dest / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    (dest / "README.md").write_text(
        f"# Attest certificate: {contract.function}\n\n"
        f"Replay with `attest replay {dest.name}` from the repository root. Replay re-renders every proof\n"
        "from the frozen contract and model, checks every hash, and recompiles with the pinned toolchain.\n",
        encoding="utf-8")
    return dest


@dataclass
class ReplayReport:
    ok: bool
    lines: list[str] = field(default_factory=list)


def pack(cert: Path, destination: Path) -> None:
    """Write a portable ZIP containing a certificate directory's standard artifacts."""
    cert = cert.resolve()
    if not cert.is_dir() or not (cert / "manifest.json").is_file():
        raise ValueError(f"not an Attest certificate directory: {cert}")
    files = [cert / name for name in ARCHIVE_FILES if (cert / name).is_file()]
    files += sorted(p for part in ("proofs", "library") for p in (cert / part).rglob("*.lean") if p.is_file())
    if any(not p.resolve().is_relative_to(cert) for p in files):
        raise ValueError("a certificate artifact points outside the certificate directory")
    with tempfile.TemporaryDirectory(dir=destination.resolve().parent) as tmp:
        staged = Path(tmp) / "certificate.zip"
        with zipfile.ZipFile(staged, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for item in files:
                archive.write(item, item.relative_to(cert).as_posix())
        destination.hardlink_to(staged)


def replay(cert: Path, build_root: Path, *, registry_root: Path | None = None,
           strict_translation: bool = False) -> ReplayReport:
    """Replay a directory or ZIP against the local pinned toolchain and Lean library."""
    cert = cert.resolve()
    registry_root = registry_root or next((p for p in cert.parents if p.name == ".attest"), None)
    try:
        if cert.is_dir():
            return _replay_directory(cert, build_root, registry_root, strict_translation)
        with zipfile.ZipFile(cert) as archive, tempfile.TemporaryDirectory(prefix="attest-certificate-") as tmp:
            entries = [entry for entry in archive.infolist() if entry.filename in REPLAY_FILES]
            if len({e.filename for e in entries}) != len(entries):
                raise ValueError("duplicate replay artifacts in the certificate archive")
            if sum(e.file_size for e in entries) > 64 * 1024**2:
                raise ValueError("replay artifacts exceed the 64 MiB archive limit")
            # Only named replay inputs are materialized; archive paths and permissions are never applied.
            for entry in entries:
                if entry.is_dir() or entry.flag_bits & 1:
                    raise ValueError(f"expected a file for {entry.filename}")
                with archive.open(entry) as src, (Path(tmp) / entry.filename).open("wb") as dest:
                    shutil.copyfileobj(src, dest)
            return _replay_directory(Path(tmp), build_root, registry_root, strict_translation)
    except (KeyError, OSError, ValueError, zipfile.BadZipFile) as e:
        return ReplayReport(ok=False, lines=[f"✗ invalid or unreadable certificate: {e}"])


def _replay_directory(cert: Path, build_root: Path, registry_root: Path | None, strict_translation: bool) -> ReplayReport:
    rep = ReplayReport(ok=True)

    def fail(msg):
        rep.ok = False
        rep.lines.append("✗ " + msg)

    man = json.loads((cert / "manifest.json").read_text(encoding="utf-8"))
    contract = Contract.model_validate_json((cert / "contract.json").read_text(encoding="utf-8"))
    rev = contract.revision
    if contract.finalize().revision != rev or rev != man["contract_revision"]:
        fail("contract hash does not match the manifest")
    else:
        rep.lines.append(f"✓ contract revision {rev}")
    model = None
    if (cert / "model.json").exists():
        model = LeanModel.model_validate_json((cert / "model.json").read_text(encoding="utf-8"))
        mrev = model.revision
        if model.finalize().revision != mrev or mrev != man["model_revision"]:
            fail("model hash does not match the manifest")
        else:
            rep.lines.append(f"✓ model revision {mrev} ({model.provenance})")
    elif man["model_revision"] or man["proved"]:
        fail("the certificate is missing the Lean model")
    src = (cert / "source.py").read_text(encoding="utf-8")
    bundle = json.loads((cert / "modules.json").read_text(encoding="utf-8")) if (cert / "modules.json").is_file() else {}
    snap = Snapshot(path="source.py", function=contract.function, source=src,
                    entry=bundle.get("entry", ""), modules=bundle.get("modules", {})).finalize()
    if snap.revision != man["source_revision"] or (model is not None and model.source_revision != snap.revision):
        fail("source hash does not match the manifest")
    else:
        rep.lines.append(f"✓ source revision {snap.revision}")
    if toolchain.toolchain_name() != man["lean_toolchain"]:
        fail(f"toolchain differs: certificate {man['lean_toolchain']}, local {toolchain.toolchain_name()}")
    if toolchain.library_hash() != man["lean_library"]:
        fail("the Attest Lean library differs from the one the certificate was made with")
    if not rep.ok:
        return rep
    if strict_translation:
        from ..pytypes import UnsupportedType
        from ..translate import py2lean

        if model is None or model.provenance != "py2lean":
            fail("strict translation replay requires a deterministic py2lean model")
            return rep
        try:
            regenerated = py2lean.translate_snapshot(snap, contract.signature)
        except (py2lean.Unsupported, UnsupportedType, SyntaxError) as e:
            fail(f"the current translator could not regenerate this model: {e}")
            return rep
        if model.source_revision != snap.revision or regenerated.text != model.text:
            fail("the frozen model differs from the current deterministic translation of the frozen source")
            return rep
        rep.lines.append("✓ regenerated the same Lean model from the frozen Python source")
    proofs = json.loads((cert / "proofs.json").read_text(encoding="utf-8"))
    assumptions = [Assumption(**a) for a in json.loads((cert / "assumptions.json").read_text(encoding="utf-8"))]
    if model:
        for cid in man["proved"]:
            p = proofs[cid]
            used = assumptions or [Assumption(**a) for a in p.get("assumptions", [])]
            att = ProofAttempt(cid, p["tactics"], [Lemma(**l) for l in p["lemmas"]], used)
            discharge_tactics = {}
            if used and registry_root is not None:
                from ..assumptions import Registry, matching_discharge
                reg = Registry(registry_root)
                refuted = False
                for a in used:
                    rec = reg.get(a.id)
                    if rec is None or rec.statement != a.statement:
                        continue
                    if rec.status == "refuted":
                        fail(f"{cid}: relies on assumption {a.id}, which has since been refuted")
                        refuted = True
                        break
                    proof = matching_discharge(rec, a.statement)
                    if proof is not None:
                        discharge_tactics[a.id] = proof
                if refuted:
                    continue
            if discharge_tactics:
                from ..lean import gate, templates
                try:
                    text, remaining = templates.discharged_proof_file(contract, model, att, discharge_tactics)
                    discharged = prover.audit_text(text, f"AttestTask.{cid}_discharged", build_root / "replay",
                                                   tag=cid, timeout=60)
                except gate.GateError:
                    discharged = None
                if discharged and discharged.ok:
                    level = "L4A" if remaining else "L4"
                    extra = f" assuming {', '.join(a.id for a in remaining)}" if remaining else ""
                    rep.lines.append(f"✓ {cid}: {level} kernel-checked{extra} after discharge of "
                                     f"{', '.join(discharge_tactics)}")
                    continue
                rep.lines.append(f"! {cid}: recorded discharge did not recheck. Replaying the original conditional proof.")
            oc = prover.check_attempt(contract, model, att, build_root / "replay", assumptions)
            if oc.ok:
                extra = f"; ASSUMING {', '.join(a.id for a in used)}" if used else ""
                rep.lines.append(f"✓ {cid}: kernel-checked in a fresh process; axioms: {', '.join(oc.axioms) or 'none'}{extra}")
            else:
                fail(f"{cid}: {oc.rejected or oc.errors[:400]}")
    # Re-run the Python side.
    cases = [json.loads(l) for l in (cert / "cases.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    if cases:
        ev = Evidence(contract, cert / "source.py", model, build_root / "replay", EvidenceConfig(), snapshot=snap)
        res = ev.evaluate(cases)
        bad = [r for r in res if ev.failure_of(r)]
        if bad:
            fail(f"{len(bad)} of {len(cases)} replayed Python cases fail the contract")
        else:
            rep.lines.append(f"✓ {len(cases)} Python cases replayed against the contract")
        tc = ev.translation_check()
        if tc and tc.agreed != tc.cases:
            fail(f"model and Python disagree on {tc.cases - tc.agreed} replayed cases")
        elif tc:
            rep.lines.append(f"✓ model matched CPython on {tc.agreed} replayed cases")
    return rep
