"""Save and inspect a Git patch for the exact target file checked by a workspace build."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory

from .records import Contract, Decision, Result, Snapshot
from .sources import snapshot_of


def _digest(contents: bytes) -> str:
    return hashlib.sha256(contents).hexdigest()


def _workspace_snapshot(workspace: Path, path: Path, function: str, candidate: str) -> Snapshot:
    def read(file: Path) -> str | None:
        if file == path:
            return candidate
        return file.read_text(encoding="utf-8") if file.is_file() and file.resolve() == file else None

    return snapshot_of(path, function, boundary=workspace, read=read)


def save(run: Path, target: str, baseline: bytes, snapshot: Snapshot, decisions: list[Decision], *,
         workspace: Path | None = None) -> Path | None:
    checked = Path(snapshot.path).read_bytes()
    if checked.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n") != snapshot.source:
        raise ValueError("the coding worktree changed after the checked snapshot was captured")
    if workspace is not None:
        target_path = (workspace / target).resolve()
        current = _workspace_snapshot(workspace, target_path, snapshot.function, snapshot.source)
        if current.revision != snapshot.revision:
            raise ValueError("the checked candidate depends on local Python files that differ from the workspace")
    # Match the checkout's line endings so the patch omits unchanged lines and works with core.autocrlf.
    without_crlf = baseline.replace(b"\r\n", b"")
    if len(without_crlf) != len(baseline) and b"\r" not in without_crlf and b"\n" not in without_crlf:
        checked = snapshot.source.replace("\n", "\r\n").encode("utf-8")
    elif b"\n" in baseline and b"\r" not in baseline:
        checked = snapshot.source.encode("utf-8")
    patch = run / "candidate.patch"
    patch_hash = None
    if baseline != checked:
        with TemporaryDirectory(prefix="attest-patch-") as tmp:
            scratch = Path(tmp)
            for side, data in (("a", baseline), ("b", checked)):
                path = scratch / side / target
                path.parent.mkdir(parents=True)
                path.write_bytes(data)
            diff = subprocess.run(["git", "-c", "core.autocrlf=false", "diff", "--no-index", "--no-prefix",
                                   "--no-color", "--no-ext-diff", "--no-textconv", "--binary", "--", "a", "b"],
                                  cwd=scratch, capture_output=True, timeout=30)
        if diff.returncode != 1 or not diff.stdout:
            raise ValueError(diff.stderr.decode("utf-8", errors="replace").strip() or "Git could not generate a patch")
        patch.write_bytes(diff.stdout)
        patch_hash = _digest(diff.stdout)
    (run / "candidate.py").write_bytes(checked)
    decisions_bytes = json.dumps([d.model_dump(mode="json") for d in decisions], indent=2).encode("utf-8")
    (run / "decisions.json").write_bytes(decisions_bytes)
    manifest = {"target": target, "base_sha256": _digest(baseline), "candidate_sha256": _digest(checked),
                "patch_sha256": patch_hash,
                "decisions_sha256": _digest(decisions_bytes)}
    manifest["local_modules"] = sorted(snapshot.modules)
    (run / "handoff.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return patch if patch_hash else None


def inspect(run: Path, workspace: Path) -> dict:
    """Compare the working file with the build baseline, without applying the patch."""
    manifest = json.loads((run / "handoff.json").read_text(encoding="utf-8"))
    target = PurePosixPath(manifest["target"])
    workspace = workspace.resolve()
    path = (workspace / target).resolve()
    if target.is_absolute() or ".." in target.parts or not path.is_relative_to(workspace):
        raise ValueError("the handoff target is outside the workspace")

    result = Result.model_validate_json((run / "result.json").read_text(encoding="utf-8"))
    contract_path = run / "contract.json"
    contract = Contract.model_validate_json(contract_path.read_text(encoding="utf-8"))
    if contract.finalize().revision != result.contract_revision or contract.function != result.function:
        raise ValueError("the saved contract does not match the check result")
    candidate = run / "candidate.py"
    patch = run / "candidate.patch"
    decisions = run / "decisions.json"
    if (_digest(candidate.read_bytes()) != manifest["candidate_sha256"]
            or _digest(decisions.read_bytes()) != manifest["decisions_sha256"]
            or (manifest["patch_sha256"] and _digest(patch.read_bytes()) != manifest["patch_sha256"])):
        raise ValueError("a saved handoff artifact differs from the build")

    source = candidate.read_text(encoding="utf-8")
    files = manifest.get("local_modules")
    dependencies_changed = False
    if files is not None:
        revision = _workspace_snapshot(workspace, path, result.function, source)
        dependencies_changed = revision.revision != result.source_revision or sorted(revision.modules) != files
    elif Snapshot(path=str(candidate), function=result.function, source=source).finalize().revision != result.source_revision:
        raise ValueError("the saved candidate does not match the checked source revision")

    current = path.read_bytes() if path.is_file() else None
    problem = ""
    if dependencies_changed:
        status = "stale"
        problem = "A local Python dependency differs from the checked candidate."
    elif current is not None and _digest(current) == manifest["base_sha256"]:
        status = "matches-base" if manifest["patch_sha256"] else "unchanged"
        if manifest["patch_sha256"]:
            check = subprocess.run(["git", "--work-tree", str(workspace), "apply", "--check", str(patch.resolve())], cwd=workspace,
                                   capture_output=True, timeout=30)
            if check.returncode:
                status = "blocked"
                problem = check.stderr.decode("utf-8", errors="replace").strip()
    elif current is not None and _digest(current) == manifest["candidate_sha256"]:
        status = "already-applied"
    else:
        status = "stale"
        problem = "The target file differs from the one copied at the start of the build."
    return {"status": status, "target": target.as_posix(),
            "patch_path": str(patch) if manifest["patch_sha256"] and not dependencies_changed else None,
            "contract_path": str(contract_path), "decisions_path": str(decisions),
            "source_revision": result.source_revision, "contract_revision": result.contract_revision,
            "contract_approved": result.contract_approved, "verdict": result.verdict, "problem": problem}
