"""Read-only baseline inputs for CI's optional behavior-preservation check."""

from __future__ import annotations

import json
import subprocess
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

from .evidence.engine import EvidenceConfig
from .pysource import SourceError
from .pytypes import UnsupportedType
from .records import Contract, Result
from .refactor import RefactorResult, compare
from .sources import snapshot_of
from .store import Store


def _git(repo: Path, *args: str) -> str:
    run = subprocess.run(["git", *args], cwd=repo, capture_output=True, encoding="utf-8", errors="replace")
    if run.returncode:
        raise ValueError(run.stderr.strip() or "Git could not read the refactor baseline")
    return run.stdout


@dataclass
class BaselineCheck:
    function: str
    source: str
    result: RefactorResult | None = None
    problem: str = ""


def markdown_cell(value: object) -> str:
    from html import escape
    return escape(" ".join(str(value).splitlines())).replace("|", "&#124;")


def evidence_summary(result: Result) -> str:
    tests = result.tests
    parts = [f"Python checks: {sum(t.failed for t in tests)} failures across {sum(t.cases for t in tests)} cases."]
    translation = result.translation
    if translation:
        parts.append(f"CPython/Lean agreement: {translation.agreed}/{translation.cases}.")
    elif result.unsupported:
        parts.append("Translation unavailable. " + " ".join(result.unsupported))
    else:
        parts.append("No translation comparison.")
    if result.proofs:
        parts.append("Lean: " + ", ".join(f"`{p.clause_id}` {p.status}" for p in result.proofs) + ".")
        helpers = sorted({f"{h.source + '::' if h.source else ''}{h.function}.{h.clause_id} ({h.contract_revision})"
                          for p in result.proofs for h in p.checked_helpers})
        if helpers:
            parts.append("Checked helper clauses: " + ", ".join(helpers) + ".")
    else:
        parts.append("No Lean proof results.")
    return markdown_cell(" ".join(parts))


def check_refactors(store: Store, base: str, cfg: EvidenceConfig, *, prove: bool) -> list[BaselineCheck]:
    """Keep the base contracts' domains even if the branch edited or removed those contracts."""
    root = store.repo
    revision = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}").strip()
    paths = _git(root, "ls-tree", "-r", "--name-only", "-z", revision, "--", ".attest/contracts").split("\0")
    out = []
    current = dict(store.approved_functions())
    entries = _git(root, "ls-tree", "-r", "-z", revision).split("\0")
    python_files = set()
    for line in filter(None, entries):
        meta, path = line.split("\t", 1)
        if meta.startswith(("100644 blob ", "100755 blob ")) and path.endswith(".py"):
            python_files.add(path)

    def read_baseline(file: Path) -> str | None:
        path = file.relative_to(root).as_posix()
        return _git(root, "show", f"{revision}:{path}") if path in python_files else None

    for name in paths:
        pointer_path = PurePosixPath(name)
        if len(pointer_path.parts) != 4 or pointer_path.name != "approved.json":
            continue
        fn = pointer_path.parent.name
        pointer = json.loads(_git(root, "show", f"{revision}:{pointer_path}"))
        src = pointer.get("source") or ""
        row = BaselineCheck(fn, src or "unknown")
        target = (root / (current.get(fn) or src)).resolve()
        if (not src or Path(src).is_absolute() or ".." in Path(src).parts
                or not target.is_relative_to(root) or not target.is_file()):
            row.problem = "Both source files must be available within the repository."
        else:
            try:
                before = root / src
                old = snapshot_of(before, fn, boundary=root, read=read_baseline)
                new = snapshot_of(target, fn, boundary=root)
                if old.revision == new.revision:
                    continue
                contract_path = pointer_path.with_name(f"{pointer['revision']}.json")
                contract = Contract.model_validate_json(_git(root, "show", f"{revision}:{contract_path}"))
                row.result = compare(store, before, target, fn, contract=contract, cfg=cfg, prove=prove,
                                     snapshots=(old, new))
            except (OSError, RuntimeError, SourceError, UnsupportedType, SyntaxError, ValueError) as e:
                row.problem = str(e)
        out.append(row)
    return out
