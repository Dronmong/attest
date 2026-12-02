"""Read-only baseline inputs for CI's optional behavior-preservation check."""

from __future__ import annotations

import json
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

from .evidence.engine import EvidenceConfig
from .pysource import SourceError
from .pytypes import UnsupportedType
from .records import Contract
from .refactor import RefactorResult, compare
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


def check_refactors(store: Store, base: str, cfg: EvidenceConfig, *, prove: bool) -> list[BaselineCheck]:
    """Keep the base contracts' domains even if the branch edited or removed those contracts."""
    root = store.repo
    revision = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}").strip()
    paths = _git(root, "ls-tree", "-r", "--name-only", "-z", revision, "--", ".attest/contracts").split("\0")
    out = []
    current = dict(store.approved_functions())
    with tempfile.TemporaryDirectory(prefix="attest-ci-baseline-") as tmp:
        for name in paths:
            pointer_path = PurePosixPath(name)
            if len(pointer_path.parts) != 4 or pointer_path.name != "approved.json":
                continue
            fn = pointer_path.parent.name
            pointer = json.loads(_git(root, "show", f"{revision}:{pointer_path}"))
            src = pointer.get("source") or ""
            row = BaselineCheck(fn, src or "unknown")
            target = (root / (current.get(fn) or src)).resolve()
            if (not src or Path(src).is_absolute() or not (root / src).resolve().is_relative_to(root)
                    or not target.is_relative_to(root) or not target.is_file()):
                row.problem = "Both source files must be available within the repository."
            else:
                try:
                    original = _git(root, "show", f"{revision}:{PurePosixPath(src)}")
                    if original == target.read_text(encoding="utf-8"):
                        continue
                    contract_path = pointer_path.with_name(f"{pointer['revision']}.json")
                    contract = Contract.model_validate_json(_git(root, "show", f"{revision}:{contract_path}"))
                    before = Path(tmp) / "before.py"
                    before.write_text(original, encoding="utf-8")
                    row.result = compare(store, before, target, fn, contract=contract, cfg=cfg, prove=prove)
                except (OSError, RuntimeError, SourceError, UnsupportedType, SyntaxError, ValueError) as e:
                    row.problem = str(e)
            out.append(row)
    return out
