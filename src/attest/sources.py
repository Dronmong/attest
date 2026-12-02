"""Capture local Python imports without executing the source being checked."""

from __future__ import annotations

import ast
import sys
from collections.abc import Callable
from pathlib import Path, PurePosixPath

from .records import Snapshot


def import_path(node: ast.ImportFrom, entry: str) -> tuple[str, ...]:
    if not node.level:
        return tuple((node.module or "").split("."))
    package = PurePosixPath(entry).parts[:-1]
    if node.level > len(package):
        return ()
    parts = tuple(node.module.split(".")) if node.module else ()
    return (*package[:len(package) - node.level + 1], *parts)


def module_candidates(parts: tuple[str, ...]) -> tuple[str, ...]:
    if not parts or any(not part.isidentifier() for part in parts) or parts[0] in sys.builtin_module_names:
        return ()
    name = "/".join(parts)
    return (f"{name}/__init__.py", f"{name}.py")


def snapshot_of(path: Path, function: str, label: str = "", *, boundary: Path | None = None,
                read: Callable[[Path], str | None] | None = None) -> Snapshot:
    path = path.resolve() if read is None else path.absolute()
    boundary = boundary.resolve() if boundary is not None and path.is_relative_to(boundary.resolve()) else None

    def read_local(file: Path) -> str | None:
        if read is not None:
            return read(file)
        if file.is_file() and file.resolve() == file:
            return file.read_text(encoding="utf-8")
        return None

    source = read_local(path)
    if source is None:
        raise FileNotFoundError(path)
    snapshot = Snapshot(path=str(path), function=function, source=source, label=label or "working tree")
    root = path.parent
    while root != boundary and root != root.parent and read_local(root / "__init__.py") is not None:
        root = root.parent
    entry = path.relative_to(root).as_posix()
    if any(not part.isidentifier() for part in (*PurePosixPath(entry).parts[:-1], path.stem)):
        return snapshot.finalize()

    def load_project(root: Path, entry: str) -> dict[str, str]:
        files = {entry: source}
        pending = [entry]

        def load(name: str) -> bool:
            if name not in files:
                text = read_local(root / name)
                if text is None:
                    return False
                files[name] = text
                pending.append(name)
            return True

        def load_import(parts: tuple[str, ...]) -> None:
            for candidate in module_candidates(parts):
                if load(candidate):
                    break
            for i in range(1, len(parts)):
                load(f"{'/'.join(parts[:i])}/__init__.py")

        for i in range(1, len(PurePosixPath(entry).parts)):
            load(f"{'/'.join(PurePosixPath(entry).parts[:i])}/__init__.py")
        while pending:
            name = pending.pop()
            try:
                tree = ast.parse(files[name])
            except SyntaxError:
                continue  # The ordinary verifier reports syntax errors.
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        load_import(tuple(alias.name.split(".")))
                elif isinstance(node, ast.ImportFrom):
                    parts = import_path(node, name)
                    if parts:
                        load_import(parts)
                        for alias in node.names:
                            if alias.name != "*":
                                load_import((*parts, alias.name))
        return {name: text for name, text in files.items() if name != entry}

    modules = load_project(root, entry)
    if not modules and boundary is not None and root != boundary:
        project_entry = path.relative_to(boundary).as_posix()
        if all(part.isidentifier() for part in PurePosixPath(project_entry).parts[:-1]):
            modules = load_project(boundary, project_entry)
            if modules:
                entry = project_entry
    if modules:
        snapshot = Snapshot(path=str(path), function=function, source=source, label=snapshot.label,
                            entry=entry, modules=modules)
    return snapshot.finalize()
