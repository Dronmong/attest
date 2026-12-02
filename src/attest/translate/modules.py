"""Static bindings for local, typed Python modules included in a source snapshot."""

from __future__ import annotations

import ast
import builtins
import sys
from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter
from pathlib import PurePosixPath

from ..pysource import SourceError, signature_of
from ..pytypes import UnsupportedType, parse_type
from ..records import Signature, Snapshot, sha
from ..sources import import_path, module_candidates


@dataclass
class ModuleFunction:
    path: str
    node: ast.FunctionDef
    signature: Signature


def is_package_marker(path: str, source: str) -> bool:
    if PurePosixPath(path).name != "__init__.py":
        return False
    return all(isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str)
               for node in ast.parse(source).body)


def project_bindings(snap: Snapshot, signature: Signature, unsupported: type[Exception]
                     ) -> tuple[dict[str, ModuleFunction], dict[str, dict[str, str]]]:
    files = {snap.entry: snap.source, **snap.modules}
    functions: dict[str, ModuleFunction] = {}
    bindings: dict[str, dict[str, str]] = {}
    definitions: dict[str, dict[str, str]] = {}
    trees = {}
    entry_names = {node.name for node in ast.parse(snap.source).body if isinstance(node, ast.FunctionDef)}
    for path, source in sorted(files.items()):
        root = PurePosixPath(path).parts[0].removesuffix(".py")
        if root in sys.stdlib_module_names:
            raise unsupported(f"local module {path} shadows the Python standard library")
        tree = ast.parse(source)
        trees[path] = tree
        names: dict[str, str] = {}
        definitions[path] = names
        for node in tree.body:
            if not isinstance(node, ast.FunctionDef):
                continue
            if node.name in names or node.name in vars(builtins) or node.name.startswith("__"):
                raise unsupported(f"{path} has an unsupported module binding for {node.name}")
            key = node.name if path == snap.entry else f"dep_{sha(path)}_{node.name}"
            if key in functions or (path != snap.entry and key in entry_names):
                raise unsupported(f"conflicting translated function name for {path}::{node.name}")
            names[node.name] = key
            try:
                actual = signature_of(source, node.name)
            except (SourceError, UnsupportedType):
                continue  # An untyped function is never a usable binding.
            if path == snap.entry and node.name == snap.function:
                expected = [(p.name, parse_type(p.py_type)) for p in signature.params]
                declared = [(p.name, parse_type(p.py_type)) for p in actual.params]
                if expected != declared or parse_type(signature.returns) != parse_type(actual.returns):
                    raise unsupported(f"{path}::{node.name} does not match the approved type signature")
            functions[key] = ModuleFunction(path, node, actual)

    def resolve(parts: tuple[str, ...]) -> str | None:
        if any(f"{'/'.join(parts[:i])}/__init__.py" not in files for i in range(1, len(parts))):
            return None
        return next((candidate for candidate in module_candidates(parts) if candidate in files), None)

    graph = TopologicalSorter()
    for path, tree in trees.items():
        names = dict(definitions[path])
        bindings[path] = names
        graph.add(path)
        owners = set(names)

        def bind(name: str, targets: dict[str, str]) -> None:
            if name in owners or name in vars(builtins) or name.startswith("__"):
                raise unsupported(f"{path} has an unsupported or repeated import binding for {name}")
            owners.add(name)
            names.update(targets)

        for node in tree.body:
            if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                continue
            if path.endswith("/__init__.py") or path == "__init__.py":
                raise unsupported(f"package initializer {path} needs to contain only a docstring or comments")
            if isinstance(node, ast.FunctionDef):
                _check_definition(node, path, unsupported)
                continue
            if isinstance(node, ast.ImportFrom):
                if node.level == 0 and node.module == "__future__" and all(a.name == "annotations" and not a.asname
                                                                          for a in node.names):
                    continue
                parts = import_path(node, path)
                target = resolve(parts)
                for alias in node.names:
                    name = alias.asname or alias.name
                    if target and alias.name in definitions[target]:
                        graph.add(path, target)
                        bind(name, {name: definitions[target][alias.name]})
                        continue
                    module = resolve((*parts, alias.name)) if target and target.endswith("/__init__.py") else None
                    if not module:
                        raise unsupported(f"{path} needs a local definition for {ast.unparse(node)}")
                    graph.add(path, module)
                    bind(name, {f"{name}.{local}": key for local, key in definitions[module].items()})
                continue
            if isinstance(node, ast.Import):
                for alias in node.names:
                    parts = tuple(alias.name.split("."))
                    target = resolve(parts)
                    if not target:
                        raise unsupported(f"{path} needs a local module for {alias.name}")
                    graph.add(path, target)
                    name = alias.asname or alias.name
                    bind(alias.asname or parts[0], {f"{name}.{local}": key for local, key in definitions[target].items()})
                continue
            raise unsupported(f"{path}:{node.lineno} has module-level code outside the translated subset")
    try:
        tuple(graph.static_order())
    except CycleError as e:
        raise unsupported("circular Python imports are outside the translated subset") from e
    return functions, bindings


def _check_definition(node: ast.FunctionDef, path: str, unsupported: type[Exception]) -> None:
    args = node.args
    defaults = [*args.defaults, *(d for d in args.kw_defaults if d is not None)]
    annotations = [node.returns, *(a.annotation for a in [*args.posonlyargs, *args.args, *args.kwonlyargs]),
                   *(a.annotation for a in (args.vararg, args.kwarg) if a is not None)]
    if (args.posonlyargs or node.decorator_list or getattr(node, "type_params", [])
            or any(not isinstance(d, ast.Constant) for d in defaults)
            or any(not _annotation(a) for a in annotations)):
        raise unsupported(f"{path}::{node.name} has positional-only arguments, a decorator, a type parameter, "
                          "or an executable default or annotation")


def _annotation(node: ast.expr | None) -> bool:
    if node is None:
        return True
    allowed_names = {"int", "bool", "str", "list", "tuple", "dict"}
    allowed_nodes = (ast.Load, ast.Subscript, ast.Tuple, ast.Constant, ast.Name)
    return all(isinstance(item, allowed_nodes) and (not isinstance(item, ast.Name) or item.id in allowed_names)
               for item in ast.walk(node))
