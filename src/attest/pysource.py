"""Reading Python source: signatures, docstrings, and implementation-free views."""

from __future__ import annotations

import ast
from pathlib import Path

from .pytypes import PyType, UnsupportedType, parse_type
from .records import Param, Signature


class SourceError(Exception):
    pass


def find_function(source: str, name: str) -> ast.FunctionDef:
    tree = ast.parse(source)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == name:
            return node
    raise SourceError(f"no top-level function `{name}`")


def record_types(tree: ast.Module) -> dict[str, PyType]:
    """Find simple frozen dataclasses in declaration order."""
    bare, modules = set(), set()
    rebound = set()
    for node in tree.body:
        if isinstance(node, ast.ImportFrom):
            for name in node.names:
                alias = name.asname or name.name
                if node.module == "dataclasses" and node.level == 0 and name.name == "dataclass":
                    bare.add(alias)
                else:
                    rebound.add(alias)
        elif isinstance(node, ast.Import):
            for name in node.names:
                if name.name == "dataclasses":
                    modules.add(name.asname or name.name)
                else:
                    rebound.add(name.asname or name.name.split(".", 1)[0])
        elif isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            rebound.update(t.id for target in targets for t in ast.walk(target)
                           if isinstance(t, ast.Name) and isinstance(t.ctx, ast.Store))

    declared: dict[str, PyType] = {}
    names = [node.name for node in tree.body if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef))]
    bare.difference_update(rebound | set(names))
    modules.difference_update(rebound | set(names))
    for node in tree.body:
        if not isinstance(node, ast.ClassDef) or node.bases or node.keywords or len(node.decorator_list) != 1:
            continue
        if node.name in rebound or names.count(node.name) != 1:
            continue
        decorator = node.decorator_list[0]
        if not isinstance(decorator, ast.Call) or decorator.args or len(decorator.keywords) != 1:
            continue
        fn, option = decorator.func, decorator.keywords[0]
        recognized = ((isinstance(fn, ast.Name) and fn.id in bare)
                      or (isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name)
                          and fn.value.id in modules and fn.attr == "dataclass"))
        if not recognized or option.arg != "frozen" or not isinstance(option.value, ast.Constant) or option.value.value is not True:
            continue
        fields = node.body[1:] if ast.get_docstring(node) else node.body
        if not fields or any(not isinstance(f, ast.AnnAssign) or not isinstance(f.target, ast.Name)
                             or f.value is not None for f in fields):
            continue
        try:
            types = tuple(parse_type(f.annotation, declared) for f in fields)
        except (UnsupportedType, SyntaxError):
            continue
        field_names = tuple(f.target.id for f in fields)
        if len(set(field_names)) == len(field_names) and not any(n.startswith("__") for n in field_names):
            declared[node.name] = PyType("record", types, node.name, field_names)
    return declared


def signature_of(source: str, name: str, *, aliases: dict[str, PyType] | None = None) -> Signature:
    fn = find_function(source, name)
    aliases = record_types(ast.parse(source)) if aliases is None else aliases

    def annotation(node: ast.expr) -> str:
        t = parse_type(node, aliases)
        return t.annotation() if t.contains_record else ast.unparse(node)

    params = []
    for a in fn.args.args:
        if a.annotation is None:
            raise SourceError(f"parameter `{a.arg}` of `{name}` needs a type annotation")
        t = annotation(a.annotation)
        params.append(Param(name=a.arg, py_type=t))
    if fn.args.vararg or fn.args.kwarg or fn.args.kwonlyargs:
        raise SourceError(f"`{name}` uses *args/**kwargs/keyword-only arguments, which are not supported yet")
    if fn.returns is None:
        raise SourceError(f"`{name}` needs a return type annotation")
    ret = annotation(fn.returns)
    return Signature(function=name, params=params, returns=ret)


def docstring_of(source: str, name: str) -> str:
    return ast.get_docstring(find_function(source, name)) or ""


def stub_of(source: str, name: str) -> str:
    """The function with its body replaced by `...` (signature and docstring only)."""
    fn = find_function(source, name)
    doc = ast.get_docstring(fn)
    stub = ast.FunctionDef(name=fn.name, args=fn.args, body=[], decorator_list=[], returns=fn.returns,
                           type_params=[])
    stub.body = ([ast.Expr(ast.Constant(doc))] if doc else []) + [ast.Expr(ast.Constant(...))]
    return ast.unparse(ast.fix_missing_locations(ast.Module(body=[stub], type_ignores=[])))


def _calls(node: ast.AST, name: str) -> bool:
    for n in ast.walk(node):
        if isinstance(n, ast.Call):
            f = n.func
            if (isinstance(f, ast.Name) and f.id == name) or (isinstance(f, ast.Attribute) and f.attr == name):
                return True
    return False


def tests_mentioning(repo: Path, name: str, exclude: Path | None = None, limit: int = 4) -> list[str]:
    """Developer-written tests that call the function (intent evidence)."""
    found = []
    for p in sorted(repo.rglob("test*.py")):
        if any(part in (".attest", ".venv", "site-packages", "node_modules") for part in p.parts):
            continue
        if exclude and p.resolve() == exclude.resolve():
            continue
        try:
            src = p.read_text(encoding="utf-8")
            tree = ast.parse(src)
        except (OSError, SyntaxError, UnicodeDecodeError):
            continue
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name.startswith("test") and _calls(node, name):
                found.append(ast.unparse(node))
                if len(found) >= limit:
                    return found
    return found


TRIVIAL = {"return", "else:", "pass", "continue", "break", "..."}


def body_fingerprints(source: str, name: str) -> list[str]:
    """Distinctive normalised lines of the function body (used to detect leaks into the evidence)."""
    fn = find_function(source, name)
    body = fn.body[1:] if ast.get_docstring(fn) else fn.body
    lines = []
    for stmt in body:
        for line in ast.unparse(stmt).splitlines():
            norm = " ".join(line.split())
            if len(norm) >= 10 and norm not in TRIVIAL:
                lines.append(norm)
    return lines


def leaks(text: str, fingerprints: list[str]) -> list[str]:
    flat = " ".join(text.split())
    return [f for f in fingerprints if f in flat]
