"""The syntax gate.

Models never write whole Lean files. They contribute three kinds of text, each
inserted into a trusted template:

* `expr`    — a Bool expression (a contract clause)
* `tactics` — the body of a `by` block (a proof)
* `stmt`    — the statement of an auxiliary lemma

Lean can run arbitrary code while it elaborates a file (`#eval`, `run_tac`,
custom elaborators, ...). The gate rejects every construct that could do that,
start a new top-level command, or weaken what is being proved. It is
deliberately conservative: anything it does not recognise as plain term or
tactic syntax is rejected. Phase 4's sandbox is the second line of defence.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

# Tokens that can execute code at elaboration time, change the environment, or cheat.
FORBIDDEN_WORDS = {
    # code execution / metaprogramming
    "run_tac", "run_cmd", "run_elab", "run_meta", "by_elab", "elab", "elab_rules", "macro",
    "macro_rules", "syntax", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "initialize", "builtin_initialize", "unsafe", "IO", "EIO", "BaseIO", "ST", "unsafeIO",
    "unsafeBaseIO", "unsafeEIO", "dbg_trace", "dbgTrace", "dbgTraceIfShared", "implemented_by",
    "extern", "export", "meta", "eval", "evalExpr", "ofReduceBool", "reduceBool", "Lean",
    "System", "Elab", "Meta", "Tactic", "Macro", "Syntax", "MetaM", "TermElabM", "TacticM",
    "CoreM", "CommandElabM",
    # environment changes / new commands
    "import", "open", "export", "namespace", "section", "end", "variable", "universe",
    "def", "theorem", "lemma", "abbrev", "instance", "structure", "class", "inductive",
    "mutual", "axiom", "axioms", "opaque", "example", "attribute", "deriving", "set_option",
    "local", "scoped", "private", "protected", "noncomputable", "partial", "where",
    # cheating
    "sorry", "admit", "native_decide", "decide_cbv", "Classical", "choice", "propext_hack",
    "sorryAx", "lcProof", "trustCompiler", "Quot",
}

# Character sequences that are never needed in clauses or ordinary proofs.
FORBIDDEN_SEQUENCES = ["#", "@[", "`(", "$(", "%[", "‹", "⟪", "\\x", "/-!", "--!"]

IDENT = re.compile(r"[A-Za-z_À-ɏͰ-Ͽἀ-῿][A-Za-z0-9_'!?À-ɏͰ-Ͽ₀-ₜἀ-῿]*")


@dataclass
class GateError(Exception):
    reason: str

    def __str__(self) -> str:
        return self.reason


def _strip_comments(text: str) -> str:
    # Remove line comments and (non-nested) block comments so they cannot hide tokens
    # from humans; the forbidden-sequence scan below still runs on the original text.
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def _words(text: str) -> set[str]:
    words: set[str] = set()
    for m in IDENT.finditer(text):
        for part in m.group(0).split("."):
            if part:
                words.add(part)
    return words


def check(text: str, kind: str) -> None:
    """Raise GateError if `text` may not be placed in a template of the given kind."""
    if kind not in ("expr", "tactics", "stmt"):
        raise ValueError(kind)
    if len(text) > 20000:
        raise GateError("text is too long")
    if "\x00" in text or "\r" in text.replace("\r\n", "\n"):
        raise GateError("control characters are not allowed")
    for seq in FORBIDDEN_SEQUENCES:
        if seq in text:
            raise GateError(f"`{seq}` is not allowed")
    if "«" in text or "»" in text:
        raise GateError("quoted identifiers («…») are not allowed")
    body = _strip_comments(text)
    if "/-" in body or "-/" in body:
        raise GateError("unbalanced block comment")
    bad = sorted(_words(body) & FORBIDDEN_WORDS)
    if bad:
        raise GateError(f"forbidden word{'s' if len(bad) > 1 else ''}: {', '.join(bad)}")
    if kind in ("expr", "stmt"):
        if "\n\n" in text.strip():
            raise GateError("blank lines are not allowed inside an expression")
        if re.search(r"(^|[^A-Za-z_])by($|[^A-Za-z_'])", body):
            raise GateError("`by` blocks are not allowed inside contract expressions")
    if kind == "tactics":
        # Every line will be indented under `by`; a line that starts a command is rejected above.
        pass


def indent(text: str, n: int) -> str:
    pad = " " * n
    return "\n".join(pad + line if line.strip() else "" for line in text.strip("\n").splitlines())


LEAN_KEYWORDS = {
    "at", "by", "do", "else", "end", "fun", "have", "if", "in", "let", "match", "show", "then",
    "with", "from", "for", "unless", "return", "where", "deriving", "instance", "structure",
    "class", "open", "namespace", "section", "theorem", "def", "example", "variable", "universe",
    "Type", "Prop", "Sort", "mut", "break", "continue", "try", "catch", "finally", "nomatch",
    "nofun", "suffices", "calc", "obtain", "intro", "using", "λ", "forall", "exists", "this",
}


def lean_ident(name: str) -> str:
    """A Python identifier as a Lean identifier (renamed if it clashes with a keyword)."""
    if name in LEAN_KEYWORDS:
        return name + "_"
    return name
