"""Compact terminal rendering of results (one line per evidence item)."""

from __future__ import annotations

from rich.console import Console
from rich.text import Text

from ..pytypes import parse_type, show, show_args
from ..records import Contract, Result

import sys

for _s in (sys.stdout, sys.stderr):
    try:
        _s.reconfigure(encoding="utf-8", errors="replace")  # Windows consoles default to cp1252
    except (AttributeError, ValueError):
        pass

console = Console(highlight=False, soft_wrap=True, legacy_windows=False)

LEVEL_NAME = {"L1": "Named examples", "L2": "Random tests", "L3": "Exhaustive", "L4A": "Proof*", "L4": "Proof"}


def rule(title: str) -> None:
    console.print(Text(f"{title} ", style="bold") + Text("─" * max(4, 66 - len(title)), style="dim"))


def contract(c: Contract, approved: bool | None = None) -> None:
    state = "" if approved is None else ("approved" if approved else "draft")
    console.print(f"  [bold]Intent[/bold] [dim](contract {c.revision}{', ' + state if state else ''}; drafted by {c.drafted_by})[/dim]")
    for cl in c.pre:
        console.print(f"    • [cyan]assumes[/cyan] {cl.english}  [dim]{cl.id} · {cl.source}[/dim]")
    for cl in c.post:
        console.print(f"    • {cl.english}  [dim]{cl.id} · {cl.source}[/dim]")
    for cl in c.pre + c.post:
        console.print(Text(f"      {cl.id}: {cl.lean}", style="dim"))


def result(r: Result, c: Contract) -> None:
    types = [parse_type(p.py_type) for p in c.signature.params]
    verdict_style = {"verified": "bold green", "violation": "bold red", "tested": "bold yellow",
                     "open": "bold yellow", "unsupported": "bold magenta", "error": "bold red"}[r.verdict]
    console.print(f"  [{verdict_style}]{r.verdict.upper()}[/{verdict_style}]  {r.summary}")
    for t in r.tests:
        mark = "[red]✗[/red]" if t.failed else "[green]✓[/green]"
        extra = f", {t.out_of_domain} outside the domain" if t.out_of_domain else ""
        console.print(f"  {mark} {t.level} {LEVEL_NAME[t.level]:<15} {t.passed}/{t.in_domain} in-domain passed{extra}"
                      f"  [dim]{t.name}: {t.domain}[/dim]")
        for w in t.witnesses:
            call = show_args(c.function, w.args, types)
            got = f"raised {w.python_raised}" if w.python_raised else f"returned {_show(w.python_output)}"
            console.print(f"      [red]counterexample[/red] {call} {got}")
            if w.expected:
                console.print(f"      [dim]expected:[/dim] {w.expected}")
    if r.translation:
        tc = r.translation
        mark = "[green]✓[/green]" if tc.agreed == tc.cases else "[red]✗[/red]"
        console.print(f"  {mark} Translation      Lean model ({tc.provenance}) matched CPython on {tc.agreed}/{tc.cases} cases")
        for m in tc.mismatches[:3]:
            console.print(f"      [red]mismatch[/red] args {m['args']}: Python {m['python']}, model {m['model']}")
    for p in r.proofs:
        style = {"proved": "green", "proved-assuming": "yellow", "open": "yellow", "refuted": "red",
                 "rejected": "red", "skipped": "dim"}[p.status]
        mark = {"proved": "✓", "proved-assuming": "✓*", "open": "…", "refuted": "✗", "rejected": "✗", "skipped": "-"}[p.status]
        axioms = f"; axioms: {', '.join(p.axioms) or 'none'}" if p.status.startswith("proved") else ""
        assume = f"; assuming {', '.join(p.assumptions)}" if p.assumptions else ""
        console.print(f"  [{style}]{mark}[/{style}] L4 Proof {p.clause_id:<9} [{style}]{p.status}[/{style}]"
                      f"  [dim]{p.method}{axioms}{assume}[/dim]")
        if p.checked_helpers:
            checked = ", ".join(f"{h.source + '::' if h.source else ''}{h.function}.{h.clause_id} ({h.contract_revision})"
                                for h in p.checked_helpers)
            console.print(f"      Checked helper clauses {checked}", style="dim", markup=False)
        if p.status in ("open", "rejected") and p.detail:
            console.print(f"      [dim]{p.detail.splitlines()[0][:160]}[/dim]")
    m = r.signals.get("mutation")
    if m:
        mark = "[green]✓[/green]" if m["killed"] and not (m["survived"] or m.get("inconclusive")) else "[yellow]![/yellow]"
        console.print(f"  {mark} Mutation         {m['killed']}/{m['killed'] + m['survived']} behaviour-changing mutants "
                      f"caught by the contract [dim]({m['equivalent']} changed nothing on tested inputs, "
                      f"{m.get('inconclusive', 0)} inconclusive)[/dim]")
        for sv in m["survivors"][:4]:
            console.print(f"      [yellow]gap?[/yellow] {sv['mutant']} (line {sv['line']}) makes "
                          f"{show_args(c.function, sv['args'], types)} return {_show(sv['mutated'])} instead of "
                          f"{_show(sv['original'])}, and the contract accepts it")
    gap = r.signals.get("behavior_gap")
    if gap:
        console.print(f"  Intent and observed behaviour · {gap['inputs']} distinct inputs, {gap['violation']} violations, "
                      f"{gap['execution_failure']} execution failures, {gap['oracle_error']} oracle errors, "
                      f"{gap['out_of_domain']} outside the domain")
        for group in gap["clusters"][:3]:
            call = show_args(c.function, group["args"], types)
            if group["kind"] == "violation":
                detail = f"violates {', '.join(group['failed_clauses'])} after returning {_show(group['output'])}"
            else:
                detail = f"{group['kind'].replace('_', ' ')} · {group['detail']}"
            console.print(f"      {group['count']} inputs · {call} {detail}", markup=False)
    det = r.signals.get("determinacy")
    if det:
        console.print(f"  Output determinacy · {det['ambiguous_inputs']}/{det['inputs']} probed inputs admit another output "
                      f"({det['alternatives']} alternatives checked, {det['errors']} oracle errors)")
        for w in det["witnesses"][:3]:
            call = show_args(c.function, w["args"], types)
            console.print(f"      {call} returned {_show(w['observed'])}. The postconditions also accept "
                          f"{_show(w['alternative'])}", markup=False)
    for d in r.decisions_checked:
        mark = "[green]✓[/green]" if d["ok"] else "[red]✗[/red]"
        console.print(f"  {mark} Decision {d['id']}: {d['text']}")
    if r.certificate:
        console.print(f"  [dim]Certificate  {r.certificate}[/dim]")


def _show(v) -> str:
    if isinstance(v, list) and v and isinstance(v[0], list):
        return "[" + ", ".join("(" + ", ".join(show(x) for x in t) + ")" for t in v) + "]"
    return show(v)
