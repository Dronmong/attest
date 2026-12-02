"""A self-contained HTML report for one run (no external assets; light and dark themes)."""

from __future__ import annotations

import html
import json
from pathlib import Path

from ..pytypes import parse_type, show_args
from ..records import Contract, Result
from .terminal import _show

CSS = """
:root{color-scheme:light dark;--ink:light-dark(#182739,#e9eef7);--quiet:light-dark(#4e5d70,#b2bfd0);
--paper:light-dark(#fff,#182434);--rail:light-dark(#f5f7fc,#141e2c);--line:light-dark(#d6dfea,#394c62);
--accent:light-dark(#3946a0,#b9bfff);--wash:light-dark(#eef0fb,#292e53);--green:light-dark(#176345,#a0e0c0);
--red:light-dark(#9a273a,#ffb3bd);--amber:light-dark(#785012,#ffda94)}
*{box-sizing:border-box}body{margin:0;background:var(--rail);color:var(--ink);font:15px/1.55 system-ui,sans-serif}
main{max-width:1060px;margin:0 auto;padding:28px 20px 60px}
.card{background:var(--paper);border:1px solid var(--line);border-radius:14px;overflow:hidden;margin-bottom:18px}
header.card{padding:20px 22px}.eyebrow{font-size:12px;font-weight:650;color:var(--accent);letter-spacing:.02em}
h1{font-size:clamp(22px,4vw,30px);letter-spacing:-.03em;margin:4px 0}h2{font-size:17px;margin:0}
.muted{color:var(--quiet)}code,pre{font:13px/1.55 ui-monospace,SFMono-Regular,Consolas,monospace}
pre{white-space:pre-wrap;overflow-wrap:anywhere;background:var(--rail);padding:10px 12px;border-radius:8px;margin:6px 0}
.sec{padding:16px 22px;border-top:1px solid var(--line)}.sec:first-child{border-top:0}
.verdict{display:inline-block;font-weight:700;padding:3px 10px;border-radius:99px;font-size:13px;margin-right:8px}
.v-verified{background:color-mix(in srgb,var(--green) 18%,transparent);color:var(--green)}
.v-violation{background:color-mix(in srgb,var(--red) 18%,transparent);color:var(--red)}
.v-tested,.v-open{background:color-mix(in srgb,var(--amber) 20%,transparent);color:var(--amber)}
table{width:100%;border-collapse:collapse}td,th{text-align:left;vertical-align:top;padding:10px 8px;border-top:1px solid var(--line)}
th{font-size:12px;color:var(--quiet);font-weight:600;border-top:0}
.good{color:var(--green);font-weight:650}.bad{color:var(--red);font-weight:650}.pending{color:var(--amber);font-weight:650}
.chip{display:inline-block;font-size:12px;padding:1px 8px;border-radius:99px;background:var(--wash);color:var(--accent);margin:1px 2px}
.case{background:var(--wash);border-radius:9px;padding:10px 14px;margin:8px 0}
.case dt{color:var(--quiet);font-size:13px}.case dd{margin:0 0 6px}
details summary{cursor:pointer;font-weight:600;min-height:28px}
.timeline{display:grid;grid-template-columns:90px 1fr;gap:2px 12px;font-size:13px}
.ladder li{margin:4px 0}
"""

LEVEL_TEXT = {"L1": "Named examples", "L2": "Random tests", "L3": "Exhaustive tests"}


def _e(x) -> str:
    return html.escape(str(x))


def clause_rows(contract: Contract, result: Result) -> str:
    failing: dict[str, int] = {}
    for t in result.tests:
        for w in t.witnesses:
            for c in w.failed_clauses:
                failing[c] = failing.get(c, 0) + 1
    proofs = {p.clause_id: p for p in result.proofs}
    checked = {row["id"]: row for row in result.signals.get("clauses", [])}
    mutation_counts = result.signals.get("mutation", {}).get("rejected_by_clause", {})
    rows = []
    for c in contract.pre:
        stats = checked.get(c.id)
        evidence = (f"Held on {stats['passed']} checked inputs. Excluded {stats['failed']} inputs."
                    if stats else "defines the inputs the function is meant for")
        rows.append(f"<tr><td><span class='chip'>assumes</span> {_e(c.english)}<pre>{_e(c.lean)}</pre></td>"
                    f"<td>{_e(c.source)}<div class='muted'>{_e(c.source_detail)}</div></td>"
                    f"<td class='muted'>{evidence}</td></tr>")
    for c in contract.post:
        p = proofs.get(c.id)
        stats = checked.get(c.id)
        if stats:
            n = stats["passed"] + stats["failed"]
            label = f"Python passed on {stats['passed']}/{n} inputs" if n else "No Python outputs checked"
            style = "bad" if stats["failed"] else "muted"
            ev = f"<div class='{style}'>{label}</div>"
        elif c.id in failing:
            ev = "<div class='bad'>violated by Python</div>"
        else:
            ev = "<div class='muted'>No per-clause test counts recorded</div>"
        if c.id in mutation_counts:
            ev += f"<div class='muted'>Rejected {mutation_counts[c.id]} mutants</div>"
        if p and p.status == "proved":
            ev += "<div class='good'>proved for the Lean model</div>"
        elif p and p.status == "proved-assuming":
            ev += f"<div class='pending'>proved assuming {_e(', '.join(p.assumptions))}</div>"
        elif p and p.status == "open":
            ev += "<div class='pending'>proof open</div>"
        how = f"<div class='muted'>{_e(p.method)}</div>" if p and p.method else ""
        if p and p.checked_helpers:
            helpers = ", ".join(f"{h.source + '::' if h.source else ''}{h.function}.{h.clause_id} ({h.contract_revision})"
                                for h in p.checked_helpers)
            how += f"<div class='muted'>Checked helper clauses {_e(helpers)}</div>"
        rows.append(f"<tr><td><b>{_e(c.english)}</b> <span class='chip'>{_e(c.id)}</span><pre>{_e(c.lean)}</pre></td>"
                    f"<td>{_e(c.source)}<div class='muted'>{_e(c.source_detail)}</div></td><td>{ev}{how}</td></tr>")
    return "".join(rows)


def render(contract: Contract, result: Result, events: list[dict], run_id: str, title: str = "") -> str:
    types = [parse_type(p.py_type) for p in contract.signature.params]
    v = result.verdict
    parts = [f"<!doctype html><html lang='en'><head><meta charset='utf-8'><meta name='viewport' "
             f"content='width=device-width,initial-scale=1'><title>Attest · {_e(contract.function)}</title>"
             f"<style>{CSS}</style></head><body><main>"]
    parts.append(f"<header class='card'><div class='eyebrow'>Attest · run {_e(run_id)}</div>"
                 f"<h1>{_e(title or contract.function)}</h1><p><span class='verdict v-{v}'>{_e(v.upper())}</span>"
                 f"{_e(result.summary)}</p><p class='muted'><code>{_e(contract.signature.render())}</code><br>"
                 f"contract {_e(contract.revision)} ({'approved' if result.contract_approved else 'draft'}; drafted by "
                 f"{_e(contract.drafted_by)}) · source {_e(result.source_revision)}"
                 f"{' · model ' + _e(result.model_provenance) + ' ' + _e(result.model_revision) if result.model_revision else ''}"
                 f"</p></header>")
    # What it means
    meaning = {
        "verified": "Every clause of the approved contract is proved in Lean for a model of the code, the model behaves "
                    "like the real Python on every case tried, and the real Python passed every test.",
        "violation": "The real Python returns something the approved contract forbids. The counterexample below "
                     "reproduces it.",
        "tested": "The real Python passed every test. No Lean proof was attempted (or the code is outside the "
                  "translatable subset), so the guarantee is limited to the inputs listed below.",
        "open": "The real Python passed every test, but some proofs are not finished. Tested clauses hold on the "
                "inputs listed; open proofs make no claim beyond them.",
    }.get(v, "")
    parts.append(f"<section class='card'><div class='sec'><h2>What this means</h2><p>{_e(meaning)}</p></div></section>")
    parts.append("<section class='card'><div class='sec'><h2>Intent: the approved contract</h2>"
                 "<p class='muted'>Each clause is a plain-English requirement with the exact Lean statement that is "
                 "tested and proved.</p><table><tr><th>Requirement</th><th>Where it came from</th><th>Evidence</th></tr>"
                 + clause_rows(contract, result) + "</table></div></section>")
    # Counterexamples
    ws = [(t, w) for t in result.tests for w in t.witnesses]
    if ws:
        seen, items = set(), []
        for t, w in ws:
            key = json.dumps(w.args)
            if key in seen:
                continue
            seen.add(key)
            got = f"raised {w.python_raised}" if w.python_raised else f"returned {_show(w.python_output)}"
            call = show_args(contract.function, w.args, types)
            items.append(f"<dl class='case'><dt>Input</dt><dd><code>{_e(call)}</code></dd><dt>Python</dt>"
                         f"<dd><code>{_e(got)}</code></dd><dt>Required</dt><dd>{_e(w.expected)}</dd>"
                         f"<dt>Found by</dt><dd>{_e(LEVEL_TEXT.get(t.level, t.level))}</dd></dl>")
        parts.append("<section class='card'><div class='sec'><h2 class='bad'>Counterexamples</h2>"
                     + "".join(items[:6]) + "</div></section>")
    # Decisions
    if result.decisions_checked:
        rows = "".join(f"<li><span class='{'good' if d['ok'] else 'bad'}'>{'✓' if d['ok'] else '✗'}</span> {_e(d['text'])}</li>"
                       for d in result.decisions_checked)
        parts.append(f"<section class='card'><div class='sec'><h2>Saved decisions</h2><ul>{rows}</ul></div></section>")
    # Evidence ladder
    lis = []
    for t in result.tests:
        cls = "bad" if t.failed else "good"
        lis.append(f"<li><span class='{cls}'>{'✗' if t.failed else '✓'}</span> <b>{_e(LEVEL_TEXT.get(t.level, t.level))}</b>: "
                   f"{t.passed}/{t.in_domain} in-domain inputs passed"
                   f"{f', {t.out_of_domain} outside the domain' if t.out_of_domain else ''}"
                   f"{f', {t.raised} raised' if t.raised else ''}{f', {t.timeouts} timed out' if t.timeouts else ''}"
                   f" <span class='muted'>({_e(t.domain)})</span></li>")
    if result.translation:
        tc = result.translation
        cls = "good" if tc.agreed == tc.cases else "bad"
        lis.append(f"<li><span class='{cls}'>{'✓' if tc.agreed == tc.cases else '✗'}</span> <b>Translation</b>: the Lean "
                   f"model ({_e(tc.provenance)}) matched CPython on {tc.agreed}/{tc.cases} cases"
                   + "".join(f"<div class='bad'>mismatch on {_e(m['args'])}: Python {_e(m['python'])}, model {_e(m['model'])}</div>"
                             for m in tc.mismatches[:3]) + "</li>")
    for p in result.proofs:
        cls = {"proved": "good", "refuted": "bad", "rejected": "bad"}.get(p.status, "pending")
        lis.append(f"<li><span class='{cls}'>{_e(p.status)}</span> <b>Proof of {_e(p.clause_id)}</b> "
                   f"<span class='muted'>{_e(p.method)}{'; axioms: ' + _e(', '.join(p.axioms)) if p.axioms else ''}</span>"
                   + (f"<details><summary>proof script</summary><pre>{_e(p.tactics)}</pre></details>" if p.tactics else "")
                   + "</li>")
    bt = result.signals.get("back_translation")
    if bt:
        bad = [r for r in bt if not r["matches"]]
        lis.append(f"<li><span class='{'pending' if bad else 'good'}'>back-translation</span> <b>Meaning check</b>: "
                   f"{len(bt) - len(bad)}/{len(bt)} clauses read back as stated (read by OpenAI Codex, judged by Claude)"
                   + "".join(f"<div class='pending'>{_e(r['id'])}: {_e(r['explanation'])}</div>" for r in bad) + "</li>")
    m = result.signals.get("mutation")
    if m:
        gaps = "".join(
            f"<div class='pending'>possible gap: {_e(sv['mutant'])} (line {sv['line']}) makes "
            f"<code>{_e(show_args(contract.function, sv['args'], types))}</code> return "
            f"<code>{_e(_show(sv['mutated']))}</code> instead of <code>{_e(_show(sv['original']))}</code> "
            f"and the contract accepts it</div>" for sv in m["survivors"][:6])
        cls = "good" if m["killed"] and not (m["survived"] or m.get("inconclusive")) else "pending"
        incomplete = f", {m['inconclusive']} inconclusive" if m.get("inconclusive") else ""
        lis.append(f"<li><span class='{cls}'>mutation</span> <b>Contract completeness</b>: "
                   f"{m['killed']}/{m['killed'] + m['survived']} behaviour-changing mutants caught{incomplete}{gaps}</li>")
    gap = result.signals.get("behavior_gap")
    if gap:
        clusters = []
        for group in gap["clusters"]:
            call = _e(show_args(contract.function, group["args"], types))
            if group["kind"] == "violation":
                reason = "violates " + _e(", ".join(group["failed_clauses"]))
                reason += f" after returning <code>{_e(_show(group['output']))}</code>"
            else:
                reason = _e(group["kind"].replace("_", " ") + " · " + group["detail"])
            clusters.append(f"<li>{group['count']} inputs · <code>{call}</code> {reason}</li>")
        lis.append(f"<li><b>Intent and observed behaviour</b> · {gap['inputs']} distinct inputs checked, "
                   f"{gap['violation']} contract violations, {gap['execution_failure']} execution failures, "
                   f"{gap['oracle_error']} oracle errors, {gap['out_of_domain']} outside the domain"
                   + ("<ul>" + "".join(clusters) + "</ul>" if clusters else "") + "</li>")
    det = result.signals.get("determinacy")
    if det:
        witnesses = "".join(
            f"<li><code>{_e(show_args(contract.function, w['args'], types))}</code> returned "
            f"<code>{_e(_show(w['observed']))}</code> and the postconditions also accept "
            f"<code>{_e(_show(w['alternative']))}</code></li>" for w in det["witnesses"])
        lis.append(f"<li><b>Output determinacy</b> · {det['ambiguous_inputs']}/{det['inputs']} probed inputs admit "
                   f"another output across {det['alternatives']} alternatives checked, {det['errors']} oracle errors"
                   f"<div class='muted'>{det['excluded_inputs']} inputs had open questions or multiple allowed outputs. "
                   "These probes only cover the alternatives tried.</div>"
                   + ("<ul>" + witnesses + "</ul>" if witnesses else "") + "</li>")
    for u in result.unsupported:
        lis.append(f"<li><span class='pending'>unsupported</span> {_e(u)}</li>")
    parts.append("<section class='card'><div class='sec'><h2>Evidence</h2><ul class='ladder'>" + "".join(lis)
                 + "</ul>" + (f"<p class='muted'>Certificate: <code>{_e(result.certificate)}</code> — replay with "
                              f"<code>attest replay {_e(result.certificate)}</code></p>" if result.certificate else "")
                 + "</div></section>")
    # Timeline
    if events:
        rows = "".join(f"<div class='muted'>{e['t']:.1f}s</div><div>{_e(e['event'].replace('_', ' '))}"
                       f"{' · ' + _e(e.get('job')) if e.get('job') else ''}"
                       f"{' · ' + _e(e.get('label')) if e.get('label') else ''}</div>" for e in events)
        parts.append(f"<section class='card'><div class='sec'><details><summary>Timeline of the run</summary>"
                     f"<div class='timeline'>{rows}</div></details></div></section>")
    parts.append("<p class='muted'>Generated by Attest. A Lean proof establishes the clause for the Lean model of "
                 "the code; agreement between the model and CPython is shown under Translation.</p></main></body></html>")
    return "".join(parts)


def write(run_dir: Path, contract: Contract, result: Result, events: list[dict], run_id: str) -> Path:
    out = run_dir / "report.html"
    out.write_text(render(contract, result, events, run_id), encoding="utf-8")
    return out
