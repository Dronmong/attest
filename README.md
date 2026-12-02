# Attest

Attest checks whether a Python function does what you *meant*, not just what it does.

An AI agent turns your intent (the task brief, the docstring, your answers to its questions) into a formal
contract in Lean **without ever seeing the implementation**. Attest then runs the real Python against that
contract, translates the code to Lean, and proves the contract for the translated model when it can. Every
result says exactly what was established and how.

```
$ attest verify search.py::insert_position
  Intent (drafted from the docstring; the body was withheld)
    • assumes xs is sorted ascending                         p1 · docstring
    • The result is a position from 0 to len(xs)             c1 · docstring
    • Every element before the result is less than target    c2 · docstring
    • Every element from the result on is at least target    c3 · docstring
  VIOLATION  insert_position([1], 2) returned 0; required: 1
```

After the fix, the same command reports `VERIFIED`. It shows a Lean proof of all three clauses, kernel-checked in a fresh
process, and the translated model agrees with CPython on every case tested (over 36,000).

## What it can do today

| | |
|---|---|
| **Verify existing code** | `attest verify file.py::fn` drafts a contract without reading the body, asks about real ambiguities, tests (named examples, random, exhaustive), translates, and proves. |
| **Build and verify** | `attest build --task task.json --agent sdk` runs a coding agent and the spec agent in parallel from one brief. Questions are asked while coding continues. Approving a contract freezes it. Counterexamples go back to the coding agent, and the fix is checked against the same contract. |
| **Remember decisions** | The terminal previews a proposed Lean rule on nearby inputs before asking you to save it. `attest check` reuses both confirmed examples and approved rules on later revisions. |
| **Prove** | `py2lean` translates a growing Python subset to Lean. Attest tries checked helper equations, automatic loop induction, a tactic ladder, and an optional proof agent. Automatic induction handles adjacent pairs, local map/filter loops, sums, prefix sums, stable deduplication, and supported indexed pair searches. Attest can also check supplied tactics. |
| **Find weak contracts** | `--mutation` injects small bugs. `--determinacy` probes for alternative outputs when the intended output is unique. `--ensemble N` drafts N independent contracts and asks about inputs where they disagree. |
| **Reuse contract examples** | `--reuse-specs` gives the drafter examples from approved contracts for similarly typed functions. |
| **Replay** | `attest replay <certificate>` rechecks a directory or ZIP, recompiles the proofs in a fresh Lean process, and reruns Python cases. |
| **Guard a refactor** | `attest refactor old.py::fn new.py::fn` compares CPython outcomes and tries to prove that the translated revisions agree over the approved input domain. |
| **Integrate** | `attest mcp` (MCP server for Claude Code and other agents), a VS Code extension in `integrations/vscode`, and `attest ci` with a GitHub Actions template in `integrations/github`. |
| **Mix model families** | `attest build --agent codex` has OpenAI Codex write the code while Claude writes the contract. `--cross-vendor` adds an independent Codex contract draft to the ensemble. A Codex draft from a session that used any tool is discarded. |
| **Evaluate** | `attest eval` compares code-visible, blind sequential and parallel, and cross-vendor drafts. It can run paired trials with the same coder and reports test, verdict, and Lean proof timing. `attest eval-history` checks retained before and after revisions offline. |

## What a result means

| Level | Meaning |
|---|---|
| L1 | Named examples (yours, the docstring's, saved decisions) replayed on the real Python |
| L2 | Random tests (seed recorded) |
| L3 | Exhaustive over a stated finite domain (the bounds are printed) |
| L4 | Kernel-checked Lean proof for the translated model; only `propext`, `Classical.choice`, `Quot.sound` |
| L4ᴬ | Proved *assuming* named, approved assumptions, always shown as "proved assuming A…" |

A proof is about the Lean model of your code. The **Translation** line says how closely the model was checked
against CPython. Testing, translation, and proof are reported separately, so a proof never hides a counterexample.
Reports group observed violations by failed clause and count the Python executions that each clause accepted.
Determinacy probes can show two accepted outputs for the same input. Their scope is the alternatives tried.
When you answer an intent question, Attest checks that a proposed rule accepts your answer and excludes the
options you declined on that input. The terminal shows a nearby case where the rule changes what the contract
allows and, when found, a case where two outputs still pass. If the rule conflicts with examples generated
from the brief, docstring, or inference, the review shows which outputs it would remove. Approve the rule
and the edits together or keep your answer for just the input you reviewed. Saved answers and test examples
remain part of the checks. The preview comes from a bounded search of the Lean contract.

The translator supports direct recursion in functions without loops, Unicode scalar strings, stepped list and
string slices, fallible list comprehensions, nested tuples, and variable-step `range` loops. Dictionaries support
scalar keys and values, `get(key, default)`, subscripting with `KeyError`, membership, `len`, ordered iteration,
equality between matching types, and writes to locally constructed dictionaries without aliases. Dictionary
JSON uses ordered arrays of `[key, value]` pairs with unique keys.

`sorted` supports descending integer and integer-pair lists using a literal `reverse=True`. A key like
`lambda pair: pair[0]` can select an integer field from a tuple, with the original order preserved on ties.

Simple frozen dataclasses work as inputs, outputs, and local values. Declare the dataclass in the same module
with `@dataclass(frozen=True)` and typed fields in constructor order. Use field arrays in JSON. Python's
recursion-depth limit is checked in CPython. Translation checks report the scope separately from proofs.

Attest translates typed helper calls across local Python modules, including named imports, module aliases,
and relative imports in regular packages. The translated modules use function definitions and static local
imports, and package initializers can contain comments or a docstring. Approved return equations from a
helper are proved against the exact implementation before they can support a caller's proof. Attest freezes
the local dependencies with the entry file so a helper change invalidates the source revision and a
certificate can run independently of the original checkout.

## Safety and honesty rules

* **Independence.** The spec agent gets an evidence bundle and nothing else: no file tools, no shell, no
  settings. Its compiler runs in a folder with no repository code. Every request is saved, and a leak scan
  drops developer tests that repeat the implementation.
* **No cheating proofs.** Models never write whole Lean files. Their text goes into fixed templates through a
  syntax gate, which rejects `sorry`, `axiom`, `native_decide`, `#eval`, metaprogramming, and similar. A second
  audit restates the theorem with fully qualified names and checks `#print axioms`.
* **Isolation.** Lean checks and the code under test run in a Windows AppContainer by default. Linux CI
  uses Docker with read-only worker files and runtime mounts, private scratch space, and no external network.
  Explicit Docker mode fails if isolation is unavailable.
* **Assumptions are regulated.** The proof agent may *propose* an expensive-to-prove fact. It's used only after
  passing every gate: it doesn't mention your code, it ranges over plain data only, testing finds no
  counterexample, the cheap tactics can't prove it, an independent model reviews it, and you approve it. It then
  appears as a hypothesis in the theorem.

## Install

Requirements: Python 3.12+, [uv](https://docs.astral.sh/uv/), and [elan](https://github.com/leanprover/elan)
(which `attest setup` uses to install the pinned Lean 4.36.0 when needed).

```
uv sync
uv run attest setup
uv run attest --help
```

Model calls go through the Claude Agent SDK, using your Claude Code login or `ANTHROPIC_API_KEY`
(default model `claude-opus-5-5`; override with `ATTEST_MODEL`). Every session is recorded under
`.attest/llm-cache`, and `--replay` reruns from recordings with no credentials or cost.

## Demo

The [Attest project page](https://dronmongia.com/#attest) shows the clamp repair, verification report,
and replayable Lean certificate. To run the same Python example locally without model credentials, first
check the seeded bug, then check the repaired function against the same supplied contract.

```sh
uv run attest verify fixtures/clamp_nonnegative/seeded/math_utils.py::clamp_nonnegative --contract fixtures/clamp_nonnegative/contract.json --no-agent --repo .attest/demo
uv run attest check fixtures/clamp_nonnegative/corrected/math_utils.py::clamp_nonnegative --repo .attest/demo
```

The first command reports the intended counterexample and exits with status 1. The second tests the repair,
compares the translation with CPython, and checks the Lean proofs. A public checkout includes the source
fixtures and offline tests. Tests that need archived model sessions skip when those recordings are absent.

### Use it from Claude Code

```json
{ "mcpServers": { "attest": { "command": "uv", "args": ["--directory", "C:/Users/you/attest", "run", "attest", "mcp"] } } }
```

Use `attest_build_and_verify` to start a task through MCP. `attest_build_status` returns the next question or
completed result, and `attest_build_reply` records your response. `attest_report` reads the finished evidence.
Standalone verification uses `attest_verify`, `attest_answer`, `attest_approve`, `attest_check`, and
`attest_replay`. Pass the `args` array from a counterexample to `attest_reproduce` while fixing the code.
The client passes questions and approvals to you.

A completed build prints the path to `candidate.py`, the exact target file Attest checked. MCP returns
the same path with the build result and saved report. Review the candidate against your working file
before bringing it into your branch.

For a new piece of logic in your repo, add an annotated function stub and put the requirements in a
text or Markdown file. The CLI uses Claude for coding by default. `--agent codex` selects Codex.

```text
attest build --target math_utils.py::clamp_nonnegative --brief requirements.md
```

A workspace build also saves `candidate.patch` when its target changed, along with `contract.json` and
`decisions.json`. Run `attest patch <run-id>` from the workspace root to check that the target still
matches the starting file and that Git can apply the patch. Use the full run directory for an isolated
replay, or use `attest_patch` over MCP. Review the build verdict and contract approval shown by the command.
To land a patch after review, run `git --work-tree . apply "<patch-path>"` from the workspace root and
review the code, saved contracts, and decisions in your usual Git workflow.

### VS Code

Build the extension with `npm run compile` from `integrations/vscode` after installing its dependencies, then
open it in an Extension Development Host. Set `attest.command` if the `attest` executable is outside your
PATH. With the cursor in an annotated function, run **Attest: Build and verify this function from a brief**
and choose the requirements file. Attest asks intent questions, previews rules, and opens a diff of the checked
candidate against the working file. For a demo, turn on `attest.replay`, select `scripted` for `attest.buildAgent`,
and use **Attest: Build and verify (task file)**. **Review a specification change** shows the proposed contract
and its impact before approval. Use **Reproduce this Attest counterexample** on a diagnostic to check the
same arguments against the current saved file.

## Commands

| Command | What it does |
|---|---|
| `attest verify file.py::fn [--ensemble N] [--mutation] [--determinacy] [--reuse-specs]` | Draft or load a contract, ask, test, translate, prove |
| `attest build --task task.json --agent scripted\|sdk\|codex [--cross-vendor]` | Two-agent Build and verify |
| `attest build --target file.py::fn --brief requirements.md [--agent codex]` | Start from an annotated function or stub in your repo |
| `attest patch <run-id-or-directory> [--repo .] [--json]` | Review a workspace build's patch, contract, decisions, and applicability |
| `attest build --task task.json --replay --fresh-replay` | Repeat a recorded task in an isolated store with its original recordings |
| `attest check file.py::fn [--json] [--determinacy]` | Re-check a later revision against the saved contract and decisions |
| `attest verify file.py::fn --contract contract.json --proofs proofs.json --no-agent` | Kernel-check supplied Lean proofs against the translated file and approved contract |
| `attest check file.py::fn --proofs proofs.json` | Re-check an approved function using supplied tactics |
| `attest reproduce file.py::fn --args '[-1]' [--json]` | Check one counterexample against the approved clauses and saved examples on the current source |
| `attest pack <certificate-dir> [-o certificate.zip]` | Make a portable copy of the certificate artifacts |
| `attest replay <certificate> [--strict-translation]` | Recheck a directory or ZIP. Strict mode also regenerates the frozen Lean model with the current translator. |
| `attest refactor old.py::fn new.py::fn` | Prove equal modeled outcomes or report a CPython difference. Exit 2 means the proof or comparison was inconclusive. |
| `attest ci --refactor-base <commit>` | Require proof that changed base-approved functions preserve behavior on their original input domains. |
| `attest drift file.py::fn [--candidate contract.json]` | Stage a contract review. Rerun with `--accept <review-id>` to approve the reviewed revision. |
| `attest report [run]` | Open the HTML report |
| `attest ci` | Pull-request mode: check every approved contract |
| `attest ci --require-proofs` | Require unconditional Lean proofs and CPython translation evidence for every approved target |
| `attest assumptions` | List, approve, or reject regulated assumptions |
| `attest assumptions --discharge [--id ID] [--tactics FILE]` | Check approved assumptions with Lean and save a replayable proof or counterexample |
| `attest eval --variants a,b,c,d,e` | Run selected evaluation variants with the task's recordings when `--replay` is supplied |
| `attest eval --suite <tasks> --variants b,c --coder sdk --trials 2 --prove` | Run paired sequential and parallel trials with the Claude coder and the built-in Lean tactic ladder |
| `attest eval --suite <tasks> --variants f,c --coder sdk --trials 2 --prove` | Compare one Claude conversation for coding and specification with the parallel agents |
| `attest eval-history --suite evals/historical [--automatic] [--no-prove]` | Check a historical regression with a retrospective contract. `--automatic` leaves the held-out tactics unused. |
| `attest mcp` | MCP server over stdio |

For pull-request checks, copy [the GitHub Actions template](integrations/github/attest.yml) to
`.github/workflows/attest.yml`. Set `ATTEST_REVISION` to the full commit SHA of a trusted Attest build that
includes Docker support. Keep approved contracts, decisions, and supplied proofs on the base branch.
The job uses a separate policy checkout and runs the proposed code only inside isolated workers. Set
`ATTEST_REQUIRE_PROOFS` to `true` to fail when a proof or translation is open. If you make the result a
required check, protect the workflow definition through your repository's rules so pull requests can't
change their own check. [Strict CI example](examples/ci)

On Linux with a local Docker daemon and a uv-managed Python, run `docker pull ubuntu:24.04` and
`ATTEST_SANDBOX=docker uv run --managed-python attest ci --repo .`. Attest uses the local image and leaves
networking disabled inside each worker.

Copy the `args` array from a witness in `attest check --json` to `attest reproduce --args` while iterating
on a fix. Reproduce checks only that input. The exit status is 0 for a passing case, 1 for a violation,
and 2 for an excluded input or an inconclusive check. With `--pytest test_regression.py --module package.logic`,
it can export a failing case as a standalone test. Use a saved confirmed example or supply the confirmed return
value as JSON with `--expect`. Attest checks it against the approved contract and writes a new file. The test
runs in ordinary pytest without Attest or Lean. A successful export of a failing case still exits with status 1.

Use `attest check --cases review-inputs.json --json` to check reviewer-selected inputs before generated cases.
The file is a JSON array of positional-argument arrays. The JSON result includes Python, Lean oracle, proof,
and first-witness timings. First-witness timing measures when the check recognizes a violation internally.

To verify a function through its helpers, approve each helper contract against the file that defines it.
For example, `attest verify logic.py::positive --contract positive.json --no-agent` saves the reviewed contract.
Checking a caller can use a helper clause written as `result == expression` or `decide (result = expression)`.
Attest proves the equation for the helper body in the current translation. Lean must establish the helper's
input restrictions at its call site to use that equation. The report lists the checked clauses and their contract
revisions. The caller's certificate includes the helper lemmas and replays without the original contract store.

Automatic induction can also prove a loop that updates an integer accumulator over one list, including an
output list that records each successive value. It handles stable deduplication written as a membership guard
around an append or a guard that skips an already seen item. For example, a running-total loop can be checked
against `result == xs.sum` and proved equivalent to `return sum(xs)` by `attest refactor`.
For searches like `two_sum`, Attest can prove a nested loop that compares the sum, difference, or product of
values at two distinct positions to a target and returns early when it finds a match.

Put a proof file in `.attest/proofs/<function>.json` to reuse it through CLI checks, VS Code, MCP, and CI.
Its `tactics` object maps postcondition IDs to Lean tactic bodies. An optional `lemmas` array contains
objects with `name`, `statement`, and `tactics`. Statements and tactic bodies can be strings or arrays
of lines. Attest rechecks the proof against each run's exact contract and translated model and includes
successful tactics and lemmas in the certificate. [Historical proof file](evals/historical/window_pairs/held_out/proofs.json)

Evaluation timings from `--replay` measure replay execution. For live comparisons, keep the task and coder
fixed and use repeated trials with `--variants b,c`. Recordings for separate coder trials use separate caches.
Seeded defect counts apply to the scripted coder. Live coders are scored on the material probes for the contract
and tracked separately through tests and verdicts. [Historical cases and their evidence](evals/historical/README.md)

Use `f,c` to compare a single continuing conversation with the parallel workflow. Mode `f` resumes the coding
conversation for drafting, rule proposals, and repairs. Evaluation reports both contract misses and whether the
final candidate itself matches the reference on the held-out inputs. First feedback means a question or a failing
check. The final verdict time includes saving the checked candidate and report.

`scripts/eval_paired_live.py` runs the bounded live sequential/parallel pilot with fixture-simulated answers.
Pass `--baseline f` to use the same-session baseline.
`scripts/eval_proof_batch.py` rechecks correct and seeded bad Python revisions offline. Both accept `--out`
and save evidence as the runs finish. [Overnight pilot results](evals/results/dec2-overnight/results.md)

## Layout

```
src/attest/        records, store, pipeline, coordinator, workflow, cli, mcp_server, evaluate, assumptions
  agents/          spec agent, proof agent, coding agents (scripted, Agent SDK), ensemble, llm runtime
  evidence/        Python runner, evidence ladder, mutation testing
  lean/            templates, syntax gate, toolchain, oracle, prover and anti-cheat audit
  translate/       py2lean
  sandbox/         Windows AppContainer launcher
  report/          terminal, HTML, certificates
lean/Attest/       PyPrelude (Python semantics) and Vocab (contract vocabulary)
fixtures/          source and contracts for demo tasks
evals/core/        evaluation tasks
integrations/      VS Code extension, GitHub Actions template
tests/             gate, anti-cheat, translator, sandbox escapes, assumptions, acceptance criteria
```

See the [Attest project page](https://dronmongia.com/#attest) for the current objectives and
[historical evaluation notes](evals/historical/README.md) for the offline regression workflow.
