// Attest for VS Code: CodeLens on Python functions, verification in a terminal (so the developer
// can answer intent questions and approve contracts), diagnostics for counterexamples, and reports.
import * as vscode from "vscode";
import { execFile } from "child_process";
import { randomBytes } from "crypto";
import * as fs from "fs";
import * as path from "path";
import { runBuildDialogue } from "./dialogue";

const diagnostics = vscode.languages.createDiagnosticCollection("attest");

function cli(uri?: vscode.Uri): { exe: string; args: string[] } {
  const command = vscode.workspace.getConfiguration("attest", uri).get<string>("command", "attest").trim();
  const tokens = Array.from(command.matchAll(/(?:^|\s+)(?:"([^"]*)"|'([^']*)'|([^\s"']+))/g));
  if (!tokens.length || tokens.map((token) => token[0]).join("") !== command) {
    throw new Error("Set attest.command to an executable and arguments. Quote any paths containing spaces.");
  }
  const [exe, ...args] = tokens.map((token) => token[1] ?? token[2] ?? token[3]);
  return { exe, args };
}

function functionAt(doc: vscode.TextDocument, line: number): { name: string; line: number } | undefined {
  for (let i = line; i >= 0; i--) {
    const m = /^def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(doc.lineAt(i).text);
    if (m) {
      return { name: m[1], line: i };
    }
  }
  return undefined;
}

class AttestLens implements vscode.CodeLensProvider {
  provideCodeLenses(doc: vscode.TextDocument): vscode.CodeLens[] {
    const lenses: vscode.CodeLens[] = [];
    for (let i = 0; i < doc.lineCount; i++) {
      const m = /^def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(.*->/.exec(doc.lineAt(i).text);
      if (!m) {
        continue;
      }
      const range = new vscode.Range(i, 0, i, 0);
      lenses.push(new vscode.CodeLens(range, { title: "Attest: verify", command: "attest.verifyFunction", arguments: [doc.uri, m[1], i] }));
      lenses.push(new vscode.CodeLens(range, { title: "re-check", command: "attest.checkFunction", arguments: [doc.uri, m[1], i] }));
    }
    return lenses;
  }
}

function target(uri: vscode.Uri, fn: string): string {
  return `${uri.fsPath}::${fn}`;
}

async function saveTarget(uri: vscode.Uri): Promise<void> {
  const doc = vscode.workspace.textDocuments.find((d) => d.uri.toString() === uri.toString());
  if (doc?.isDirty && !await doc.save()) throw new Error("The source could not be saved.");
}

async function runInTerminal(label: string, args: string[], uri: vscode.Uri): Promise<void> {
  try {
    await saveTarget(uri);
    const command = cli(uri);
    const folder = vscode.workspace.getWorkspaceFolder(uri);
    const execution = new vscode.ProcessExecution(command.exe, [...command.args, ...args], {
      cwd: folder?.uri.fsPath ?? path.dirname(uri.fsPath),
    });
    const task = new vscode.Task({ type: "attest", label }, folder ?? vscode.TaskScope.Global, label, "Attest", execution);
    task.presentationOptions = { reveal: vscode.TaskRevealKind.Always, panel: vscode.TaskPanelKind.Dedicated, clear: true };
    await vscode.tasks.executeTask(task);
  } catch (error) {
    vscode.window.showErrorMessage(`Attest could not start. ${String(error)}`);
  }
}

type Witness = { args: unknown[]; args_json?: string; output_json?: string; python_raised?: string;
  python_output?: unknown; expected: string };
type Decision = { id: string; ok: boolean; text: string };
type Result = { verdict: string; tests: { witnesses: Witness[] }[]; decisions_checked: Decision[]; report_path?: string };
type Reproduced = { status: string; call: string; output_json?: string; raised?: string; timeout: boolean;
  error?: string; checks: { id: string; holds: boolean; requirement: string }[];
  examples: { holds: boolean; note: string }[] };
type WitnessAction = { fn: string; argsJson: string; diagnostic: vscode.Diagnostic };
const witnessActions = new Map<string, WitnessAction[]>();

function runJson<T>(uri: vscode.Uri, args: string[], output: vscode.OutputChannel): Promise<T> {
  const command = cli(uri);
  const cwd = vscode.workspace.getWorkspaceFolder(uri)?.uri.fsPath ?? path.dirname(uri.fsPath);
  return new Promise((resolve, reject) => {
    execFile(command.exe, [...command.args, ...args, "--json"], {
      cwd, maxBuffer: 1 << 24, windowsHide: true,
    }, (error, stdout, stderr) => {
      output.appendLine(stderr.trimEnd());
      try {
        resolve(JSON.parse(stdout) as T);
      } catch {
        output.show(true);
        reject(error ?? new Error("The CLI did not return JSON."));
      }
    });
  });
}

async function checkFunction(uri: vscode.Uri, fn: string, line: number, output: vscode.OutputChannel): Promise<string | undefined> {
  await saveTarget(uri);
  const doc = vscode.workspace.textDocuments.find((d) => d.uri.toString() === uri.toString());
  const version = doc?.version;
  const r = await runJson<Result>(uri, ["check", target(uri, fn)], output);
  if (typeof r.verdict !== "string") throw new Error("The check result is missing a verdict.");
  if (doc && doc.version !== version) {
    vscode.window.setStatusBarMessage("Attest · file edited during check", 6000);
    return r.report_path;
  }
  const items: vscode.Diagnostic[] = [];
  const cases: WitnessAction[] = [];
  const range = doc && line < doc.lineCount ? doc.lineAt(line).range : new vscode.Range(line, 0, line, 0);
  function diagnostic(message: string, argsJson?: string) {
    const d = new vscode.Diagnostic(range, message, vscode.DiagnosticSeverity.Warning);
    d.source = "attest";
    items.push(d);
    if (argsJson) cases.push({ fn, argsJson, diagnostic: d });
  }
  for (const t of r.tests ?? []) {
    for (const w of t.witnesses ?? []) {
      const got = w.python_raised ? `raised ${w.python_raised}` : `returned ${w.output_json ?? JSON.stringify(w.python_output)}`;
      const args = w.args_json?.slice(1, -1) ?? w.args.map((a) => JSON.stringify(a)).join(", ");
      diagnostic(`${fn}(${args}) ${got}. Required ${w.expected}`, w.args_json);
    }
  }
  for (const dec of r.decisions_checked ?? []) {
    if (!dec.ok) diagnostic(`Contradicts saved decision ${dec.id}. ${dec.text}`);
  }
  const otherFunctions = (diagnostics.get(uri) ?? []).filter((d) => d.range.start.line !== line);
  diagnostics.set(uri, [...otherFunctions, ...items]);
  const oldCases = (witnessActions.get(uri.toString()) ?? []).filter((c) => c.diagnostic.range.start.line !== line);
  witnessActions.set(uri.toString(), [...oldCases, ...cases]);
  vscode.window.setStatusBarMessage(`Attest · ${fn} · ${r.verdict}`, 6000);
  return r.report_path;
}

const reproduceActions: vscode.CodeActionProvider = {
  provideCodeActions(doc, _range, context) {
    const cases = witnessActions.get(doc.uri.toString()) ?? [];
    return context.diagnostics.flatMap((d) => {
      if (d.source !== "attest") return [];
      const item = cases.find((c) => c.diagnostic.message === d.message && c.diagnostic.range.isEqual(d.range));
      if (!item) return [];
      const title = "Reproduce this Attest counterexample";
      const action = new vscode.CodeAction(title, vscode.CodeActionKind.QuickFix);
      action.diagnostics = [d];
      action.command = { title, command: "attest.reproduceCase", arguments: [doc.uri, item.fn, item.argsJson] };
      return [action];
    });
  },
};

type DriftReview = {
  id: string;
  base: string;
  candidate: { revision: string };
  problems: string[];
  delta: {
    added: string[]; removed: string[]; changed: string[]; domain_lost: unknown[][]; domain_gained: unknown[][];
    formulas: { id: string; before: string; after: string }[];
    verdict_changes: { args: unknown[]; output: unknown; old: string; new: string }[];
  };
};

function escaped(text: string): string {
  return text.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
}

function reviewPanel(uri: vscode.Uri, fn: string, review: DriftReview, output: vscode.OutputChannel): void {
  const panel = vscode.window.createWebviewPanel("attestDrift", `Attest · ${fn}`, vscode.ViewColumn.Beside, { enableScripts: true });
  const nonce = randomBytes(18).toString("base64");
  const { delta } = review;
  const call = (args: unknown[]) => `${fn}(${args.map((arg) => JSON.stringify(arg)).join(", ")})`;
  const items = (rows: string[]) => rows.map((row) => `<li>${escaped(row)}</li>`).join("");
  const changes = [...delta.added.map((line) => `Added · ${line}`), ...delta.removed.map((line) => `Removed · ${line}`),
    ...delta.changed.map((line) => `Changed · ${line}`)];
  const formulas = (delta.formulas ?? []).map((f) => `<dt><code>${escaped(f.id)}</code></dt>`
    + (f.before ? `<dd>Before <code>${escaped(f.before)}</code></dd>` : "")
    + (f.after ? `<dd>After <code>${escaped(f.after)}</code></dd>` : "")).join("");
  const cases = [...delta.domain_lost.slice(0, 3).map((args) => `${call(args)} leaves the approved domain`),
    ...delta.domain_gained.slice(0, 3).map((args) => `${call(args)} enters the approved domain`),
    ...delta.verdict_changes.slice(0, 4).map((v) => `${call(v.args)} returning ${JSON.stringify(v.output)} · before ${v.old} · after ${v.new}`)];
  panel.webview.html = `<!doctype html><html lang="en"><head><meta charset="utf-8">
    <meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'nonce-${nonce}'; style-src 'nonce-${nonce}'">
    <style nonce="${nonce}">body{max-width:740px;margin:2rem auto;padding:0 1.4rem;font:var(--vscode-font-weight) 16px/1.55 var(--vscode-font-family)}
    code{font-family:var(--vscode-editor-font-family)}li{margin:.45rem 0}button{padding:.55rem .9rem;border:0;background:var(--vscode-button-background);color:var(--vscode-button-foreground);cursor:pointer}button:disabled{opacity:.5}</style>
    <title>Attest specification review</title></head><body><h1>${escaped(fn)}</h1>
    <p>Approved <code>${escaped(review.base)}</code> · proposed <code>${escaped(review.candidate.revision)}</code></p>
    ${changes.length ? `<h2>Contract changes</h2><ul>${items(changes)}</ul>` : "<p>The clause text is unchanged.</p>"}
    ${formulas ? `<details><summary>Lean expressions</summary><dl>${formulas}</dl></details>` : ""}
    ${cases.length ? `<h2>Effect on sampled cases</h2><ul>${items(cases)}</ul>` : ""}
    ${review.problems.length ? `<h2>Resolve before approval</h2><ul>${items(review.problems)}</ul>`
      : `<button id="approve" type="button">Approve this specification</button><p id="status" role="status"></p>`}
    <script nonce="${nonce}">const button=document.getElementById('approve');if(button){const api=acquireVsCodeApi();
      button.addEventListener('click',()=>{button.disabled=true;api.postMessage({action:'approve'});});
      window.addEventListener('message',event=>{document.getElementById('status').textContent=event.data.message;button.disabled=event.data.done;});}
    </script></body></html>`;
  let busy = false;
  let done = false;
  const receive = panel.webview.onDidReceiveMessage(async (message) => {
    if (message?.action !== "approve" || review.problems.length || busy || done) return;
    busy = true;
    try {
      const r = await runJson<{ approval: string }>(uri, ["drift", target(uri, fn), "--accept", review.id], output);
      if (r.approval !== review.candidate.revision) throw new Error("Approval was not confirmed.");
      done = true;
      await panel.webview.postMessage({ done, message: `Approved contract ${r.approval}.` });
    } catch (error) {
      await panel.webview.postMessage({ done, message: `Approval failed. ${String(error)}` });
    } finally {
      busy = false;
    }
  });
  panel.onDidDispose(() => receive.dispose());
}

function latestReport(root: string): string | undefined {
  const runs = path.join(root, ".attest", "runs");
  if (!fs.existsSync(runs)) {
    return undefined;
  }
  const dirs = fs.readdirSync(runs).filter((d) => fs.existsSync(path.join(runs, d, "report.html"))).sort();
  return dirs.length ? path.join(runs, dirs[dirs.length - 1], "report.html") : undefined;
}

function resolveTarget(uri?: vscode.Uri, fn?: string, line?: number): { uri: vscode.Uri; fn: string; line: number } | undefined {
  const ed = vscode.window.activeTextEditor;
  const u = uri ?? ed?.document.uri;
  if (!u) {
    return undefined;
  }
  if (!fn && ed) {
    const f = functionAt(ed.document, ed.selection.active.line);
    if (f) {
      return { uri: u, fn: f.name, line: f.line };
    }
  }
  return fn ? { uri: u, fn, line: line ?? 0 } : undefined;
}

export function activate(ctx: vscode.ExtensionContext): void {
  const output = vscode.window.createOutputChannel("Attest");
  let lastReport: string | undefined;
  async function runEditorBuild(uri: vscode.Uri, args: string[], compare?: { uri: vscode.Uri; fn: string }): Promise<void> {
    const settings = vscode.workspace.getConfiguration("attest", uri);
    if (!settings.get<boolean>("nativeQuestions", true)) {
      await runInTerminal("Build and verify", args, uri);
      return;
    }
    try {
      const command = cli(uri);
      await saveTarget(uri);
      const result = await vscode.window.withProgress({ location: vscode.ProgressLocation.Notification,
        title: "Attest · build and verify", cancellable: true }, (_progress, token) =>
        runBuildDialogue(command.exe, [...command.args, ...args], path.dirname(uri.fsPath), output, token));
      if (!result) return;
      if (result.report_path) lastReport = result.report_path;
      output.show(true);
      const status = result.contract_approved ? result.verdict : "draft contract";
      vscode.window.setStatusBarMessage(`Attest · ${status}`, 6000);
      if (compare && result.candidate_path) {
        await vscode.commands.executeCommand("vscode.diff", compare.uri, vscode.Uri.file(result.candidate_path),
          `${compare.fn} · working file ↔ checked candidate`);
      }
    } catch (error) {
      output.show(true);
      vscode.window.showErrorMessage(`Attest build failed. ${String(error)}`);
    }
  }
  ctx.subscriptions.push(
    output,
    diagnostics,
    vscode.languages.registerCodeLensProvider({ language: "python" }, new AttestLens()),
    vscode.languages.registerCodeActionsProvider({ language: "python" }, reproduceActions,
      { providedCodeActionKinds: [vscode.CodeActionKind.QuickFix] }),
    vscode.commands.registerCommand("attest.reproduceCase", async (uri: vscode.Uri, fn: string, argsJson: string) => {
      try {
        await saveTarget(uri);
        const result = await vscode.window.withProgress({ location: vscode.ProgressLocation.Window,
          title: `Attest · reproducing ${fn}` }, () =>
          runJson<Reproduced>(uri, ["reproduce", target(uri, fn), "--args", argsJson], output));
        output.appendLine(`\n${result.status.toUpperCase()} · ${result.call}`);
        if (result.error) output.appendLine(result.error);
        if (result.status !== "outside-domain") {
          const actual = result.timeout ? "timed out" : result.raised ? `raised ${result.raised}` : `returned ${result.output_json}`;
          output.appendLine(`Python ${actual}`);
        }
        for (const check of result.checks) {
          output.appendLine(`${check.id} ${check.holds ? "holds" : "fails"} · ${check.requirement}`);
        }
        for (const example of result.examples) {
          output.appendLine(`Example ${example.holds ? "holds" : "fails"} · ${example.note}`);
        }
        output.show(true);
        vscode.window.setStatusBarMessage(`Attest · one case · ${result.status}`, 6000);
      } catch (error) {
        vscode.window.showErrorMessage(`Attest could not reproduce this case. ${String(error)}`);
      }
    }),
    vscode.commands.registerCommand("attest.verifyFunction", async (uri?: vscode.Uri, fn?: string, line?: number) => {
      const t = resolveTarget(uri, fn, line);
      if (!t) {
        vscode.window.showWarningMessage("Put the cursor inside a Python function.");
        return;
      }
      const settings = vscode.workspace.getConfiguration("attest", t.uri);
      const args = ["verify", target(t.uri, t.fn)];
      if (settings.get<boolean>("mutation")) args.push("--mutation");
      if (settings.get<boolean>("replay")) args.push("--replay");
      await runInTerminal("Verify function", args, t.uri);
    }),
    vscode.commands.registerCommand("attest.checkFunction", async (uri?: vscode.Uri, fn?: string, line?: number) => {
      const t = resolveTarget(uri, fn, line);
      if (!t) {
        return;
      }
      try {
        lastReport = await vscode.window.withProgress({ location: vscode.ProgressLocation.Window, title: `Attest · checking ${t.fn}` },
          () => checkFunction(t.uri, t.fn, t.line, output));
      } catch (error) {
        vscode.window.showErrorMessage(`Attest check failed. ${String(error)}`);
      }
    }),
    vscode.commands.registerCommand("attest.driftFunction", async (uri?: vscode.Uri, fn?: string, line?: number, candidate?: vscode.Uri) => {
      const t = resolveTarget(uri, fn, line);
      if (!t) return;
      const args = ["drift", target(t.uri, t.fn)];
      if (!candidate) {
        const method = await vscode.window.showQuickPick(["Draft from the docstring and tests", "Review a contract JSON file"],
          { placeHolder: "Choose a proposed specification" });
        if (!method) return;
        if (method === "Review a contract JSON file") {
          candidate = (await vscode.window.showOpenDialog({ filters: { Contract: ["json"] }, canSelectMany: false }))?.[0];
          if (!candidate) return;
        }
      }
      if (candidate) args.push("--candidate", candidate.fsPath);
      if (vscode.workspace.getConfiguration("attest", t.uri).get<boolean>("replay")) args.push("--replay");
      try {
        await saveTarget(t.uri);
        const staged = await vscode.window.withProgress({ location: vscode.ProgressLocation.Window, title: `Attest · reviewing ${t.fn}` },
          () => runJson<DriftReview>(t.uri, args, output));
        reviewPanel(t.uri, t.fn, staged, output);
      } catch (error) {
        vscode.window.showErrorMessage(`Attest review failed. ${String(error)}`);
      }
    }),
    vscode.commands.registerCommand("attest.buildAndVerify", async (taskUri?: vscode.Uri) => {
      const selected = taskUri ?? (await vscode.window.showOpenDialog({ filters: { "Attest task": ["json"] }, canSelectMany: false }))?.[0];
      if (selected?.scheme !== "file") return;
      const settings = vscode.workspace.getConfiguration("attest", selected);
      const agent = settings.get<string>("buildAgent", "sdk");
      const args = ["build", "--task", selected.fsPath, "--agent", agent];
      if (settings.get<boolean>("replay")) {
        args.push("--replay");
        if (agent === "scripted") args.push("--fresh-replay");
      }
      await runEditorBuild(selected, args);
    }),
    vscode.commands.registerCommand("attest.buildFromBrief", async (uri?: vscode.Uri, fn?: string, briefUri?: vscode.Uri) => {
      const t = resolveTarget(uri, fn);
      if (!t || t.uri.scheme !== "file") {
        vscode.window.showWarningMessage("Put the cursor inside an annotated Python function or stub.");
        return;
      }
      const settings = vscode.workspace.getConfiguration("attest", t.uri);
      const agent = settings.get<string>("buildAgent", "sdk");
      if (agent === "scripted") {
        vscode.window.showWarningMessage("Select sdk or codex for attest.buildAgent to build from a brief.");
        return;
      }
      const brief = briefUri ?? (await vscode.window.showOpenDialog({ filters: { Requirements: ["md", "txt"] },
        canSelectMany: false, openLabel: "Use requirements" }))?.[0];
      if (brief?.scheme !== "file") return;
      const args = ["build", "--target", target(t.uri, t.fn), "--brief", brief.fsPath, "--agent", agent];
      if (settings.get<boolean>("replay")) args.push("--replay", "--fresh-replay");
      await runEditorBuild(t.uri, args, t);
    }),
    vscode.commands.registerCommand("attest.openReport", () => {
      const active = vscode.window.activeTextEditor?.document.uri;
      const root = (active ? vscode.workspace.getWorkspaceFolder(active) : undefined)?.uri.fsPath
        ?? vscode.workspace.workspaceFolders?.[0]?.uri.fsPath;
      const latest = root ? latestReport(root) : undefined;
      const report = [lastReport, latest].filter((p): p is string => !!p && fs.existsSync(p))
        .sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs)[0];
      if (!report) {
        vscode.window.showInformationMessage("No Attest report yet.");
        return;
      }
      const panel = vscode.window.createWebviewPanel("attestReport", "Attest report", vscode.ViewColumn.Beside, {});
      panel.webview.html = fs.readFileSync(report, "utf-8");
    }),
  );
}

export function deactivate(): void {
  // Nothing to clean up.
}
