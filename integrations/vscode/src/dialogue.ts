import { execFile, spawn } from "child_process";
import { createInterface } from "readline";
import * as vscode from "vscode";

type Clause = { id: string; english: string; lean: string };
type Witness = { args: unknown[]; allowed: unknown; alternative: unknown };
type Question = { question: string; args: unknown[]; candidates: { output: unknown; description: string }[] };
type Request =
  | { kind: "question"; request: number; function: string; question: Question }
  | { kind: "rule"; request: number; function: string; clause: Clause;
      preview: { changed?: Witness; open?: Witness }; narrowed: { args: unknown[]; before: unknown[]; after: unknown[]; source?: string }[] }
  | { kind: "contract"; request: number; contract: { revision: string; function: string; pre: Clause[]; post: Clause[];
      open_questions: Question[]; examples: { args: unknown[]; accepted: unknown[]; out_of_domain: boolean }[] } };
type Result = { kind: "result"; verdict: string; contract_approved: boolean; report_path?: string; candidate_path?: string };

function call(fn: string, args: unknown[]): string {
  return `${fn}(${args.map((a) => JSON.stringify(a)).join(", ")})`;
}

async function replyTo(request: Request, output: vscode.OutputChannel, token: vscode.CancellationToken): Promise<object> {
  if (request.kind === "question") {
    const q = request.question;
    const choices = q.candidates.map((c) => ({ label: JSON.stringify(c.output), detail: c.description, accepted: [c.output] }));
    const any = { label: "Accept any listed output", detail: "", accepted: q.candidates.map((c) => c.output) };
    const custom = { label: "Enter another output", detail: "Enter the expected return value as JSON.", accepted: null };
    const picked = await vscode.window.showQuickPick([...choices, any, custom], {
      title: call(request.function, q.args), placeHolder: q.question, ignoreFocusOut: true,
    }, token);
    if (picked?.accepted) return { accepted: picked.accepted };
    if (!picked || token.isCancellationRequested) return { accepted: null };
    const value = await vscode.window.showInputBox({
      title: "Expected return value", prompt: q.question, ignoreFocusOut: true,
      validateInput: (text) => {
        try { JSON.parse(text); return undefined; } catch { return "Enter a valid JSON value."; }
      },
    }, token);
    return { accepted: value === undefined ? null : [JSON.parse(value)] };
  }
  if (request.kind === "rule") {
    const { clause, preview, narrowed } = request;
    output.appendLine(`\nProposed rule · ${clause.english}\n${clause.lean}`);
    if (preview.changed) {
      const w = preview.changed;
      output.appendLine(`${call(request.function, w.args)} permits ${JSON.stringify(w.allowed)} and now excludes ${JSON.stringify(w.alternative)}.`);
    }
    if (preview.open) {
      const w = preview.open;
      output.appendLine(`${call(request.function, w.args)} still permits both ${JSON.stringify(w.allowed)} and ${JSON.stringify(w.alternative)}.`);
    }
    for (const example of narrowed) {
      const before = JSON.stringify(example.before);
      const change = example.after.length ? `narrows from ${before} to ${JSON.stringify(example.after)}` :
        `would be removed (the rule excludes ${before})`;
      output.appendLine(`Draft example from ${example.source ?? "inferred"}: ${call(request.function, example.args)} ${change}.`);
    }
    output.show(true);
    const picked = await vscode.window.showQuickPick([
      { label: "Keep this answer as one example", apply: false },
      { label: narrowed.length ? "Save the rule and draft example changes" : "Save the general rule", detail: clause.lean, apply: true },
    ], { title: "Review the proposed rule in Attest output", placeHolder: clause.english, ignoreFocusOut: true }, token);
    return { apply: picked?.apply === true };
  }
  const contract = request.contract;
  output.appendLine(`\nContract ${contract.revision}\n`);
  for (const c of contract.pre) output.appendLine(`Assumes ${c.english}\n  ${c.id}  ${c.lean}`);
  for (const c of contract.post) output.appendLine(`Requires ${c.english}\n  ${c.id}  ${c.lean}`);
  for (const example of contract.examples) {
    const outputs = example.out_of_domain ? "outside the domain" : `accepts ${JSON.stringify(example.accepted)}`;
    output.appendLine(`Example ${call(contract.function, example.args)} · ${outputs}`);
  }
  for (const question of contract.open_questions) output.appendLine(`Still open · ${question.question}`);
  output.show(true);
  const approved = await vscode.window.showQuickPick(["Approve the contract", "Leave it as a draft"], {
    title: `Review contract ${contract.revision} in Attest output`, ignoreFocusOut: true,
  }, token);
  return { approve: approved === "Approve the contract" };
}

export async function runBuildDialogue(exe: string, args: string[], cwd: string, output: vscode.OutputChannel,
                                       token: vscode.CancellationToken): Promise<Result | undefined> {
  const windows = process.platform === "win32";
  const child = spawn(exe, [...args, "--json-dialogue"], { cwd, windowsHide: true, detached: !windows });
  child.stderr.setEncoding("utf8").on("data", (chunk: string) => output.append(chunk));
  child.stdin.on("error", () => {}); // The child may close its input during cancellation.
  let launchError: Error | undefined;
  let result: Result | undefined;
  child.on("error", (error) => { launchError = error; });
  const exited = new Promise<void>((resolve) => child.once("close", () => resolve()));
  const terminate = () => {
    if (!child.pid || child.exitCode !== null || child.signalCode !== null) return;
    if (windows) {
      execFile("taskkill", ["/PID", String(child.pid), "/T", "/F"], { windowsHide: true }, (error) => {
        if (error) child.kill();
      });
    } else {
      try { process.kill(-child.pid, "SIGTERM"); } catch { child.kill(); }
    }
  };
  const cancellation = token.onCancellationRequested(terminate);
  const lines = createInterface({ input: child.stdout, crlfDelay: Infinity });
  try {
    for await (const line of lines) {
      if (token.isCancellationRequested) break;
      let message: Request | Result;
      try {
        message = JSON.parse(line);
      } catch {
        output.appendLine(line);
        continue;
      }
      if (message.kind === "result") {
        result = message;
      } else if (["question", "rule", "contract"].includes(message.kind)) {
        const answer = await replyTo(message, output, token);
        if (!token.isCancellationRequested) child.stdin.write(JSON.stringify({ request: message.request, ...answer }) + "\n");
      }
    }
    await exited;
    if (token.isCancellationRequested) return undefined;
    if (!result) throw launchError ?? new Error("The build ended before returning a result.");
    return result;
  } finally {
    cancellation.dispose();
    lines.close();
    terminate();
  }
}
