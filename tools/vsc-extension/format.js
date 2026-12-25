"use strict";

// Formats `.oof` files with `poof fmt --stdin`, so that the settings of the nearest `poof.toml` apply. VS Code calls it
// for "Format Document" and, unless switched off, on every save. The text in the editor is formatted, not the file.

const childProcess = require("child_process");
const path = require("path");

/** The exit code of poof for a text or a `poof.toml` with errors; the editor shows those of the text already. */
const EXIT_ERROR = 1;

/**
 * `text` formatted by `poof fmt --stdin`, started in `dir`.
 * @returns {Promise<{ text?: string, error?: string, broken?: boolean }>} the text or the error; `broken` if poof cannot
 *   format at all: it is not installed, or too old
 */
function formatText(poof, dir, text) {
  return new Promise((resolve) => {
    const child = childProcess.spawn(poof, ["fmt", "--stdin"], { cwd: dir });
    const [out, err] = [[], []];
    child.stdout.on("data", (data) => out.push(data));
    child.stderr.on("data", (data) => err.push(data));
    child.on("error", (error) => resolve({ error: error.message, broken: true }));
    child.on("close", (code) => {
      const error = Buffer.concat(err).toString();
      resolve(code === 0 ? { text: Buffer.concat(out).toString() } : { error, broken: code !== EXIT_ERROR });
    });
    child.stdin.on("error", () => {}); // poof ended before it read the text: `close` reports it
    child.stdin.end(text);
  });
}

/** Offers the formatting to VS Code; `poofPath` gives the program poof. */
function register(context, vscode, poofPath) {
  const log = vscode.window.createOutputChannel("oof format");
  let warned = false;
  const provideDocumentFormattingEdits = async (document) => {
    const before = document.getText();
    const result = await formatText(poofPath(), path.dirname(document.uri.fsPath), before);
    if (result.text === undefined) {
      log.appendLine(`${document.uri.fsPath}: ${result.error}`);
      if (result.broken && !warned) {
        warned = true;
        const hint = "The setting oof.debug.poofPath names the program; details are in the output \"oof format\".";
        vscode.window.showWarningMessage(`oof files are not formatted: '${poofPath()} fmt --stdin' failed. ${hint}`);
      }
      return [];
    }
    const all = new vscode.Range(document.positionAt(0), document.positionAt(before.length));
    return result.text === before ? [] : [vscode.TextEdit.replace(all, result.text)];
  };
  const selector = { scheme: "file", language: "oof" };
  const provider = { provideDocumentFormattingEdits };
  context.subscriptions.push(log, vscode.languages.registerDocumentFormattingEditProvider(selector, provider));
}

module.exports = { formatText, register };
