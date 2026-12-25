"use strict";

// The indentation of `.oof` files in a poof project: editors use the `indent` of the table `[fmt]` in `poof.toml`, so
// that typing gives the layout of `poof fmt`. Only the open editors are set, no settings file is written.

const { findManifest, manifestValue } = require("./project");

/** The `indent` of `poof fmt` without a setting. */
const DEFAULT_INDENT = 4;

/**
 * The spaces per level in the project of `file`; `undefined` outside of a project, or if the value is not valid.
 * @param {string} file
 * @param {(p: string) => string | undefined} read the text of a file, `undefined` if there is none
 */
function projectIndent(file, read) {
  const manifest = findManifest(file, read);
  if (!manifest) {
    return undefined;
  }
  const value = manifestValue(manifest.text, "fmt", "indent");
  if (value === undefined) {
    return DEFAULT_INDENT;
  }
  const digits = value.match(/^(\d+)\s*(#.*)?$/);
  const indent = digits ? Number(digits[1]) : 0;
  return indent >= 1 && indent <= 16 ? indent : undefined;
}

/** Keeps the indentation of the visible oof editors as the `poof.toml` of their project says. */
function register(context, vscode, read) {
  const apply = (editors) => {
    for (const editor of editors) {
      const { languageId, uri } = editor.document;
      const indent = languageId === "oof" && uri.scheme === "file" ? projectIndent(uri.fsPath, read) : undefined;
      if (indent !== undefined) {
        editor.options = { tabSize: indent, indentSize: indent, insertSpaces: true };
      }
    }
  };
  const applyToAll = () => apply(vscode.window.visibleTextEditors);
  const manifests = vscode.workspace.createFileSystemWatcher("**/poof.toml");
  context.subscriptions.push(
    manifests,
    manifests.onDidChange(applyToAll),
    manifests.onDidCreate(applyToAll),
    manifests.onDidDelete(applyToAll),
    vscode.window.onDidChangeVisibleTextEditors(apply),
  );
  applyToAll();
}

module.exports = { projectIndent, register };
