"use strict";

// The indentation of poof projects (indent.js), with a stand-in for VS Code: `npm test`.

const assert = require("node:assert");
const { test } = require("node:test");

const { projectIndent, register } = require("../indent");

const FILE = "/w/app/src/main.oof";
const indentWith = (manifest) => projectIndent(FILE, (p) => ({ "/w/app/poof.toml": manifest })[p]);

test("the indent of the nearest poof.toml", () => {
  assert.strictEqual(indentWith('[package]\nname = "a"\n\n[fmt]\nline-length = 100\nindent = 2 # small\n'), 2);
  assert.strictEqual(indentWith('[package]\nname = "a"\nindent = 3\n'), 4);
  assert.strictEqual(indentWith("[fmt]\n# indent = 2\n"), 4);
});

test("no indent outside of a project or with an invalid value", () => {
  assert.strictEqual(indentWith(undefined), undefined);
  for (const value of ["0", "17", '"2"', "2.5"]) {
    assert.strictEqual(indentWith(`[fmt]\nindent = ${value}\n`), undefined);
  }
});

test("editors follow the poof.toml when it changes", () => {
  const files = { "/w/app/poof.toml": "[fmt]\nindent = 2\n" };
  const editor = (languageId) => ({ document: { languageId, uri: { scheme: "file", fsPath: FILE } }, options: "own" });
  const [oof, other] = [editor("oof"), editor("toml")];
  const handlers = {};
  const on = (name) => (handler) => (handlers[name] = handler);
  const watcher = { onDidChange: on("change"), onDidCreate: on("create"), onDidDelete: on("delete") };
  const vscode = {
    window: { visibleTextEditors: [oof, other], onDidChangeVisibleTextEditors: on("editors") },
    workspace: { createFileSystemWatcher: () => watcher },
  };
  register({ subscriptions: [] }, vscode, (p) => files[p]);
  assert.deepStrictEqual(oof.options, { tabSize: 2, indentSize: 2, insertSpaces: true });
  assert.strictEqual(other.options, "own");
  files["/w/app/poof.toml"] = "[fmt]\nindent = 8\n";
  handlers.change();
  assert.strictEqual(oof.options.tabSize, 8);
});
