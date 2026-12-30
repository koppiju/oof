"use strict";

// The ruler of poof projects (rulers.js), with a stand-in for VS Code: `npm test`.

const assert = require("node:assert");
const { test } = require("node:test");

const { DEFAULT_LENGTH, lineLength, register, rulerChange } = require("../rulers");

test("the line length of a poof.toml", () => {
  assert.strictEqual(lineLength("[fmt]\nindent = 2\nline-length = 100 # short\n"), 100);
  assert.strictEqual(lineLength('[package]\nname = "a"\n'), DEFAULT_LENGTH);
  for (const value of ["19", "1001", '"80"', "8.5"]) {
    assert.strictEqual(lineLength(`[fmt]\nline-length = ${value}\n`), undefined);
  }
});

test("the default setting of the extension is the default of poof fmt", () => {
  const defaults = require("../package.json").contributes.configurationDefaults;
  assert.deepStrictEqual(defaults["[oof]"]["editor.rulers"], [DEFAULT_LENGTH]);
});

test("a ruler is written, changed and removed, but only the extension's own", () => {
  assert.deepStrictEqual(rulerChange(100, undefined, undefined, false), [100]);
  assert.deepStrictEqual(rulerChange(80, [100], 100, false), [80]);
  assert.strictEqual(rulerChange(100, [100], 100, false), undefined);
  assert.strictEqual(rulerChange(120, [100], 100, false), null);
  assert.strictEqual(rulerChange(120, undefined, undefined, false), undefined);
  assert.strictEqual(rulerChange(undefined, [100], 100, false), undefined);
  // set by hand: in the folder, or in the settings of the user
  assert.strictEqual(rulerChange(100, [90], undefined, false), undefined);
  assert.strictEqual(rulerChange(80, [90], 100, false), undefined);
  assert.strictEqual(rulerChange(100, undefined, undefined, true), undefined);
  assert.strictEqual(rulerChange(100, [80], 80, true), null);
});

test("the ruler follows the poof.toml of the folder when it changes", async () => {
  const files = { "/w/app/poof.toml": "[fmt]\nline-length = 100\n" };
  const handlers = {};
  const on = (name) => (handler) => (handlers[name] = handler);
  let rulers;
  const settings = {
    inspect: () => ({ workspaceFolderLanguageValue: rulers }),
    update: async (key, value, target, language) => {
      assert.deepStrictEqual([key, target, language], ["rulers", "folder", true]);
      rulers = value;
    },
  };
  const folder = (dir) => ({ uri: { scheme: "file", fsPath: dir, toString: () => dir } });
  const vscode = {
    ConfigurationTarget: { WorkspaceFolder: "folder" },
    workspace: {
      workspaceFolders: [folder("/w/app"), folder("/w/other")],
      getConfiguration: () => settings,
      createFileSystemWatcher: () => ({ onDidChange: on("change"), onDidCreate: on("create") }),
      onDidChangeWorkspaceFolders: on("folders"),
    },
  };
  let state;
  const workspaceState = { get: (_, none) => state ?? none, update: async (_, value) => (state = value) };
  await register({ subscriptions: [], workspaceState }, vscode, (p) => files[p]);
  assert.deepStrictEqual(rulers, [100]);
  files["/w/app/poof.toml"] = "[fmt]\nline-length = 90\n";
  await handlers.change();
  assert.deepStrictEqual(rulers, [90]);
  files["/w/app/poof.toml"] = "[fmt]\n";
  await handlers.change();
  assert.strictEqual(rulers, undefined);
});
