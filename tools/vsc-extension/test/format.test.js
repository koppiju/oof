"use strict";

// Formatting with a stand-in for poof and VS Code (format.js): `npm test`.

const assert = require("node:assert");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { test } = require("node:test");

const { register } = require("../format");

/** What the provider returns for `text`, and the warnings, with a poof that is the shell script `script`. */
async function format(script, text, runs = 1) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "oof-format-"));
  const poof = path.join(dir, "poof");
  if (script !== undefined) {
    fs.writeFileSync(poof, `#!/bin/sh\n${script}\n`, { mode: 0o755 });
  }
  let provider;
  const warnings = [];
  const vscode = {
    Range: class {
      constructor(start, end) {
        Object.assign(this, { start, end });
      }
    },
    TextEdit: { replace: (range, newText) => ({ range: { ...range }, newText }) },
    window: { createOutputChannel: () => ({ appendLine() {} }), showWarningMessage: (m) => warnings.push(m) },
    languages: { registerDocumentFormattingEditProvider: (_, p) => (provider = p) },
  };
  register({ subscriptions: [] }, vscode, () => poof);
  const document = { getText: () => text, uri: { fsPath: path.join(dir, "a.oof") }, positionAt: (offset) => offset };
  let edits;
  for (let run = 0; run < runs; run++) {
    edits = await provider.provideDocumentFormattingEdits(document);
  }
  fs.rmSync(dir, { recursive: true });
  return { edits, warnings };
}

test("the text of the editor is replaced by the formatted one", async () => {
  const { edits, warnings } = await format('[ "$*" = "fmt --stdin" ] && tr a b', "aä\n");
  assert.deepStrictEqual(edits, [{ range: { start: 0, end: 3 }, newText: "bä\n" }]);
  assert.deepStrictEqual(warnings, []);
});

test("a formatted text and one with a syntax error stay unchanged, without a warning", async () => {
  assert.deepStrictEqual(await format("cat", "x\n"), { edits: [], warnings: [] });
  assert.deepStrictEqual(await format("echo partial; exit 1", "x\n"), { edits: [], warnings: [] });
});

test("a missing or too old poof is reported once", async () => {
  for (const script of [undefined, "exit 2"]) {
    const { edits, warnings } = await format(script, "x\n", 2);
    assert.deepStrictEqual(edits, []);
    assert.strictEqual(warnings.length, 1);
  }
});
