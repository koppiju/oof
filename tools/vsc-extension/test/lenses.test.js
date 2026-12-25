"use strict";

// The tooltips of the code lenses (lenses.js), without VS Code: `npm test`.

const assert = require("node:assert");
const { test } = require("node:test");

const { withTooltips } = require("../lenses");

test("a lens shows the tooltip of its data", () => {
  const [pure, plain] = withTooltips([
    { command: { title: "@pure" }, data: { tooltip: "no side effects" } },
    { command: { title: "run" } },
  ]);
  assert.strictEqual(pure.command.tooltip, "no side effects");
  assert.deepStrictEqual(plain, { command: { title: "run" } });
});

test("no lenses stay no lenses", () => {
  assert.strictEqual(withTooltips(null), null);
  assert.strictEqual(withTooltips(undefined), undefined);
});
