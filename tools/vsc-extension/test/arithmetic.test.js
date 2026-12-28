"use strict";

// The selection of the arithmetic checks that are underlined (arithmetic.js), without VS Code: `npm test`.

const assert = require("node:assert");
const { test } = require("node:test");

const { arithmeticRanges, isArithmeticCheck } = require("../arithmetic");

const range = (line, from, to) => ({ start: { line, character: from }, end: { line, character: to } });

test("only the arithmetic checks of the oof checker are underlined", () => {
  const diagnostics = [
    { source: "oof-hbc", code: "arithmetic", range: range(2, 21, 26) },
    { source: "oof-hbc", range: range(3, 4, 8) },
    { source: "oof-hbc", code: "E0001", range: range(4, 0, 1) },
    { source: "other", code: "arithmetic", range: range(5, 0, 1) },
    { source: "oof-hbc", code: { value: "arithmetic", target: "https://example.invalid" }, range: range(6, 2, 7) },
  ];
  assert.deepStrictEqual(arithmeticRanges(diagnostics), [range(2, 21, 26), range(6, 2, 7)]);
});

test("a diagnostic without a code is no arithmetic check", () => {
  assert.strictEqual(isArithmeticCheck({ source: "oof-hbc", code: null, range: range(0, 0, 1) }), false);
  assert.deepStrictEqual(arithmeticRanges([]), []);
});
