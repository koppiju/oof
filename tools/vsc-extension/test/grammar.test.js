"use strict";

// The TextMate grammar (scripts/build-grammar.js), without VS Code: `npm test`.

const assert = require("node:assert");
const fs = require("node:fs");
const { test } = require("node:test");

const { grammar, OUT, text } = require("../scripts/build-grammar");

/** The scopes a rule's `name` or capture pushes, innermost last. */
const scopes = (rule) => (rule && rule.name ? rule.name.split(" ") : []);

test("the committed grammar is the generated one", () => {
  assert.strictEqual(fs.readFileSync(OUT, "utf8"), text(), "run `node scripts/build-grammar.js`");
});

test("the prefix f of an f-string is coloured like mut, the quote as a string", () => {
  const fstrings = grammar.repository.fstrings;
  const begin = new RegExp(fstrings.begin);
  assert.strictEqual('x := f"a {b}"'.match(begin)?.index, 5);
  assert.strictEqual('if"a"'.match(begin), null, "a name ending in f is no prefix");
  assert.match(scopes(fstrings.beginCaptures[1])[0], /^storage\.modifier\./);
  assert.match(scopes(fstrings.beginCaptures[2])[0], /^string\./);
  // the code in a hole is not string: its names get the colours of code
  const hole = fstrings.patterns.find((p) => p.begin === "\\{");
  assert.strictEqual(hole.contentName, "source.oof");
});

test("the keyword mut keeps its storage modifier scope", () => {
  const keywords = JSON.stringify(grammar.repository.keywords);
  assert.ok(keywords.includes("storage.modifier.$0.oof") && keywords.includes("mut"), keywords);
});
