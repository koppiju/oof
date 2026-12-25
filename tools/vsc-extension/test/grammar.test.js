"use strict";

// The TextMate grammar (scripts/build-grammar.js), without VS Code: `npm test`.

const assert = require("node:assert");
const fs = require("node:fs");
const path = require("node:path");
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

test("the folders of an import have a scope of their own, the module at its end another", () => {
  const rule = grammar.repository.import;
  const [, , path] = "use std.collections.map::Map".match(new RegExp(rule.match));
  const names = rule.captures[2].patterns.filter((p) => p.name.startsWith("entity.name.namespace"));
  const scope = (word) => names.find((p) => new RegExp(`^(?:${p.match})`).test(path.slice(path.indexOf(word)))).name;
  assert.deepStrictEqual(["std", "collections", "map"].map(scope),
    ["entity.name.namespace.folder.oof", "entity.name.namespace.folder.oof", "entity.name.namespace.oof"]);
});

test("the primitive types of the compiler are highlighted", () => {
  const source = path.join(__dirname, "../../../compiler/src/datastructures/types/ty.rs");
  const list = fs.readFileSync(source, "utf8").match(/PRIMITIVE_TYPE_NAMES: [^=]*=\s*\[([^\]]*)\]/)[1];
  const names = [...list.matchAll(/"(\w+)"/g)].map((m) => m[1]);
  assert.ok(names.includes("u8") && names.includes("never"), names);
  const rules = JSON.stringify(grammar).match(/\{"name":"support\.type\.primitive\.oof","match":"[^"]*"\}/g);
  assert.ok(rules && rules.length > 0);
  for (const rule of rules.map((r) => new RegExp(`^${JSON.parse(r).match}$`))) {
    assert.deepStrictEqual(names.filter((name) => !rule.test(name)), []);
  }
});
