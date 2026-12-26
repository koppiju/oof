"use strict";

// The colour themes (scripts/build-themes.js): `npm test`.

const assert = require("node:assert");
const fs = require("node:fs");
const path = require("node:path");
const { test } = require("node:test");

const { PALETTES, theme, themeFile } = require("../scripts/build-themes");
const { contributes } = require("../package.json");

const names = Object.keys(PALETTES);

/** The contrast of two colours, from 1 to 21 (WCAG). */
function contrast(a, b) {
  const luminance = (color) => {
    const [r, g, b] = [1, 3, 5].map((i) => {
      const c = parseInt(color.slice(i, i + 2), 16) / 255;
      return c <= 0.04045 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4;
    });
    return 0.2126 * r + 0.7152 * g + 0.0722 * b;
  };
  const [dark, light] = [luminance(a), luminance(b)].sort((x, y) => x - y);
  return (light + 0.05) / (dark + 0.05);
}

test("the committed themes are the generated ones, and the extension offers them", () => {
  for (const name of names) {
    assert.strictEqual(fs.readFileSync(path.join(__dirname, "..", themeFile(name)), "utf8"), theme(name));
  }
  const offered = contributes.themes.map((t) => [t.label, t.uiTheme, t.path]);
  const expected = names.map((n) => [n, PALETTES[n].type === "dark" ? "vs-dark" : "vs", `./${themeFile(n)}`]);
  assert.deepStrictEqual(offered, expected);
});

test("the defaults of the extension give attributes the colour of the theme", () => {
  // these defaults overrule the theme: they make attributes bold
  const { "editor.semanticTokenColorCustomizations": semantic, "editor.tokenColorCustomizations": textMate } =
    contributes.configurationDefaults;
  for (const { label, path: file } of contributes.themes) {
    const { attribute } = JSON.parse(fs.readFileSync(path.join(__dirname, "..", file), "utf8")).semanticTokenColors;
    const colour = attribute.foreground ?? attribute;
    assert.equal(semantic[`[${label}]`].rules["attribute:oof"].foreground, colour, label);
    assert.equal(textMate[`[${label}]`].textMateRules[0].settings.foreground, colour, label);
  }
});

test("oof files have an icon for light and dark themes", () => {
  const { icon } = contributes.languages.find((l) => l.id === "oof");
  for (const file of [icon.light, icon.dark]) {
    assert.match(fs.readFileSync(path.join(__dirname, "..", file), "utf8"), /^<svg /);
  }
});

test("every colour is valid", () => {
  for (const name of names) {
    for (const [key, color] of Object.entries(JSON.parse(theme(name)).colors)) {
      assert.match(color, /^#[0-9A-F]{6}([0-9A-F]{2})?$/, `${name}: ${key}`);
    }
  }
});

test("code is readable; comments are fainter, as on the website", () => {
  for (const name of names) {
    const { bg, surface, comment, ...rest } = PALETTES[name];
    for (const key of ["text", "keyword", "typeName", "folder", "module", "string", "number", "func", "modifier",
      "visibility", "green", "magenta", "attribute", "error", "warning", "muted"]) {
      assert.ok(contrast(rest[key], bg) >= 4.5, `${name}: ${key} ${contrast(rest[key], bg)}`);
      assert.ok(contrast(rest[key], surface) >= 4.5, `${name}: ${key} on the highlighted line ${contrast(rest[key], surface)}`);
    }
    assert.ok(contrast(comment, bg) >= 3, `${name}: comment`);
  }
});

test("each kind of keyword has a colour of its own", () => {
  for (const name of names) {
    const p = PALETTES[name];
    const kinds = [p.keyword, p.modifier, p.visibility, p.attribute, p.typeName, p.folder, p.module, p.func, p.number];
    assert.strictEqual(new Set(kinds).size, kinds.length, name);
  }
});
