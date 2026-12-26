"use strict";

// Generates the colour themes "oof Light" and "oof Dark" (themes/*.json) from the palettes below: `node
// scripts/build-themes.js`. The colours of words have about the same lightness and saturation (in OKLCH) and differ
// in hue; declaration keywords are a little darker. The variants of enums, with `some` and `none`, share the colour
// of `pub`, and `true` and `false` that of `mut`. Attributes are a slate blue, and functions a fainter yellow than
// in the default themes of VS Code. Variables and fields have the colour of the text, numbers a pale green, and
// modules a slate blue, with a fainter shade for the folders before them. The background is tinted with the violet
// of the website, and the colours of the window are mixed from the palette.
// `npm test` checks that the committed themes are the generated ones and that their text is readable.

const fs = require("fs");
const path = require("path");

const PALETTES = {
  "oof Light": {
    type: "light",
    bg: "#FBFAFF", surface: "#F3F1FF", border: "#E2DDF7", text: "#2F2945", muted: "#645F78", hint: "#918F98",
    primary: "#7C5FE0", onPrimary: "#FFFFFF", accent: "#2F9C92", link: "#6E52D1",
    keyword: "#8646BF", typeName: "#1C7A6E", string: "#B83266",
    folder: "#616F90", module: "#485986", number: "#566F4C", comment: "#817E8F", func: "#6C614E",
    modifier: "#4349BB", visibility: "#1A759B", attribute: "#475F92",
    blue: "#1869BB", yellow: "#464B63", green: "#43701F", magenta: "#A02BA8", error: "#C22F4D", warning: "#9A5B00",
  },
  "oof Dark": {
    type: "dark",
    bg: "#141120", surface: "#1C182B", border: "#2F2847", text: "#E8E6F3", muted: "#ABA7C2", hint: "#7A7983",
    primary: "#C4B5FD", onPrimary: "#1A1726", accent: "#7DD3C8", link: "#D6CCFE",
    keyword: "#CFABF8", typeName: "#57D2BF", string: "#F79BB4",
    folder: "#7F8DAC", module: "#AABBDA", number: "#B6CDAA", comment: "#787588", func: "#D9DAC6",
    modifier: "#93A2F8", visibility: "#5ACBED", attribute: "#93A7CF",
    blue: "#8EC3FA", yellow: "#E1D1BC", green: "#BEE3A0", magenta: "#F09CF0", error: "#FF8A9E", warning: "#F0B860",
  },
};

/** The file of the theme `name`, relative to the extension. */
function themeFile(name) {
  return `themes/${name.toLowerCase().replace(" ", "-")}-color-theme.json`;
}

/** `color` with the opacity `percent`. */
function fade(color, percent) {
  return color + Math.round((percent / 100) * 255).toString(16).padStart(2, "0").toUpperCase();
}

/** `percent` of `a` mixed with `b`. */
function mix(a, b, percent) {
  const channel = (color, i) => parseInt(color.slice(i, i + 2), 16);
  const mixed = [1, 3, 5].map((i) => Math.round((channel(a, i) * percent + channel(b, i) * (100 - percent)) / 100));
  return "#" + mixed.map((c) => c.toString(16).padStart(2, "0")).join("").toUpperCase();
}

/** The colours of the window. */
function windowColors(p) {
  const { bg, surface, border, text, muted, primary, onPrimary, accent } = p;
  const colors = {
    foreground: text, descriptionForeground: muted, disabledForeground: fade(muted, 60), errorForeground: p.error,
    focusBorder: primary, "icon.foreground": muted, "selection.background": fade(primary, 35),
    "textLink.foreground": p.link, "textLink.activeForeground": primary, "textCodeBlock.background": surface,
    "textPreformat.foreground": p.blue, "textBlockQuote.background": surface, "textBlockQuote.border": primary,
    "widget.border": border, "widget.shadow": fade("#000000", p.type === "dark" ? 40 : 15),
    "progressBar.background": primary, "badge.background": primary, "badge.foreground": onPrimary,

    "button.background": primary, "button.foreground": onPrimary, "button.hoverBackground": mix(primary, text, 85),
    "button.secondaryBackground": border, "button.secondaryForeground": text,
    "checkbox.background": bg, "checkbox.border": muted, "checkbox.foreground": text,
    "dropdown.background": bg, "dropdown.border": border, "dropdown.foreground": text,
    "input.background": bg, "input.border": border, "input.foreground": text, "input.placeholderForeground": muted,
    "inputOption.activeBackground": fade(primary, 30), "inputOption.activeForeground": text,
    "inputValidation.errorBackground": mix(p.error, bg, 15), "inputValidation.errorBorder": p.error,
    "inputValidation.warningBackground": mix(p.warning, bg, 15), "inputValidation.warningBorder": p.warning,
    "inputValidation.infoBackground": mix(p.blue, bg, 15), "inputValidation.infoBorder": p.blue,
    "scrollbarSlider.background": fade(muted, 25), "scrollbarSlider.hoverBackground": fade(muted, 40),
    "scrollbarSlider.activeBackground": fade(muted, 55),

    "list.activeSelectionBackground": fade(primary, 25), "list.activeSelectionForeground": text,
    "list.inactiveSelectionBackground": fade(primary, 15), "list.hoverBackground": fade(primary, 10),
    "list.focusOutline": primary, "list.highlightForeground": primary, "list.errorForeground": p.error,
    "list.warningForeground": p.warning, "tree.indentGuidesStroke": border,

    "titleBar.activeBackground": surface, "titleBar.activeForeground": text, "titleBar.border": border,
    "titleBar.inactiveBackground": surface, "titleBar.inactiveForeground": muted,
    "activityBar.background": surface, "activityBar.foreground": primary, "activityBar.border": border,
    "activityBar.inactiveForeground": muted, "activityBar.activeBorder": primary,
    "activityBarBadge.background": primary, "activityBarBadge.foreground": onPrimary,
    "sideBar.background": surface, "sideBar.foreground": text, "sideBar.border": border,
    "sideBarTitle.foreground": muted, "sideBarSectionHeader.background": surface, "sideBarSectionHeader.border": border,
    "statusBar.background": surface, "statusBar.foreground": muted, "statusBar.border": border,
    "statusBar.debuggingBackground": primary, "statusBar.debuggingForeground": onPrimary,
    "statusBarItem.remoteBackground": primary, "statusBarItem.remoteForeground": onPrimary,
    "editorGroup.border": border, "editorGroupHeader.tabsBackground": surface, "editorGroupHeader.tabsBorder": border,
    "tab.activeBackground": bg, "tab.activeForeground": text, "tab.activeBorderTop": primary, "tab.border": border,
    "tab.inactiveBackground": surface, "tab.inactiveForeground": muted, "tab.hoverBackground": bg,
    "breadcrumb.foreground": muted, "breadcrumb.focusForeground": text, "breadcrumb.activeSelectionForeground": primary,
    "panel.background": bg, "panel.border": border, "panelTitle.activeBorder": primary,
    "panelTitle.activeForeground": text, "panelTitle.inactiveForeground": muted,
    "menu.background": surface, "menu.foreground": text, "menu.border": border,
    "menu.selectionBackground": fade(primary, 25), "menu.selectionForeground": text, "menu.separatorBackground": border,
    "notifications.background": surface, "notifications.foreground": text, "notifications.border": border,
    "quickInput.background": surface, "quickInput.foreground": text, "pickerGroup.border": border,
    "pickerGroup.foreground": primary, "keybindingLabel.foreground": text,

    "editor.background": bg, "editor.foreground": text, "editorCursor.foreground": primary,
    "editorLineNumber.foreground": p.comment, "editorLineNumber.activeForeground": text,
    "editor.lineHighlightBackground": surface, "editor.selectionBackground": fade(primary, 30),
    "editor.inactiveSelectionBackground": fade(primary, 18), "editor.selectionHighlightBackground": fade(accent, 20),
    "editor.wordHighlightBackground": fade(accent, 18), "editor.wordHighlightStrongBackground": fade(accent, 30),
    "editor.findMatchBackground": fade(p.yellow, 45), "editor.findMatchHighlightBackground": fade(p.yellow, 22),
    "editor.hoverHighlightBackground": fade(primary, 15), "editorLink.activeForeground": p.link,
    "editorIndentGuide.background1": border, "editorIndentGuide.activeBackground1": muted,
    "editorWhitespace.foreground": border, "editorRuler.foreground": border, "editorCodeLens.foreground": muted,
    "editorInlayHint.background": surface, "editorInlayHint.foreground": p.hint,
    "editorBracketMatch.background": fade(primary, 20), "editorBracketMatch.border": primary,
    "editorBracketHighlight.foreground1": p.keyword, "editorBracketHighlight.foreground2": p.typeName,
    "editorBracketHighlight.foreground3": p.blue, "editorBracketHighlight.unexpectedBracket.foreground": p.error,
    "editorWidget.background": surface, "editorWidget.border": border, "editorHoverWidget.background": surface,
    "editorHoverWidget.border": border, "editorSuggestWidget.background": surface, "editorSuggestWidget.border": border,
    "editorSuggestWidget.highlightForeground": primary, "editorSuggestWidget.selectedBackground": fade(primary, 25),
    "editorSuggestWidget.selectedForeground": text, "peekView.border": primary, "peekViewEditor.background": surface,
    "peekViewResult.background": surface, "peekViewTitle.background": surface,
    "editorError.foreground": p.error, "editorWarning.foreground": p.warning, "editorInfo.foreground": p.blue,
    "editorHint.foreground": accent, "editorUnnecessaryCode.opacity": "#000000A0",
    "editorGutter.addedBackground": p.green, "editorGutter.modifiedBackground": p.blue,
    "editorGutter.deletedBackground": p.error, "editorOverviewRuler.border": border,
    "diffEditor.insertedTextBackground": fade(p.green, 20), "diffEditor.removedTextBackground": fade(p.error, 20),
    "gitDecoration.addedResourceForeground": p.green, "gitDecoration.untrackedResourceForeground": p.green,
    "gitDecoration.modifiedResourceForeground": p.blue, "gitDecoration.deletedResourceForeground": p.error,
    "gitDecoration.conflictingResourceForeground": p.magenta, "gitDecoration.ignoredResourceForeground": p.comment,
    "debugIcon.breakpointForeground": p.error, "editor.stackFrameHighlightBackground": fade(p.yellow, 25),

    "terminal.background": bg, "terminal.foreground": text, "terminalCursor.foreground": primary,
  };
  const ansi = {
    Black: p.type === "dark" ? border : text, Red: p.error, Green: p.green, Yellow: p.yellow, Blue: p.blue,
    Magenta: p.magenta, Cyan: p.typeName, White: p.type === "dark" ? text : muted,
  };
  for (const [name, color] of Object.entries(ansi)) {
    colors[`terminal.ansi${name}`] = color;
    colors[`terminal.ansiBright${name}`] = name === "Black" ? muted : mix(color, text, 85);
  }
  return colors;
}

/** The colours of the words, by the scopes that the grammars of all languages share; a later rule wins. */
function tokenColors(p) {
  const rule = (foreground, scope, fontStyle) => ({ scope, settings: { foreground, ...(fontStyle && { fontStyle }) } });
  return [
    rule(p.text, ["source", "variable", "punctuation", "keyword.operator", "meta.embedded"]),
    rule(p.comment, ["comment", "punctuation.definition.comment"], "italic"),
    rule(p.string, ["string", "punctuation.definition.string"]),
    rule(p.number, ["constant.numeric", "constant.character.escape", "constant.other.placeholder"]),
    rule(p.keyword, ["keyword", "keyword.control", "keyword.operator.new", "keyword.operator.expression", "variable.language"]),
    rule(p.modifier, ["storage.type", "storage.modifier", "constant.language"]),
    rule(p.typeName, [
      "entity.name.type", "entity.name.class", "entity.other.inherited-class", "support.type",
      "support.class", "entity.name.tag",
    ]),
    rule(p.module, ["entity.name.namespace"]),
    rule(p.folder, ["entity.name.namespace.folder"]),
    rule(p.func, ["entity.name.function", "support.function", "meta.function-call.generic"]),
    // `pub` has the scope of variants in the grammar
    rule(p.visibility, [
      "variable.other.enummember", "variable.other.constant", "support.constant", "storage.modifier.override",
      "constant.language.none", "constant.language.some",
    ]),
    rule(p.attribute, ["entity.other.attribute-name", "meta.decorator", "entity.name.function.decorator"]),
    rule(p.error, ["invalid"]),
    rule(p.primary, ["markup.heading", "markup.heading entity.name"], "bold"),
    { scope: "markup.bold", settings: { fontStyle: "bold" } },
    { scope: "markup.italic", settings: { fontStyle: "italic" } },
    rule(p.blue, ["markup.inline.raw", "markup.fenced_code"]),
    rule(p.link, ["markup.underline.link"]),
    rule(p.green, ["markup.inserted"]),
    rule(p.error, ["markup.deleted"]),
  ];
}

/** The colours of the words that a language server classifies: the same as those of the scopes. */
function semanticTokenColors(p) {
  return {
    namespace: p.module, type: p.typeName, struct: p.typeName, class: p.typeName, enum: p.typeName,
    interface: p.typeName, typeParameter: p.typeName, function: p.func, method: p.func, macro: p.func,
    property: p.text, parameter: p.text, variable: p.text, enumMember: p.visibility, keyword: p.keyword,
    declarationKeyword: p.modifier, modifierKeyword: p.modifier, visibilityModifier: p.visibility,
    overrideModifier: p.visibility,
    constantKeyword: p.modifier, variantKeyword: p.visibility, attribute: p.attribute, decorator: p.attribute,
    string: p.string, number: p.number, comment: p.comment,
  };
}

/** The theme `name` as the text of its file. */
function theme(name) {
  const p = PALETTES[name];
  const content = {
    $schema: "vscode://schemas/color-theme",
    name,
    type: p.type,
    semanticHighlighting: true,
    colors: windowColors(p),
    tokenColors: tokenColors(p),
    semanticTokenColors: semanticTokenColors(p),
  };
  return JSON.stringify(content, null, 2) + "\n";
}

if (require.main === module) {
  for (const name of Object.keys(PALETTES)) {
    fs.writeFileSync(path.join(__dirname, "..", themeFile(name)), theme(name));
  }
}

module.exports = { PALETTES, theme, themeFile };
