"use strict";

// The arithmetic checks that remain (hints of the language server with source `oof-hbc` and code `arithmetic`)
// underlined in green over their whole operation: VS Code draws a hint only as a few faint dots at its start.
// The colour is the theme colour `oof.arithmeticCheck`; the setting `oof.highlightArithmeticChecks` turns it off.

/** The source and the code of the diagnostics of the arithmetic checks. */
const SOURCE = "oof-hbc";
const CODE = "arithmetic";

/** The code of a diagnostic as a string: VS Code gives it as a value or as `{ value, target }`. */
function codeOf(diagnostic) {
  const code = diagnostic.code;
  return code !== null && typeof code === "object" ? code.value : code;
}

/** Whether `diagnostic` is the note of a remaining arithmetic check. */
function isArithmeticCheck(diagnostic) {
  return diagnostic.source === SOURCE && String(codeOf(diagnostic)) === CODE;
}

/** The ranges of the arithmetic checks among `diagnostics`. */
function arithmeticRanges(diagnostics) {
  return diagnostics.filter(isArithmeticCheck).map((d) => d.range);
}

/** Underlines the arithmetic checks of the visible oof editors, kept current as diagnostics and editors change. */
function register(context, vscode) {
  const decoration = vscode.window.createTextEditorDecorationType({
    // theme colours are CSS variables in the editor; `textDecoration` cannot take a `ThemeColor`
    textDecoration: "underline wavy var(--vscode-oof-arithmeticCheck)",
    overviewRulerColor: new vscode.ThemeColor("oof.arithmeticCheck"),
    overviewRulerLane: vscode.OverviewRulerLane.Right,
  });
  const enabled = () => vscode.workspace.getConfiguration("oof").get("highlightArithmeticChecks", true);
  const refresh = (editor) => {
    const oof = editor.document.languageId === "oof";
    const ranges = oof && enabled() ? arithmeticRanges(vscode.languages.getDiagnostics(editor.document.uri)) : [];
    editor.setDecorations(decoration, ranges);
  };
  const refreshAll = () => vscode.window.visibleTextEditors.forEach(refresh);
  context.subscriptions.push(
    decoration,
    vscode.languages.onDidChangeDiagnostics((event) => {
      const changed = new Set(event.uris.map((uri) => uri.toString()));
      vscode.window.visibleTextEditors.filter((e) => changed.has(e.document.uri.toString())).forEach(refresh);
    }),
    vscode.window.onDidChangeVisibleTextEditors(refreshAll),
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (event.affectsConfiguration("oof.highlightArithmeticChecks")) {
        refreshAll();
      }
    }),
  );
  refreshAll();
}

module.exports = { arithmeticRanges, isArithmeticCheck, register };
