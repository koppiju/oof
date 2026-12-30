"use strict";

// Thin client of the oof language server: starts `oofc lsp` (setting `oof.server.path`) and shows its diagnostics.
// The `oof` settings go to the server as its initialization options and again whenever they change.
// Syntax colouring comes from the TextMate grammar and works without the server. Debugging (debug type `oof`,
// lldb-dap) is in `debug.js`, the indentation of poof projects in `indent.js`, their ruler in
// `rulers.js`, formatting in `format.js`.

const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");
const debug = require("./debug");
const format = require("./format");
const indent = require("./indent");
const rulers = require("./rulers");
const { withTooltips } = require("./lenses");

/** @type {LanguageClient | undefined} */
let client;

function activate(context) {
  debug.register(context, vscode);
  indent.register(context, vscode, debug.readText);
  rulers.register(context, vscode, debug.readText);
  format.register(context, vscode, () => vscode.workspace.getConfiguration("oof").get("debug.poofPath") || "poof");
  const settings = vscode.workspace.getConfiguration("oof");
  const path = settings.get("server.path", "oofc");
  if (!path) {
    return;
  }
  const server = { command: path, args: ["lsp"] };
  client = new LanguageClient(
    "oof",
    "oof language server",
    { run: server, debug: server },
    {
      documentSelector: [{ scheme: "file", language: "oof" }],
      initializationOptions: {
        inlayHints: {
          types: {
            enabled: settings.get("inlayHints.types.enabled", true),
            whenObvious: settings.get("inlayHints.types.whenObvious", false),
          },
          implicitConversions: settings.get("inlayHints.implicitConversions", false),
        },
        inferredAttributes: settings.get("inferredAttributes", "codelens"),
        diagnostics: { delay: settings.get("diagnostics.delay", 200) },
        flags: settings.get("flags", []),
      },
      synchronize: { configurationSection: "oof" },
      middleware: {
        provideCodeLenses: async (document, token, next) => withTooltips(await next(document, token)),
      },
    },
  );
  client.start().catch((error) => {
    vscode.window.showWarningMessage(
      `Could not start the oof language server '${path} lsp' (setting oof.server.path): ${error.message}`,
    );
  });
  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (event.affectsConfiguration("oof.server.path")) {
        vscode.window.showInformationMessage("Reload the window to restart the oof language server.");
      }
    }),
  );
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = {
  activate,
  deactivate,
};
