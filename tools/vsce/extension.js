"use strict";

// Thin client of the oof language server: starts `oofc lsp` (setting `oof.server.path`) and shows its diagnostics.
// Syntax colouring comes from the TextMate grammar and works without the server.

const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

/** @type {LanguageClient | undefined} */
let client;

function activate(context) {
  const path = vscode.workspace.getConfiguration("oof").get("server.path", "oofc");
  if (!path) {
    return;
  }
  const server = { command: path, args: ["lsp"] };
  client = new LanguageClient(
    "oof",
    "oof language server",
    { run: server, debug: server },
    { documentSelector: [{ scheme: "file", language: "moof" }] },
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
