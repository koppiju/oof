"use strict";

// The ruler of `.oof` files in a poof project: it stands at the `line-length` of the table `[fmt]` in `poof.toml`, where
// `poof fmt` breaks lines. The default is a default setting of the extension (`package.json`). Another length is
// written to the settings of the workspace folder (`.vscode/settings.json`), since VS Code has no other way to set
// rulers. A ruler that somebody else has set for oof stays.

const path = require("path");

const { manifestValue } = require("./project");

/** The `line-length` of `poof fmt` without a setting; the ruler in `package.json`. */
const DEFAULT_LENGTH = 120;

/** Where the extension remembers the ruler it has written for each workspace folder. */
const WRITTEN = "oof.writtenRulers";

/** The line length that the `poof.toml` with the text `manifest` sets; `undefined` if the value is not valid. */
function lineLength(manifest) {
  const value = manifestValue(manifest, "fmt", "line-length");
  if (value === undefined) {
    return DEFAULT_LENGTH;
  }
  const digits = value.match(/^(\d+)\s*(#.*)?$/);
  const length = digits ? Number(digits[1]) : 0;
  return length >= 20 && length <= 1000 ? length : undefined;
}

/**
 * The change of a folder's ruler: the new setting, where `null` removes it, or `undefined` to leave it.
 * @param {number | undefined} length the line length of the project
 * @param {number[] | undefined} current the rulers that the settings of the folder have for oof
 * @param {number | undefined} written the ruler that the extension has written there
 * @param {boolean} own whether the settings of the user have rulers for oof
 */
function rulerChange(length, current, written, own) {
  const ours = written !== undefined && current?.length === 1 && current[0] === written;
  if (length === undefined || (current !== undefined && !ours)) {
    return undefined;
  }
  if (length === DEFAULT_LENGTH || own) {
    return ours ? null : undefined;
  }
  return ours && written === length ? undefined : [length];
}

/** Keeps the rulers of the workspace folders that are poof projects as their `poof.toml` says. */
function register(context, vscode, read) {
  const update = async (folder) => {
    const manifest = folder.uri.scheme === "file" ? read(path.join(folder.uri.fsPath, "poof.toml")) : undefined;
    if (manifest === undefined) {
      return;
    }
    const settings = vscode.workspace.getConfiguration("editor", { uri: folder.uri, languageId: "oof" });
    const set = settings.inspect("rulers") ?? {};
    const written = context.workspaceState.get(WRITTEN, {});
    const key = folder.uri.toString();
    const current = set.workspaceFolderLanguageValue ?? set.workspaceLanguageValue;
    const change = rulerChange(lineLength(manifest), current, written[key], set.globalLanguageValue !== undefined);
    if (change === undefined) {
      return;
    }
    await settings.update("rulers", change ?? undefined, vscode.ConfigurationTarget.WorkspaceFolder, true);
    await context.workspaceState.update(WRITTEN, { ...written, [key]: change?.[0] });
  };
  // one after the other: each reads what the one before has written
  let pending = Promise.resolve();
  const updateAll = () => {
    for (const folder of vscode.workspace.workspaceFolders ?? []) {
      pending = pending.then(() => update(folder)).catch((e) => console.error("oof: cannot set the ruler:", e));
    }
    return pending;
  };
  const manifests = vscode.workspace.createFileSystemWatcher("**/poof.toml");
  context.subscriptions.push(
    manifests,
    manifests.onDidChange(updateAll),
    manifests.onDidCreate(updateAll),
    vscode.workspace.onDidChangeWorkspaceFolders(updateAll),
  );
  return updateAll();
}

module.exports = { DEFAULT_LENGTH, lineLength, register, rulerChange };
