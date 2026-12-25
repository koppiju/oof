"use strict";

// The poof project around a file: the nearest `poof.toml`, and the settings the extension reads from it.

const path = require("path");

/**
 * The nearest `poof.toml` in the directory of `file` or above it (`undefined` if there is none).
 * @param {string} file
 * @param {(p: string) => string | undefined} read the text of a file, `undefined` if there is none
 * @returns {{ dir: string, text: string } | undefined}
 */
function findManifest(file, read) {
  let dir = path.dirname(path.resolve(file));
  for (;;) {
    const text = read(path.join(dir, "poof.toml"));
    if (text !== undefined) {
      return { dir, text };
    }
    const parent = path.dirname(dir);
    if (parent === dir) {
      return undefined;
    }
    dir = parent;
  }
}

/** The source text after `key =` in the table `[table]` of the TOML text `manifest` (`undefined` if it is not set). */
function manifestValue(manifest, table, key) {
  let inTable = false;
  for (const line of manifest.split(/\r?\n/)) {
    const header = line.match(/^\s*\[([^\]]+)\]/);
    if (header) {
      inTable = header[1].trim() === table;
      continue;
    }
    const entry = inTable && line.match(/^\s*([\w-]+)\s*=\s*(.*)$/);
    if (entry && entry[1] === key) {
      return entry[2];
    }
  }
  return undefined;
}

module.exports = { findManifest, manifestValue };
