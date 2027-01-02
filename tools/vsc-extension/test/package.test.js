"use strict";

// What the packaged extension contains (`files` in package.json): `npm test`.

const assert = require("node:assert");
const fs = require("node:fs");
const path = require("node:path");
const { test } = require("node:test");

const { files, main } = require("../package.json");

const root = path.join(__dirname, "..");

test("every module the extension loads is packaged", () => {
    const pending = [path.normalize(main)];
    const seen = new Set();
    while (pending.length > 0) {
        const file = pending.pop();
        if (seen.has(file)) continue;
        seen.add(file);
        assert.ok(files.includes(file), `${file} is missing in "files" of package.json`);
        const source = fs.readFileSync(path.join(root, file), "utf8");
        for (const [, name] of source.matchAll(/require\("\.\/([^"]+)"\)/g)) pending.push(name.endsWith(".js") ? name : `${name}.js`);
    }
    assert.ok(seen.size > 1, "the modules of the extension were found");
});

test("the files to package are named in one place", () => {
    assert.ok(!fs.existsSync(path.join(root, ".vscodeignore")), "`vsce` rejects a .vscodeignore beside \"files\" in package.json");
});
