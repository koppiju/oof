"use strict";

// The configuration resolution of the debug type `oof` (debug.js), without VS Code: `npm test`.

const assert = require("node:assert");
const path = require("node:path");
const { test } = require("node:test");

const { adapterConfig, buildPlan, findLldbDap, findProject, packageName } = require("../debug");

const tools = { oofc: "oofc", poof: "poof" };

test("a file in a poof project is debugged as the project's executable", () => {
  const files = { "/w/app/poof.toml": '[package]\nname = "app"\n[mode.release]\nname = "x"\n' };
  const project = findProject("/w/app/src/main.oof", (p) => files[p]);
  assert.deepStrictEqual(project, { dir: "/w/app", name: "app" });
  const plan = buildPlan({ program: "/w/app/src/main.oof" }, project, tools);
  assert.deepStrictEqual(plan.command, ["poof", "build", "--mode", "dev", "-g"]);
  assert.strictEqual(plan.executable, path.join("/w/app", "target", "dev", "app"));
  assert.strictEqual(plan.cwd, "/w/app");
});

test("a single file is built with oofc -g next to itself", () => {
  assert.strictEqual(findProject("/tmp/a/hello.oof", () => undefined), undefined);
  const plan = buildPlan({ program: "/tmp/a/hello.oof" }, undefined, tools);
  assert.deepStrictEqual(plan.command, ["oofc", "build", "-g", "/tmp/a/hello.oof", "-o", "/tmp/a/hello"]);
  assert.strictEqual(plan.executable, "/tmp/a/hello");
});

test("an executable is debugged as it is", () => {
  const plan = buildPlan({ program: "/bin/app" }, undefined, tools);
  assert.strictEqual(plan.command, undefined);
  assert.strictEqual(plan.executable, "/bin/app");
});

test("the formatters are imported before the target exists, the panic breakpoints after", () => {
  const commands = ['command script import "/c/oof_lldb.py"', "oof-break-panics"];
  const config = adapterConfig({ name: "d", program: "/a.oof", args: ["x"] }, "/a", commands);
  assert.deepStrictEqual(config.initCommands, ['command script import "/c/oof_lldb.py"']);
  assert.deepStrictEqual(config.preRunCommands, ["oof-break-panics"]);
  assert.strictEqual(config.program, "/a");
  assert.deepStrictEqual(config.args, ["x"]);
});

test("lldb-dap comes from the setting or the PATH", () => {
  const present = new Set(["/opt/llvm/lldb-dap", "/usr/bin/lldb-vscode"]);
  const exists = (p) => present.has(p);
  assert.strictEqual(findLldbDap("/opt/llvm/lldb-dap", "", exists), "/opt/llvm/lldb-dap");
  assert.strictEqual(findLldbDap("/missing", "/usr/bin", exists), undefined);
  assert.strictEqual(findLldbDap("", ["/usr/bin", "/opt/llvm"].join(path.delimiter), exists), "/opt/llvm/lldb-dap");
  assert.strictEqual(findLldbDap("", "/usr/bin", exists), "/usr/bin/lldb-vscode");
  assert.strictEqual(findLldbDap("", "/nowhere", exists), undefined);
});

test("the package name is read from the package table only", () => {
  assert.strictEqual(packageName('[dependencies]\nname = "x"\n[package]\nname = "p"\n'), "p");
  assert.strictEqual(packageName("[package]\n"), undefined);
});
