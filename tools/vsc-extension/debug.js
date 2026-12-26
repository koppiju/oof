"use strict";

// Debugging oof programs (D245): the debug type `oof` runs LLVM's `lldb-dap` on the program, built with debug
// information first (`poof build` in a project, `oofc build -g` for a single file), with the oof formatters and the
// panic breakpoints of `oofc debug-support` loaded. The functions without `vscode` in their parameters are plain
// (tested by `test/debug.test.js`); `register` connects them to VS Code.

const childProcess = require("child_process");
const fs = require("fs");
const path = require("path");

/** The names under which the DAP server of lldb is installed, newest first (`lldb-vscode` before LLVM 18). */
const LLDB_DAP_NAMES = ["lldb-dap", "lldb-dap-21", "lldb-dap-20", "lldb-dap-19", "lldb-dap-18", "lldb-vscode"];

/**
 * The project around `file`: the nearest directory above it with a `poof.toml`, and the package name it declares
 * (`undefined` if the file is not in a project).
 * @param {string} file
 * @param {(p: string) => string | undefined} read the text of a file, `undefined` if there is none
 */
function findProject(file, read) {
  let dir = path.dirname(path.resolve(file));
  for (;;) {
    const manifest = read(path.join(dir, "poof.toml"));
    if (manifest !== undefined) {
      const name = packageName(manifest);
      return name ? { dir, name } : undefined;
    }
    const parent = path.dirname(dir);
    if (parent === dir) {
      return undefined;
    }
    dir = parent;
  }
}

/** The `name` of the `[package]` table of a `poof.toml`. */
function packageName(manifest) {
  let inPackage = false;
  for (const line of manifest.split(/\r?\n/)) {
    const table = line.match(/^\s*\[([^\]]+)\]/);
    if (table) {
      inPackage = table[1].trim() === "package";
      continue;
    }
    const name = inPackage && line.match(/^\s*name\s*=\s*"([^"]*)"/);
    if (name) {
      return name[1];
    }
  }
  return undefined;
}

/**
 * How the program of a launch configuration is built and where the executable is: in a project `poof build`
 * (mode `dev`, which has debug information), else `oofc build -g` of the file.
 * @param {{program: string, mode?: string}} config
 * @param {{dir: string, name: string} | undefined} project
 * @param {{oofc: string, poof: string}} tools
 */
function buildPlan(config, project, tools) {
  if (!config.program.endsWith(".oof")) {
    return { command: undefined, executable: config.program, cwd: path.dirname(config.program) };
  }
  if (project) {
    const mode = config.mode || "dev";
    // `poof debug` forces debug information in every mode; a build for VS Code asks for it explicitly
    return {
      command: [tools.poof, "build", "--mode", mode, "-g"],
      executable: path.join(project.dir, "target", mode, project.name),
      cwd: project.dir,
    };
  }
  const executable = config.program.slice(0, -".oof".length);
  return {
    command: [tools.oofc, "build", "-g", config.program, "-o", executable],
    executable,
    cwd: path.dirname(config.program),
  };
}

/**
 * The launch configuration for `lldb-dap`: the executable, the arguments, and the commands of `oofc debug-support
 * --lldb-commands` (`supportCommands`): the import of the formatters runs before the target exists, the panic
 * breakpoints after.
 */
function adapterConfig(config, executable, supportCommands) {
  const imports = supportCommands.filter((c) => c.startsWith("command script import"));
  const others = supportCommands.filter((c) => !c.startsWith("command script import"));
  return {
    ...config,
    type: "oof",
    request: "launch",
    program: executable,
    args: config.args || [],
    cwd: config.cwd || path.dirname(executable),
    initCommands: [...imports, ...(config.initCommands || [])],
    preRunCommands: [...others, ...(config.preRunCommands || [])],
  };
}

/**
 * The DAP server of lldb: the setting `oof.debug.lldbDap`, else the first of `LLDB_DAP_NAMES` on the `PATH`.
 * @param {string} setting
 * @param {string} searchPath the value of `PATH`
 * @param {(p: string) => boolean} isExecutable
 */
function findLldbDap(setting, searchPath, isExecutable) {
  if (setting) {
    return isExecutable(setting) ? setting : undefined;
  }
  const dirs = (searchPath || "").split(path.delimiter).filter((d) => d);
  for (const name of LLDB_DAP_NAMES) {
    for (const dir of dirs) {
      const candidate = path.join(dir, name);
      if (isExecutable(candidate)) {
        return candidate;
      }
    }
  }
  return undefined;
}

/**
 * Whether a stack frame's source belongs to the C parts the compiler adds to a program: the runtime (in the runtime
 * cache, `<cache>/oof/rt/<key>/`) and the glue and bridge of the build (`<exe>.c.d/`).
 * @param {string | undefined} file
 */
function isRuntimeSource(file) {
  if (!file || file.endsWith(".oof")) {
    return false;
  }
  const parts = file.split(/[\\/]/);
  const rt = parts.lastIndexOf("rt");
  return (rt > 0 && parts[rt - 1] === "oof") || parts.some((d) => d.endsWith(".c.d"));
}

/**
 * Marks the frames of the runtime and the glue in the body of a `stackTrace` response as `subtle` with a
 * `deemphasize`d source, so that VS Code shows the innermost frame of oof code when the program stops in the runtime
 * (a panic or a failed runtime check); the C frames stay in the call stack.
 * @param {{stackFrames?: {presentationHint?: string, source?: {path?: string, presentationHint?: string}}[]}} body
 */
function deemphasizeRuntimeFrames(body) {
  for (const frame of (body && body.stackFrames) || []) {
    if (frame.source && isRuntimeSource(frame.source.path)) {
      frame.presentationHint = "subtle";
      frame.source.presentationHint = "deemphasize";
    }
  }
  return body;
}

/**
 * Removes the exception breakpoint filters of other languages (C++ and Objective-C catch/throw) from the
 * capabilities in the body of an `initialize` response: oof has no exceptions, and its panics and failed runtime
 * checks always stop the program (the panic breakpoints of `oofc debug-support`).
 * @param {{exceptionBreakpointFilters?: unknown[]}} body
 */
function withoutForeignExceptionFilters(body) {
  if (body && body.exceptionBreakpointFilters) {
    body.exceptionBreakpointFilters = [];
  }
  return body;
}

/**
 * The words of a command line as a shell splits them: separated by blanks, `"..."` and `'...'` quote, a backslash
 * escapes the next character (outside single quotes).
 * @param {string} line
 */
function splitArgs(line) {
  const args = [];
  let word = "";
  let inWord = false;
  let quote = "";
  for (let i = 0; i < line.length; i++) {
    const c = line[i];
    if (quote) {
      if (c === quote) {
        quote = "";
      } else if (c === "\\" && quote === '"' && i + 1 < line.length) {
        word += line[++i];
      } else {
        word += c;
      }
    } else if (c === '"' || c === "'") {
      quote = c;
      inWord = true;
    } else if (c === "\\" && i + 1 < line.length) {
      word += line[++i];
      inWord = true;
    } else if (/\s/.test(c)) {
      if (inWord) {
        args.push(word);
      }
      word = "";
      inWord = false;
    } else {
      word += c;
      inWord = true;
    }
  }
  if (inWord) {
    args.push(word);
  }
  return args;
}

/**
 * A debug adapter that runs `lldb-dap` and passes the messages through, with the runtime frames of every
 * `stackTrace` response deemphasized (`deemphasizeRuntimeFrames`).
 */
class LldbDapProxy {
  constructor(dap, vscode) {
    this.emitter = new vscode.EventEmitter();
    this.onDidSendMessage = this.emitter.event;
    this.buffer = Buffer.alloc(0);
    this.child = childProcess.spawn(dap, [], { stdio: ["pipe", "pipe", "inherit"] });
    this.child.stdout.on("data", (data) => this.receive(data));
    this.child.on("exit", () => this.emitter.fire({ type: "event", event: "terminated", seq: 0 }));
  }

  /** Parses the `Content-Length` framed messages of lldb-dap and passes them on. */
  receive(data) {
    this.buffer = Buffer.concat([this.buffer, data]);
    for (;;) {
      const end = this.buffer.indexOf("\r\n\r\n");
      if (end < 0) {
        return;
      }
      const length = Number(/Content-Length: *(\d+)/i.exec(this.buffer.subarray(0, end).toString())?.[1]);
      if (this.buffer.length < end + 4 + length) {
        return;
      }
      const message = JSON.parse(this.buffer.subarray(end + 4, end + 4 + length).toString("utf8"));
      this.buffer = this.buffer.subarray(end + 4 + length);
      if (message.type === "response" && message.command === "stackTrace") {
        deemphasizeRuntimeFrames(message.body);
      }
      if (message.type === "response" && message.command === "initialize") {
        withoutForeignExceptionFilters(message.body);
      }
      this.emitter.fire(message);
    }
  }

  handleMessage(message) {
    const body = Buffer.from(JSON.stringify(message), "utf8");
    this.child.stdin.write(`Content-Length: ${body.length}\r\n\r\n`);
    this.child.stdin.write(body);
  }

  dispose() {
    this.child.kill();
  }
}

function isExecutable(file) {
  try {
    fs.accessSync(file, fs.constants.X_OK);
    return fs.statSync(file).isFile();
  } catch {
    return false;
  }
}

function readText(file) {
  try {
    return fs.readFileSync(file, "utf8");
  } catch {
    return undefined;
  }
}

/** Runs `command` (program and arguments) in `cwd`; resolves with its exit code, its output going to `output`. */
function run(command, cwd, output) {
  return new Promise((resolve) => {
    output.appendLine(`$ ${command.join(" ")}`);
    const child = childProcess.spawn(command[0], command.slice(1), { cwd });
    child.stdout.on("data", (d) => output.append(d.toString()));
    child.stderr.on("data", (d) => output.append(d.toString()));
    child.on("error", (e) => {
      output.appendLine(`cannot run ${command[0]}: ${e.message}`);
      resolve(-1);
    });
    child.on("close", (code) => resolve(code));
  });
}

/** The output of `command`, or `undefined` if it fails. */
function capture(command) {
  try {
    return childProcess.execFileSync(command[0], command.slice(1), { encoding: "utf8" });
  } catch {
    return undefined;
  }
}

/** Connects the debug type `oof` to VS Code. */
function register(context, vscode) {
  const output = vscode.window.createOutputChannel("oof debug");
  const settings = () => vscode.workspace.getConfiguration("oof");
  const tools = () => ({
    oofc: settings().get("server.path") || "oofc",
    poof: settings().get("debug.poofPath") || "poof",
  });

  const provider = {
    // F5 without a launch.json: debug the oof file in the editor
    resolveDebugConfiguration(folder, config) {
      if (!config.type && !config.request && !config.name) {
        const editor = vscode.window.activeTextEditor;
        if (!editor || editor.document.languageId !== "oof") {
          return config;
        }
        const program = editor.document.fileName;
        const key = `oof.debug.args:${program}`;
        return vscode.window
          .showInputBox({
            title: "oof: arguments of the program",
            prompt: "The command line arguments of the program (empty for none; set `args` in a launch.json to skip this)",
            value: context.workspaceState.get(key, ""),
          })
          .then((line) => {
            if (line === undefined) {
              return undefined; // cancelled: no debugging
            }
            context.workspaceState.update(key, line);
            return { type: "oof", request: "launch", name: "Debug the current file", program, args: splitArgs(line) };
          });
      }
      return config;
    },
    async resolveDebugConfigurationWithSubstitutedVariables(folder, config) {
      if (!config.program) {
        vscode.window.showErrorMessage("oof: the launch configuration has no `program` (an .oof file or a program).");
        return undefined;
      }
      const plan = buildPlan(config, findProject(config.program, readText), tools());
      if (plan.command && config.build !== false) {
        output.clear();
        const code = await run(plan.command, plan.cwd, output);
        if (code !== 0) {
          output.show(true);
          const build = plan.command.slice(0, 2).join(" ");
          vscode.window.showErrorMessage(`oof: the build failed (${build}); see the output "oof debug".`);
          return undefined;
        }
      }
      const support = capture([tools().oofc, "debug-support", "--lldb-commands"]);
      if (support === undefined) {
        vscode.window.showWarningMessage(
          "oof: `oofc debug-support` failed; debugging without the oof formatters and panic breakpoints.",
        );
      }
      const commands = (support || "").split(/\r?\n/).filter((l) => l.trim());
      return adapterConfig({ cwd: plan.cwd, ...config }, plan.executable, commands);
    },
  };

  const factory = {
    createDebugAdapterDescriptor() {
      const dap = findLldbDap(settings().get("debug.lldbDap"), process.env.PATH, isExecutable);
      if (!dap) {
        throw new Error(
          "oof: lldb-dap was not found. Install LLDB (it ships lldb-dap; before LLVM 18: lldb-vscode) or set " +
            "`oof.debug.lldbDap` to its path.",
        );
      }
      return new vscode.DebugAdapterInlineImplementation(new LldbDapProxy(dap, vscode));
    },
  };

  context.subscriptions.push(
    output,
    vscode.debug.registerDebugConfigurationProvider("oof", provider),
    vscode.debug.registerDebugConfigurationProvider("oof", {
      provideDebugConfigurations() {
        return [{ type: "oof", request: "launch", name: "Debug the current file", program: "${file}" }];
      },
    }, vscode.DebugConfigurationProviderTriggerKind.Dynamic),
    vscode.debug.registerDebugAdapterDescriptorFactory("oof", factory),
  );
}

module.exports = {
  register,
  findProject,
  packageName,
  buildPlan,
  adapterConfig,
  findLldbDap,
  isRuntimeSource,
  deemphasizeRuntimeFrames,
  splitArgs,
  withoutForeignExceptionFilters,
  LldbDapProxy,
  LLDB_DAP_NAMES,
};
