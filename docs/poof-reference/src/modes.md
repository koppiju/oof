# Modes

A mode is a named set of [settings](poof-toml.md#settings). Two modes are built in, and a `[mode.dev]` or
`[mode.release]` table overrides keys of them:

| Mode | Settings |
|---|---|
| `dev` (the default) | `debug-info = true` (*preview, D245*: the build uses the LLVM backend, which emits the [debug information](../../compiler-reference/book/debugging.html)); *preview*: `opt-level = 0`, which compiles fast and keeps the program easy to follow in the debugger |
| `release` | `opt-level = 2`, `error-traces = false` (*preview*; `poof build --release --error-traces` or `error-traces = true` in `[mode.release]` keeps them) |

Every other `[mode.<name>]` table defines a mode of the project; `--mode <name>` selects it, and its output goes to
`target/<name>/`. The settings of a command are built in layers, each overriding the keys it sets:

1. the defaults of the compiler (the column *Default* of the [settings](poof-toml.md#settings)),
2. `[settings]`,
3. the built-in settings of the mode (for `dev` and `release`),
4. the `[mode.<name>]` table of the mode,
5. the compiler options on the command line.

A key replaces the value of the layers below it as a whole: `cflags` in a mode replaces the `cflags` of
`[settings]`. The command line can only set options, not reset them (there is no `--static=off`); use a mode for
that.
