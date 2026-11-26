# Diagnostics

Every error and warning names the reason, points at every source location involved and, where possible, says how to
fix it. With `--diagnostics=pretty` (the default) each one is printed with source excerpts:

```text
Error: cannot assign twice to immutable variable `x`
   ╭─[ tests/programs/assign_twice.oof:5:5 ]
   │
 3 │     i32 x
   │         ┬
   │         ╰── `x` declared here
   │
 5 │     x = 2
   │     ──┬──
   │       ╰──── cannot assign twice to immutable variable `x`
   │
   │ Note: declare the variable `mut` to assign it more than once
───╯
```

The header gives the severity, the message and the primary location (`file:line:col`); each further location is
underlined with its own label; notes explain, and `Help:` lines (hints) propose a fix.

With `--diagnostics=plain` the same diagnostic is one line per location, followed by indented notes:

```text
tests/programs/assign_twice.oof:5:5: error: cannot assign twice to immutable variable `x`
tests/programs/assign_twice.oof:3:9: note: `x` declared here
  note: declare the variable `mut` to assign it more than once
```

Lines and columns count from 1; columns count bytes (so a non-ASCII character before the location counts more than once). Colours follow `--color` and the environment variable
`NO_COLOR` (see [Options](options.md)). The language server sends the same diagnostics to the editor, with lines and
columns converted to the editor's positions.

Diagnostics found in several instances of a generic function are printed once.
