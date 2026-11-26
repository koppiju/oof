# Diagnostics

Every error and warning names the reason, points at every source location involved and, where possible, says how to
fix it. With `--diagnostics=pretty` (the default) each one is printed with source excerpts:

```text
Error: use of moved value `p`
   ╭─[ tests/programs/use_after_move.oof:7:5 ]
   │
 5 │     p := new Point(1, 2)
   │     ┬
   │     ╰── `p` declared here
 6 │     consume(p)
   │     ─────┬────
   │          ╰────── `p` is moved here
 7 │     consume(p)
   │     ─────┬────
   │          ╰────── `p` is used here after the move
   │
   │ Help: where a link suffices, pass `&p` instead of moving the value; otherwise assign `p` a new value before using it again
   │
   │ Note: a move transfers the value to its new owner and leaves the place without a value
───╯
```

The header gives the severity, the message and the primary location (`file:line:col`); each further location the
error talks about (the declaration, the earlier move, where a link was created, the conflicting lock, the parameter an
argument is passed to, ...) is underlined with its own label; notes explain why the code is rejected, and `Help:` lines
(hints) propose a fix.

With `--diagnostics=plain` the same diagnostic is one line per location, followed by indented notes:

```text
tests/programs/use_after_move.oof:7:5: error: use of moved value `p`
tests/programs/use_after_move.oof:7:5: note: `p` is used here after the move
tests/programs/use_after_move.oof:6:5: note: `p` is moved here
tests/programs/use_after_move.oof:5:5: note: `p` declared here
  note: a move transfers the value to its new owner and leaves the place without a value
  note: hint: where a link suffices, pass `&p` instead of moving the value; otherwise assign `p` a new value before using it again
```

Lines and columns count from 1; columns count bytes (so a non-ASCII character before the location counts more than once). Colours follow `--color` and the environment variable
`NO_COLOR` (see [Options](options.md)). The language server sends the same diagnostics to the editor, with lines and
columns converted to the editor's positions.

Diagnostics found in several instances of a generic function are printed once.
