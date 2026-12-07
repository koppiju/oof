# Troubleshooting

**`` error: no `poof.toml` in the current directory or any parent directory ``.** poof works on the project described by
the nearest `poof.toml`. Create one with `poof new <name>` (a new directory) or `poof init` (the current directory).

**An error points into `poof.toml`.** poof rejects unknown tables and keys and values of the wrong type, so that a
typo is not ignored silently; the error shows the line and usually names the intended key (`did you mean hbc?`).

**`unknown mode`.** The modes of a project are the built-in `dev` and `release` and those defined by a
`[mode.<name>]` table; the error lists them. Define the mode, or correct its name.

**`the root file ... does not exist`.** The root module defaults to `main.oof` next to `poof.toml`; name another
file with `root = "..."` in `[package]`.

**A setting seems to have no effect.** Settings are layered ([Modes](modes.md)): a key of the mode's table overrides
`[settings]`, and an option on the command line overrides both. `cflags` replaces, it does not append.

**The C compiler fails.** poof builds through the compiler, which needs a C compiler (`cc`, or the one named by
`CC`). Flags of the mode's `cflags` and of `OOFC_CFLAGS` are passed to it as given; `poof build --time-passes`
shows each C compiler run with its flags.
