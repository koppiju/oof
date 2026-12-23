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

**clang or the linker fails.** poof builds through the compiler, which needs clang (or the one named by
`OOFC_CLANG`) to compile and a C compiler to link (`cc`, or the one named by `CC`). Flags of the mode's `cflags` and
of `OOFC_CFLAGS` are passed to both as given; `poof build --time-passes` shows each run with its flags.

**`there is no dependency 'x'`.** A `use dep.x` names a dependency the package does not declare. Add it with `poof
add <git url>//<dir>` (or `--as x` if its directory has another name). If `x` is a dependency of a dependency, the
program must declare it too: each package uses only what it declares.

**`cannot fetch the dependency`.** poof runs `git` to clone or fetch the repository; the note shows git's message.
Check the URL and your access (ssh key, credentials). Dependencies already in the cache and in `poof.lock` need no
network.

**`the dependency ... comes from two different sources`.** Two packages declare the same name for different
libraries or different commits; the error names both declarations. Use the same source and pin in both, or rename
one.

**A dependency does not pick up a new commit.** Builds use the commit in `poof.lock`; run `poof update <name>`. A
local directory dependency (`{ path = ... }`) is always used as it is.
