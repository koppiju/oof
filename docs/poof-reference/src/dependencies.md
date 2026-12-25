# Dependencies

A program can use libraries that others have written, or that you share between your own projects. They come from a git
repository or from a directory on your computer.

```console
$ poof add ../shapes
added the dependency `shapes`: ../shapes
  note: its modules are `use dep.shapes` and `use dep.shapes.<module>`
```

Then import it with `use`; the names of dependencies begin with `dep`:

```oof,item
use dep.shapes::{ Square }
```

`dep.shapes` is the main module of the library, its file `src/lib.oof`, and `dep.shapes.round` would be the file
`src/round.oof`. How to write a library is described in [Libraries](libraries.md).

## Adding a library

```text
poof add <source> [--as <name>] [--tag <tag> | --branch <branch> | --rev <commit>]
```

The source is one of these:

| Source | Example |
|---|---|
| a directory in a git repository, after `//` | `poof add https://example.org/libs.git//json` |
| a git repository that is a single library | `poof add https://example.org/ansi.git` |
| a directory on this computer | `poof add ../shapes` |
| a directory in a git repository on this computer | `poof add ../libs//json` |

All addresses that `git clone` understands are possible, and git's keys and passwords are used.

A directory without `//` is used as it is, with all changes you make. This is practical when you work on a library and a
program at the same time. With `//`, only what is committed counts.

`poof add` writes the library into [`poof.toml`](poof-toml.md#dependencies) and fetches it. If something fails, `poof.toml` is not
changed. A dependency that already exists under the name is replaced.

### `--as <name>` {#as}

The name under which the program uses the library. By default, this is the name of the directory or repository. The name must
be a valid name in oof, so a library in `my-tui` needs `--as my_tui`.

### `--tag <tag>`, `--branch <branch>`, `--rev <commit>` {#version}

Which version to use: that of a tag, the newest one of a branch, or a certain commit. Without them, it is the newest version
of the main branch.

## The versions in `poof.lock`

`poof` notes in the file `poof.lock` exactly which commit of each library it has used. Everyone who builds the project thus gets
the same versions. The file belongs into your repository, but don't edit it.

```toml
# poof.lock: the exact commit of every git dependency, written by poof. Commit it with the project.
version = 1

[[package]]
name = "tui"
git = "git@github.com:koppiju/oof-cc-estd.git"
path = "tui"
tag = "v0.1.0"
commit = "4f1c0a9d2e…"
```

Libraries from a directory are not listed, because their version is not fixed.

## Updating

```text
poof update [<name>]
```

A build always uses the versions in `poof.lock`. `poof update` looks for newer ones: the newest commit of the branch, or of the main
branch if no version was given. A library with a tag or a commit stays as it is. `poof update` shows what has changed.

If you change the version in `poof.toml` yourself, the next build notices it.

## Removing a library

```text
poof remove <name>
```

Removes the library from `poof.toml`, and from `poof.lock` what only this library needed.

## Libraries that use libraries

A library has a `poof.toml` with dependencies of its own. `poof` fetches them as well.

A program can only use what it declares itself. If `tui` uses the library `ansi`, and your program wants to use it too, add
`ansi` to your program.

In the whole program, a name stands for one library in one version. If two packages use the same name for different sources, this
is an error. Agree on one source, or rename a dependency with `--as`.

## Fetching and the cache

Fetched libraries are kept in the directory `oof/git` of the user's cache, which is `~/.cache` on Linux and `~/Library/Caches` on macOS,
or the directory in the variable `XDG_CACHE_HOME`. All projects share it. A connection to the network is needed only for versions that
are not there yet. You can delete the directory; `poof` then fetches everything again.

## Without poof

The compiler itself takes the directory of each library as an option:
`oofc build main.oof --dep shapes=../shapes`. See
[`--dep`](../../compiler-reference/book/options.html#dep).
