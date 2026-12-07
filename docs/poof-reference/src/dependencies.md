# Dependencies

*(preview, D237)*

A program can use *libraries*: [library packages](libraries.md) in a directory of a git repository or in a local
directory. A library is used under the name it is declared with, through the path root `dep`:

```sh
poof add git@github.com:koppiju/oof-cc-estd.git//tui
```

```oof
use dep.tui
use dep.tui.widgets::{ Block }
```

`dep.tui` is the library's root module `src/lib.oof`, `dep.tui.widgets` its file `src/widgets.oof` (see
[Dependencies](../../language-reference/book/items/modules.html#dependencies) in the language reference).

## Sources

`poof add` takes the source of the library in one of these forms:

| Source | Meaning |
|---|---|
| `<git url>//<dir>` | the directory `<dir>` of a git repository, e.g. `git@github.com:koppiju/oof-cc-estd.git//tui` or `https://example.org/libs.git//json` (the `//` separates the repository from the directory, as in Go and Terraform) |
| `<git url>//`, `<git url>` | the root of the repository is the library |
| `<local repository>//<dir>` | a git repository on this machine (`../oof-cc-estd//tui`, `file:///srv/libs.git//tui`): its committed state is used and locked, like a remote repository |
| `<local dir>` | a directory with a `poof.toml` (no `//`): used as it is, with its uncommitted changes, and not locked; for developing a library next to a program that uses it |

Any URL that `git clone` understands works; poof runs the `git` command, so ssh keys and credential helpers apply.

| Option | Effect |
|---|---|
| `--as <name>` | the name of the dependency (default: the last component of the directory, or of the repository without `.git`); it must be an identifier, so a library in `my-tui/` needs `--as my_tui` |
| `--tag <tag>` | use the commit of the tag |
| `--branch <branch>` | use the newest commit of the branch (when added and on `poof update`) |
| `--rev <commit>` | use this commit |

Without a pin, the commit the repository's default branch points to is used. `poof add` writes the dependency into
`[dependencies]` of `poof.toml` (keeping the rest of the file as it is), fetches it, checks that it is a library
and pins its commit in `poof.lock`. If anything fails, `poof.toml` stays as it was. Adding a name that exists
replaces that dependency.

`poof remove <name>` removes the dependency from `poof.toml` and what only it needed from `poof.lock`.

## `poof.lock`

`poof.lock` records the exact commit of every git dependency, the dependencies of dependencies included, so that
every checkout of the project builds the same sources. poof writes it; commit it with the project.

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

An entry belongs to the dependency with the same name, URL, directory and pin: changing any of them in `poof.toml`
resolves the dependency again at the next build. Local (`path`) dependencies are not locked. A project without git
dependencies has no lock file.

`poof update` resolves every git dependency again from its pin (the newest commit of a branch or of the default
branch; a tag or a commit stays where it is unless it was moved) and writes the new commits; `poof update <name>`
does so for one dependency. It prints what changed.

## Fetching and the cache

Repositories are cloned once into the user's cache, `oof/git/<hash of the URL>/repo.git` below `$XDG_CACHE_HOME`
(default `~/.cache`; on macOS `~/Library/Caches`), and every commit a project uses is checked out once next to it,
into `oof/git/<hash>/<commit>/`. Builds read the checkouts, which never change; builds of several projects share
them. A build needs the network only for a dependency that the lock file does not list yet or whose commit is not
in the cache. Deleting the cache is always safe: poof fetches again.

## Dependencies of dependencies

A library declares its own dependencies in its own `poof.toml`, in the same way; poof resolves them recursively,
and their commits go into the project's `poof.lock`. Each package uses only the dependencies it declares itself: a
program that uses a library which uses `ansi` cannot `use dep.ansi` without declaring `ansi` too.

The modules of a dependency are named `dep.<name>`, so one name stands for one library in the whole program. Two
dependencies of the same name from different sources (other repositories, directories or commits) are an error that
names both declarations; use the same source in both, or rename one of them.

## Without poof

The compiler takes the dependencies on its command line: `oofc build main.oof --dep tui=<dir>` (the directory that
holds the library's `poof.toml`), and `--dep tui/ansi=<dir>` for a dependency of a dependency
([options](../../compiler-reference/book/options.html)).
