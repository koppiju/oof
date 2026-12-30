# Getting started

The script `tools/install/install.sh` in the repository (on Windows `tools/install/install.ps1`) installs `poof` together with
the compiler. To build only `poof`, run
`cargo build -p poof` in the directory `compiler`.

## Create a project

```console
$ poof new hello
created the project `hello`
$ cd hello
```

The new directory contains three files: [`poof.toml`](poof-toml.md) with the settings and their default values, `.gitignore` for
the build output, and the program `main.oof`:

```oof
use std.process
use std.io

// Greets the first command-line argument (`poof run -- oof`), or the world.
u8 main() {
    name := process::arg(1) else "world"
    io::println(f"Hello, {name}!")
    0
}
```

```text
Hello, world!
```

## Run it

```console
$ poof run
stack: proven, main needs at most 17904 bytes (16384 bytes of each bound are the allowance for the C library)
built `target/dev/hello` (mode `dev`)
runtime checks: none
Hello, world!
```

What stands after `--` is passed to the program, so `poof run -- oof` prints `Hello, oof!`.

The lines before the output come from `poof`:

- how much stack memory the program needs at most, if the compiler can prove a limit,
- where the executable is,
- how many *runtime checks* the program has. The compiler proves as much as possible about the program, for example that an index
  is inside of an array. What it cannot prove is checked while the program runs.

## Look at the runtime checks

Change `main.oof`:

```oof
use std.io

u32 second([]u32 xs) => xs[1]

u8 main() {
    io::println(second(&[1, 2, 3]))
    0
}
```

```text
2
```

Now one check is necessary, because `second` could be called with fewer than two elements:

```console
$ poof build
stack: proven, main needs at most 17792 bytes (16384 bytes of each bound are the allowance for the C library)
built `target/dev/hello` (mode `dev`)
runtime checks: 1 (1 bounds); +1 / -0 since the last build
  new bounds check at main.oof:3:25 in `second`: index into `xs`, and the compiler cannot prove that the index is smaller than the length
  `poof check` lists every check with its reason and how to remove it
```

`poof check` explains the check and proposes a solution: the *precondition* `[]u32 xs: xs.len > 1`, which obliges the callers to
pass at least two elements.

## Next steps

- `poof build --release` builds an optimized program; see [modes](modes.md).
- `poof test` runs the [tests](commands.md#poof-test) of the project.
- `poof add` adds a library; see [dependencies](dependencies.md).
- `poof fmt` [formats](formatting.md) the source files.

All commands work in the directory with `poof.toml` and in every directory below it.
