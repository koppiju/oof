# Troubleshooting

Each section is named after the message or the problem. Most messages of `poof` contain a `hint` with a solution.

### `no poof.toml in the current directory or any parent directory` {#no-project}

`poof` was started outside of a project. Change to the directory of the project, or create one with `poof new <name>`, or with
`poof init` in the current directory.

### `unknown key … in …` {#unknown-key}

A name in `poof.toml` is misspelt or stands in the wrong table. The message lists the possible names. All of them are described
in [the project file](poof-toml.md).

### `unknown mode …` {#unknown-mode}

The [mode](modes.md) is neither `dev` nor `release` nor defined in `poof.toml`. The message lists the modes of the project.

### `the root file … does not exist` {#no-root}

`poof` looks for `main.oof` next to `poof.toml`. If your program starts in another file, name it with `root` in
[`[package]`](poof-toml.md#root).

### A setting has no effect {#no-effect}

Another place overrides it: `[mode.<name>]` counts more than `[settings]`, and the command line counts most. `dev` and
`release` also have settings of their own, such as `opt-level`. See [Which setting counts](modes.md#which-setting-counts).

### clang or the linker fails {#clang}

The compiler needs clang and, for linking, `cc`. Check that both are installed; [`OOFC_CLANG` and
`CC`](../../compiler-reference/book/environment.html#oofc_clang) name other programs. If they are installed, look at the flags in
`cflags` and in the environment variable `OOFC_CFLAGS`. Only [some flags](../../compiler-reference/book/environment.html#oofc_cflags)
are supported.

### `there is no dependency …` {#no-dependency}

The program imports `dep.<name>`, but `poof.toml` does not contain this name. Add the library with
[`poof add`](dependencies.md#adding-a-library). This is also necessary if another library already uses it.

### `cannot fetch the dependency` {#cannot-fetch}

`git` could not load the repository; its message is shown. Check the address, the network, and whether you may read the repository.

### `the dependency … comes from two different sources` {#two-sources}

Two packages use the same name for different libraries or versions. The message shows both places. Use the same source in both, or
give one of them another name with `--as`.

### A library does not get newer {#not-updated}

The version is fixed in `poof.lock`. Fetch the newest one with [`poof update`](dependencies.md#updating).
