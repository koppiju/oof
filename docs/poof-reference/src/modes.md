# Modes

A mode is a set of settings with a name. Two modes exist in every project: `dev` for working on the program, and `release` for the
finished program.

```console
$ poof build
$ poof build --release
```

The first command compiles fast and builds a program that is easy to debug; the second one builds a fast program. They write
to different directories, `target/dev` and `target/release`.

| | `dev` | `release` |
|---|---|---|
| Used | by default | with `--release` |
| Optimization (`opt-level`) | 0 | 2 |
| Information for the [debugger](../../compiler-reference/book/debugging.html) (`debug-info`) | yes | no |
| [Error traces](../../language-reference/book/errors.html#error-traces) (`error-traces`) | yes | no |
| Shown after a build ([`report`](poof-toml.md#report)) | new runtime checks | number of runtime checks |

The runtime checks themselves are the same in both.

## Changing a mode

A table `[mode.<name>]` in `poof.toml` changes the settings of a mode. All [settings](poof-toml.md#settings) are possible:

```toml
[mode.release]
opt-level = 3
error-traces = true
```

## Modes of your own

A table with a new name defines a new mode. This one finds mistakes in `unsafe` code; it is used with `poof run --mode sanitize`:

```toml
[mode.sanitize]
debug-info = true
cflags = ["-fsanitize=address,undefined"]
```

## Which setting counts

A setting can be given in several places. The last of these that contains it counts:

1. the default of the compiler,
2. `[settings]` in `poof.toml`,
3. the built-in settings of `dev` or `release`,
4. `[mode.<name>]` in `poof.toml`,
5. the command line.

A later value replaces the earlier one completely. So `cflags` in a mode does not add to the `cflags` in `[settings]`, and
`opt-level` in `[settings]` has no effect on `dev` and `release`, which bring their own.
