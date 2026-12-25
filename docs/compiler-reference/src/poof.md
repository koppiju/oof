# The build tool `poof`

`oofc` compiles one program at a time, and all its settings are given on the command line. For a project, use the build
tool `poof`: it reads the settings from a file `poof.toml`, fetches the libraries the project depends on, and shows after
each build which runtime checks are new.

```console
$ poof new hello
created the project `hello`
$ cd hello
$ poof run
stack: proven, main needs at most 17904 bytes (16384 bytes of each bound are the allowance for the C library)
built `target/dev/hello` (mode `dev`)
runtime checks: none
Hello, world!
```

`poof` contains the compiler, so it accepts the [options](options.md) of `oofc` as well. It has a book of its own, the
[poof reference](../../poof-reference/book/introduction.html), which describes

- its [commands](../../poof-reference/book/commands.html),
- the [project file `poof.toml`](../../poof-reference/book/poof-toml.html) and the
  [modes](../../poof-reference/book/modes.html) `dev` and `release`,
- [dependencies](../../poof-reference/book/dependencies.html) and [libraries](../../poof-reference/book/libraries.html).
