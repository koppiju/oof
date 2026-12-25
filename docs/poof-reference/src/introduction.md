# Introduction

`poof` is the build tool of oof. It builds, runs, tests and checks a *project*: a directory with your source files and a file
`poof.toml` that holds the settings.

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

Compared to calling the compiler `oofc` yourself, `poof`

- remembers the settings, so the commands stay short,
- fetches the libraries that the project uses and keeps their versions,
- tells you after each build which runtime checks are new,
- formats the source files.

[Getting started](getting-started.md) shows how to create a project. [Commands](commands.md) and
[the project file](poof-toml.md) are for looking things up.

The other books are the [language reference](../../language-reference/book/introduction.html), the
[standard library reference](../../stdlib-reference/book/introduction.html) and the
[compiler reference](../../compiler-reference/book/introduction.html).
