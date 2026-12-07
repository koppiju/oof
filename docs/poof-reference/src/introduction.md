# Introduction

*(since 0.0.7)*

`poof` is the build tool of oof. It builds, runs, tests and checks an oof *project*: a directory with a `poof.toml`
that names the package, its root file and the compiler settings. It runs the compiler as a library, with the same
passes and options as `oofc`, so a project needs no build script and no long command lines.

This book describes `poof`: its commands, the project file `poof.toml` and the modes. The compiler program `oofc` is
described in the [compiler reference](../../compiler-reference/book/introduction.html), the language in the
[language reference](../../language-reference/book/introduction.html), the library shipped with the compiler in the
[standard library reference](../../stdlib-reference/book/introduction.html).

The links between the books work when they are built side by side (`mdbook build` in each directory under
`docs/`).
