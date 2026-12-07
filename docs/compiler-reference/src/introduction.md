# Introduction

This book describes `oofc`, the oof compiler program: its commands, options, output and environment. The language
itself is described in the [language reference](../../language-reference/book/introduction.html), the standard library in the
[standard library reference](../../stdlib-reference/book/introduction.html).

`oofc` compiles an oof program to C and hands the C code to a C compiler, which produces the executable. Along the way
it proves as much of the program memory safe as it can and inserts runtime checks for the rest; every such check is
listed in the [instrumentation report](../../language-reference/book/hbc/report.html), so a program can be driven to zero runtime checks.

*Since 0.0.7*, the build tool `poof` builds and runs projects described by a `poof.toml`, using the same compiler;
it has a book of its own, the [poof reference](../../poof-reference/book/introduction.html).

The links between the books work when they are built side by side (`mdbook build` in each directory under
`docs/`).
