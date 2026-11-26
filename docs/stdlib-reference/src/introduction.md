# Introduction

This book describes the oof standard library: the modules under `std` that come with the compiler, and the operations
the compiler provides on built-in types. The language is described in the
[language reference](../../language-reference/book/introduction.html), the compiler program in the
[compiler reference](../../compiler-reference/book/introduction.html).

The standard library is small for now; it grows with the language.

| Module | Contents | Import |
|---|---|---|
| [prelude](prelude.md) | `Copy`, `Affine`, `Clone`, `Eq`, `Ord`, `Ordering`, `replace`, `swap` | none: available in every module |
| [std.cmp](cmp.md) | `Eq`, `Ord`, `Ordering`, `min`, `max` | `use std.cmp` |
| [std.io](io.md) | `print`, `println` | `use std.io` |

The modules are embedded in the compiler; `use std.io` needs no files on disk. Some functions are *intrinsics*:
declared in a module, but implemented by the compiler.
