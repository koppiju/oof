<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/oof-dark.svg">
    <img alt="The oof Programming Language" src="docs/images/oof.svg" width="70%">
  </picture>

[Installation](#installation) | [Getting Started](#getting-started) | [Documentation](#documentation) | [Changelog](CHANGELOG.md)
</div>

oof is a modern systems programming language built around the concept of gradual verification. Your program compiles
and runs without a single proof: whatever the compiler cannot prove becomes a reported runtime check. You then remove
these checks step by step, as far as you need, up to full verification at compile time.

## Installation

oof runs on Linux and macOS. You need [Rust](https://rustup.rs) and a C compiler. Then build oof from source:

```sh
git clone https://github.com/koppiju/oof-cc-compiler.git
cd oof-cc-compiler
cargo install --path compiler
cargo install --path tools/poof
```

This installs the compiler `oofc` and the build tool `poof`. To update, run `git pull` and the two `cargo install`
commands again.

## Getting Started

```sh
poof new hello
cd hello
poof run      # builds and runs the program
poof check    # lists every runtime check that is left, with its reason and how to remove it
```

## Documentation

- [Language Reference](docs/language-reference/src/SUMMARY.md)
- [Standard Library Reference](docs/stdlib-reference/src/SUMMARY.md)
- [Compiler Reference](docs/compiler-reference/src/SUMMARY.md)
- [Poof Reference](docs/poof-reference/src/SUMMARY.md)
- [Building the Compiler](docs/compiler-reference/src/building.md)
