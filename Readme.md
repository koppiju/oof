<div align="center">

# <img alt="" src="docs/images/oof.png" height="54" align="absmiddle"> The oof Programming Language

[Installation](#installation) | [Getting Started](#getting-started) | [Documentation](#documentation) | [Changelog](https://oof-lang.dev/changelog.html)
</div>

oof is a modern systems programming language built around the concept of gradual verification. Your program compiles
and runs without a single proof: whatever the compiler cannot prove becomes a reported runtime check. You then remove
these checks step by step, as far as you need, up to full verification at compile time. To try oof before
installing it, follow the [Tour d'oof](https://oof-lang.dev/tour.html).

## Installation

oof runs on Linux and macOS; Windows will be supported soon.

Install clang and the solver z3 ([package names](tools/install/README.md)), then run:

```sh
git clone --branch preview https://github.com/koppiju/oof-cc-compiler.git
cd oof-cc-compiler
tools/install/install.sh
```

This installs the compiler `oofc`, the build tool `poof` and the VS Code extension.

To update, run `git pull` and the script again.

## Getting Started

```sh
poof new hello
cd hello
poof run      # builds and runs the program
poof check    # lists every runtime check that is left, with its reason and how to remove it
```

## Documentation

- [Language Reference](docs/language-reference/src/SUMMARY.md)
- [Compiler Reference](docs/compiler-reference/src/SUMMARY.md)
- [Standard Library Reference](docs/stdlib-reference/src/SUMMARY.md)
- [Poof Reference](docs/poof-reference/src/SUMMARY.md)
- [Building the Compiler](docs/compiler-reference/src/building.md)

## License

oof is licensed under the [Apache License 2.0 with LLVM exceptions](LICENSE). The exceptions make sure that it places no
conditions on the programs you build with oof.

Copyright 2026 The oof authors
