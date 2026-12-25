<div align="center">

# <img alt="" src="docs/images/oof.png" height="54" align="absmiddle"> The oof Programming Language

[Getting Started](https://oof-lang.dev/start) | [Documentation](https://oof-lang.dev/docs) | [Changelog](https://oof-lang.dev/changelog)
</div>

oof is a modern systems programming language built around the concept of gradual verification. Your program compiles
and runs without a single proof: whatever the compiler cannot prove becomes a reported runtime check. You then remove
these checks step by step, as far as you need, up to full verification at compile time. To try oof before
installing it, follow the [Tour d'oof](https://oof-lang.dev/tour).

### Installation

oof runs on Linux and macOS; Windows will be supported soon. Install [clang](https://clang.llvm.org/) and the solver
[z3](https://github.com/Z3Prover/z3) with your package manager, then run:

```sh
git clone --branch preview https://github.com/koppiju/oof-cc-compiler.git
cd oof-cc-compiler
tools/install/install.sh
```

This installs the compiler `oofc`, the build tool `poof` and the VS Code extension, and Rust if it is missing. How to
install a released version is described on the [website](https://oof-lang.dev/start).

### Getting Started

Create a project and run it:

```sh
poof new hello
cd hello
poof run
```

`poof check` lists every runtime check that is left, with its reason and how to remove it.

---

### License

oof is licensed under the [Apache License 2.0 with LLVM exceptions](LICENSE). The exceptions make sure that it places no
conditions on the programs you build with oof.
