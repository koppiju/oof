<div align="center">

# <img alt="" src="docs/images/oof.png" height="54" align="absmiddle"> The oof Programming Language

[Getting Started](https://oof-lang.dev/start) | [Documentation](https://oof-lang.dev/docs) | [Changelog](https://oof-lang.dev/changelog)
</div>

oof is a modern systems programming language built around the concept of gradual verification. Your program compiles
and runs without a single proof: whatever the compiler cannot prove becomes a reported runtime check. You then remove
these checks step by step, as far as you need, up to full verification at compile time. To try oof before
installing it, follow the [Tour d'oof](https://oof-lang.dev/tour).

## Documentation

- [Language Reference](docs/language-reference/src/SUMMARY.md)
- [Compiler Reference](docs/compiler-reference/src/SUMMARY.md)
- [Standard Library Reference](docs/stdlib-reference/src/SUMMARY.md)
- [Poof Reference](docs/poof-reference/src/SUMMARY.md)
- [Building the Compiler](docs/compiler-reference/src/building.md)

## License

oof is licensed under the [Apache License 2.0 with LLVM exceptions](LICENSE). The exceptions make sure that it places no
conditions on the programs you build with oof.
