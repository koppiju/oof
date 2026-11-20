# Changelog

All notable changes to oof and its compiler. The project follows [semantic versioning](https://semver.org); while
the version is 0.x, the language may change incompatibly between versions.

## 0.0.1 — 2026-11-20

The first release of the new multi-pass compiler: the sequential core of oof with hybrid borrow checking.

### Language

- Structs (always copy) and classes (move semantics), enums with tuple and record variants, field lists in
  parentheses (`struct Point(u32 x, u32 y)`); `@impl(Clone, ...)` for compiler-implemented traits.
- Owners `*T`, links `&T` / `&mut T` without lifetime annotations, optionals `?T`, implicit moves.
- Arrays `[T; N]`, slices `[]T` / `[]mut T`, growable arrays `[T]`, slicing by range (`a[1..]`, `a[3..5]`).
- Control flow, `match` with guards and exhaustiveness checking, loops with `break` / `continue`.
- Error sets (`!E`, `catch`, `!`, `!!`), traits with provided functions, generics with bounds, modules, globals,
  `unsafe` blocks and C interop.

### Hybrid borrow checking

- Every lifetime, ownership, access, bounds and emptiness rule is enforced by a runtime check where the compiler
  cannot decide it statically; the analysis proves checks (erased), refutes them (compile errors) or keeps them.
- The instrumentation report (`--report`, `--report=json`) lists every remaining runtime operation with its
  location, reason and a hint how to make it static, plus the assumptions of unsafe code.
- Static mode: `@static` on items, `--static` / `--static=bounds` for the whole program turn remaining checks into
  errors.
- `--hbc=full` keeps every runtime operation (reference mode for differential testing).
- Growable arrays: `push` (when it reallocates) and `pop` check that no link or slice still reaches the buffer
  (`R`).
- Validation: unit tests, 177 end-to-end programs and a differential fuzzer (optimized vs. `--hbc=full`, with
  sanitizers); the findings of the fuzzer and of a review of the analyses are fixed.

### Compiler

- Passes: lexer, parser, resolver, type checker, monomorphization, MIR construction with drop elaboration, hybrid
  borrow checking, report, C code generation; the C runtime `oofrt`.
- Command line: `build <file> -o <out>` and `check <file>`; `--ownership-repr=parent|label` selects the runtime
  representation of the ownership forest.
- End-to-end test programs (run in both modes and both ownership representations) and a soundness fuzzer
  (`compiler/fuzz`) with differential and sanitizer oracles.

### Not yet supported

- Lambdas: the compiler rejects them; arrow lambdas come in 0.0.2.

### Preview

- Concurrency: `context` blocks yielding promises, shared-mutable (`smu`) variables, `lock` blocks with deadlock
  checks. The design is stabilised in 0.1.0.
