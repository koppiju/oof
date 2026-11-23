# Changelog

All notable changes to oof and its compiler. The project follows [semantic versioning](https://semver.org); while
the version is 0.x, the language may change incompatibly between versions.

## 0.0.3 — 2026-11-23

Fewer runtime checks and smaller heap objects: overflow checks the compiler can prove unnecessary are removed, and
heap objects carry only the header fields the program uses.

### Optimizations (optimized mode, the default)

- Integer range analysis: additions, subtractions and multiplications of integer locals that cannot overflow are
  compiled without overflow check. The analysis follows conditions (`&&`, `||`, comparisons between variables),
  loops (widening to the constants the loop compares with), right shifts, the results of functions, and the ranges
  that fields of a type always keep.
- Loop versioning: an innermost `for i in lo..hi` loop whose unsigned index arithmetic grows with `i` is guarded
  by one test before the loop; when the test passes, a copy of the loop without those overflow checks and without
  the bounds checks they prove runs (matmul 1.70× → 1.19× of C, strproc 1.22× → 1.15×).
- Header elision: a heap object whose type is never linked, viewed, re-parented or moved through a link is
  allocated without header; other objects get only the header fields in use, from zero to four words
  (binarytrees 1.38× → 1.10× of C).


## 0.0.2 — 2026-11-22

Expression-oriented control flow, lambdas and constructors; several syntax changes decided after 0.0.1.

### Language

- Lambdas `(params) => body`: parameter types come from the expected function type and may be omitted there, the
  return type is the expected one or inferred from the body; lambdas capture nothing. (0.0.1 parsed the older
  `fn R (params) { .. }` form but rejected every lambda; that form is removed.)
- A `for` loop whose body has a value collects the values: into an array `[T; N]` when the number of iterations is
  known at compile time, otherwise into a growable array `[T]`; an `if` without `else` whose block has a value is an
  optional `?T`, and a collecting loop drops its `none`s.
- User-defined constructors `Self init(..)` (overloadable, may fail), called as `T(..)` or `new T(..)`; the
  field-wise constructor `Self(..)` is public iff the type and all its fields are public. `@pub_init` is removed.
- Explicit type arguments are written directly after the name: `max[u32](7, 90)`, `Pair[u8, bool](..)`,
  `v.map[u32](f)` (no `::`).
- Global variables are declared without `static`: `u32 MAX = 10`, `smu i64 total = 0`. `static` is reserved and
  reported with a hint.
- Unwrapping an optional is written `opt?!`; `!!` only aborts on the error of a fallible call.
- `@discardable` is renamed `@implicit_discardable`: every result can be discarded explicitly with `discard`; the
  attribute only allows discarding it implicitly with `;`.

### Hybrid borrow checking

- Bounds facts of temporaries survive their last use, which proves bounds checks in loops such as
  `while i < this.observers.len { this.observers[i] }` (six more benchmark sites proven).

### Runtime

- Growable arrays grow with `realloc` (graph benchmark 2.67× → 1.97× of C, parser 1.54× → 1.14×).

### Migration from 0.0.1

- `static T x = v` → `T x = v`; `opt!!` on optionals → `opt?!`; `f::[T](..)` → `f[T](..)`;
  `@pub_init` → make the fields public or write a public `init`; `@discardable` → `@implicit_discardable`.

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
