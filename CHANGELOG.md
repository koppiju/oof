# Changelog

All notable changes to oof and its compiler. The project follows [semantic versioning](https://semver.org); while
the version is 0.x, the language may change incompatibly between versions.

## 0.0.5 — 2026-11-27

Linear types and navigation: structs and enums are move types that must be consumed explicitly unless declared
`copy` or `@affine`, and `class` is gone. The language server answers hover and navigation requests, also for
half-written code, and every error explains its reason, shows the locations involved and gives a hint.

### Language

- A `struct` or `enum` without modifier is a move type and *linear*: the compiler provides an explicit, private,
  field-wise destructor, and every value must be consumed on every path (`T::drop(x)` inside the declaring module,
  a consuming function, or a move). Going out of scope, `discard` and overwriting such a value are errors.
- `copy struct` / `copy enum` declare copy types (copy fields and payloads only, no destructor); `copy` is a
  contextual keyword.
- `@affine` makes a struct or enum affine everywhere: if all its fields are affine, the compiler provides an
  implicit public destructor; otherwise a written `@implicit pub u0 drop(Self self)` must consume the linear fields.
  Type parameters of such a type are implicitly bounded by the new prelude trait `Affine`.
- Destructors are explicit unless marked `@implicit`; a private `@implicit` destructor makes the type affine inside
  its module only. An implicit destructor may take optional fields out of its receiver.
- Enum variants are listed in parentheses like struct fields: `copy enum Color(Red, Green, Blue)`,
  `enum Shape(Circle(f32 r), Rect(f32 w, f32 h))`. The brace form is reported with a fix and still parsed.
- A `context` captures the copy-typed locals it uses by value, also where it only reads them, so a promise such as
  that of `Promise[u0] worker(u8 id) { context { .. id .. } }` may be returned. Writing such a captured copy inside
  the context is an error; explicit links (`&x`, `&mut x`, `with`, `lock`, `for v in &x`) keep the structured rule.

### Tooling

- Language server: hover (the declaration of the name under the cursor in source syntax, its doc comment, and the
  report entry of a remaining runtime check), go to definition, find references across the modules of a program,
  and document symbols (the outline). The compiler builds a definition/reference table after type checking for
  this, also for programs with errors.
- Half-written code: the parser resumes at the next statement or item after a syntax error, a block that is not
  closed yet ends before the next item, and a program with syntax errors is still type-checked, so the errors of
  the intact items are shown (in the editor and by `oofc check` / `oofc build`).
- Every diagnostic of the lexer, parser, resolver, type checker, hybrid borrow checking and static mode says why
  the code is rejected, labels every location it talks about (the move, the link, the lock, the declaration, the
  source of an expected type, the branches of a mismatch, ...) and gives a hint how to fix it; misspelled names
  get suggestions.
- The VS Code grammar highlights the `copy` modifier.

### Fixed

- `swap` of two owners generated C code that did not compile.
- Overwriting an owner in a heap place checked the ownership of the install before the old value was destroyed, so
  an ownership cycle closed by moves in the old value's destructor went undetected; the check now runs after the
  destruction.

### Removed

- `class` (reported with a fix: write `struct`, or `@affine struct` if values may go out of scope) and the
  `@explicit` attribute on destructors (explicit is the default).

### Migration from 0.0.4

- `class C(..)` → `@affine struct C(..)` (or `struct C(..)` if every value must be consumed explicitly);
  `struct S(..)` → `copy struct S(..)`; `enum E { .. }` → `copy enum E(..)` for copy enums, `@affine enum E(..)`
  for enums with move payloads; `@explicit u0 drop(..)` → `u0 drop(..)`; an implicit destructor is written
  `@implicit pub u0 drop(..)`.

## 0.0.4 — 2026-11-26

Editor support and readable diagnostics: a language server shows errors and every remaining runtime check while
you type, and the command line prints diagnostics with source excerpts. The legacy mini-oof compiler is gone.

### Tooling

- Language server `oofc lsp` (Language Server Protocol on stdin/stdout): checks the open files on every change,
  including unsaved ones, and shows the errors and warnings of the compiler and, once a program has no errors,
  every runtime check that hybrid borrow checking could not remove, as a note at its site with its reasons and the
  hints how to make it static. A function without such notes performs no runtime checks.
- VS Code extension in `tools/vsc-extension` (moved from `tools/vsce`): colours `.oof` files and starts the
  language server (setting `oof.server.path`); the language id is `oof`, `.moof` files are no longer associated.
- Diagnostics and the text report are printed with source excerpts: the primary location and every labelled
  location underlined, notes, and hints as help. `--diagnostics=plain` keeps the one-line form
  `file:line:col: error: message`; `--color=auto|always|never` controls colours (`auto` honours `NO_COLOR`).
- A rejected implicit numeric conversion explains why it is not lossless (sign, width, precision, fraction) and how
  to convert explicitly with `as`; integer to floating point mismatches show the table of implicit conversions.
- `--no-cycle-checks` removes the ownership cycle checks and the bookkeeping only they need; ownership cycles are
  then not detected and leak. The report and its summary state how many checks were disabled.
- The crate is renamed to `oof`, the executable to `oofc`; `oofc` without `build`, `check` or `lsp` prints the
  usage.

### Removed

- The legacy mini-oof pipeline (front end and static place analysis for `.moof` files), its tests and command
  line, and the dependencies only it used (clap, toml, lalrpop); the old mini-oof documents in `docs/`.

### Documentation

- The documentation is split into three books: the language reference (`docs/language-reference`, formerly
  `docs/book`), the compiler reference (`docs/compiler-reference`: commands, options, diagnostics, environment
  variables, editor support) and the standard library reference (`docs/stdlib-reference`: the prelude, `std.cmp`,
  `std.io`, built-in types).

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
