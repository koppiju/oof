# Appendix: Differences to mini-oof

*This appendix is informative.*

mini-oof is a small subset of oof that was designed to demonstrate hybrid borrow checking. Its compiler and its own
language reference predate this book. oof is not a superset of mini-oof: some mini-oof spellings were replaced.
This appendix lists the differences for readers who know mini-oof.

## Changed spellings

| mini-oof | oof | Notes |
|---|---|---|
| `.moof` source files | `.oof` | |
| `void` | `u0` | |
| `int` (64-bit signed) | `i8` … `i64`, `isize`, `u8` … `u64`, `usize` | `int` corresponds to `i64` |
| `float` (64-bit) | `f32`, `f64` | `float` corresponds to `f64` |
| `struct S ( T a, T b )` | `@copy struct S(T a, T b)` | same field list in parentheses; a copy struct is a copy type, so its fields must be copy types ([Structs](../items/structs.md)) |
| `class C ( fields )` | `struct C(fields)` | moved and may own memory; its values are destroyed implicitly, or must be consumed explicitly if it is declared `@linear struct` ([Structs](../items/structs.md)) |
| `with drop(C c) { ... }` / `__drop__(C c)` | `impl C { @implicit pub u0 drop(Self self) { ... } }` | destructors are explicit unless `@implicit`, see [Object lifecycle](../ownership/lifecycle.md) |
| `extern { ... }` | `extern "C" { ... }` | the ABI is named |
| `bool` | `u1` | the boolean type is spelled `u1`, the one-bit type next to `u0` (*since 0.0.7*) |
| `bool(e)`, `char(e)`, `int(e)` | `e as u1` is not allowed; `e != 0`, `e as char`, `e as i64` | explicit conversions use `as` |
| `&[T]` (slice) | `[]T`, `[]mut T` | `&[T]` is a link to a growable array; slices are created by range indexing `a[lo..hi]` |
| `-3` (signed literal) | unary minus applied to `3` | `[-1; 3]` is valid in oof |

The memory type constructors keep their mini-oof meaning: `*T` owner of a read-only target and `*mut T` owner of a
mutable target (*since 0.0.7*; from 0.0.1 to 0.0.6 oof had only `*T`, whose target was mutable iff the place holding
it was), `&T` / `&mut T` link, `#T` raw pointer, `[T]` growable array, `[T; N]` array. `new` creates a `*mut T`. In
oof, freezing is deep and permanent: everything reached through a `*T` is read-only, and a `*T` never converts back
to `*mut T` ([Frozen values](../types/indirection.md#frozen-values)). Slices are written `[]T` / `[]mut T` instead of
`&[T]`. oof adds `#mut T`.

## Changed semantics

| Topic | mini-oof | oof |
|---|---|---|
| Implicit conversions | `bool → char → int → float`, chains of up to three conversions, `&T → #T`, `[T; N] → [T]` | only lossless numeric widening, never chained; raw pointers and buffers need explicit operations ([Conversions](../types/conversions.md)) |
| `if`/`while` conditions | may be implicitly converted to `bool` | must have type `u1` |
| `if` | not usable as a value in the compiler | an expression with a value ([Control flow](../expr/control-flow.md)) |
| Shadowing | not allowed | not allowed either, also not of items (*since 0.0.7*; [Blocks](../expr/blocks.md#no-shadowing)) |
| Indexing | `a[i]` yields a link `&T`; reads are written `*a[i]` | `a[i]` is a place of type `T` ([Arrays](../types/arrays.md)) |
| String literals | `[char; len]` without terminating zero | `[]char` to static storage, zero byte stored after the end ([Literals](../lexical/literals.md)) |
| `[e; n]` | `e` evaluated `n` times | `e` evaluated once and copied or cloned |
| Synthesized constructor | private unless all fields are `pub` | the same: public iff the type and all its fields are `pub`; further constructors `Self init(..)` ([Visibility](../items/visibility.md#construction)) |
| Global variables | always immutable | may be mutable (`@tls` or `sync`, see [Global variables](../items/globals.md)) |
| Function overloading | not allowed | allowed for different parameter lists ([Calls](../expr/calls.md#overload-resolution)) |
| Integer overflow | unspecified | checked, panics ([Primitive types](../types/primitive.md)) |
| `?T` | type only, no way to construct or inspect it | `none`, `some(e)`, `if some(x) = e`, `else`, `?!`, `match` ([Optionals](../types/optionals.md)) |

## Constructs new in oof

- primitive types `u1` (boolean), `char` as distinct types, all sized integers, `f32`
- enums with and without payloads, `match` with exhaustiveness checking
- errors: `!E` in signatures, `oof::E`, postfix `!` and `!!`, `catch` ([Error handling](../errors.md)); first with error
  sets, *since 0.0.9-preview* (D228) with enums and any other type as error types, `Result[T, E]`
- traits, `impl` blocks, methods (`.m`, `mut.m`), associated functions, `this`, `Self`
- generics `Name[T]` with trait bounds
- `ext`, attributes (`@impl`, `@tls`, `@implicit`, `@implicit_discardable`, ...)
- linear types: structs and enums declared `@linear` must be consumed explicitly
  ([Destructors](../ownership/lifecycle.md#destructors))
- `loop`, `for`, `break`/`continue` (without labels), `return` as an expression
- `x := e` shorthand declarations and `x, y := s` unpacking (instead of the `var` and `unpack` keywords), `discard`, `typeof`, `sizeof`
- optional semicolons: a line break ends a statement ([Statement termination](../expr/blocks.md#statement-termination))
- `lock` blocks (held views) and, as a design, `context` blocks and `sync` storage ([Concurrency](../concurrency.md))
- compound assignment, `%`, bitwise and shift operators, `as`, `else`, ranges
- lambdas and function pointer types (mini-oof has no function pointers)
- named arguments
- `use` with `std` paths, brace lists, wildcards and renaming ([Modules](../items/modules.md))
- the [instrumentation report](../hbc/report.md) and [static mode](../hbc/static-mode.md)

## Unchanged

Type-first declarations, immutability by default with `mut`, the `use` statement's dot-separated module paths and
`::` item paths, `pub`, `new`, the `unsafe` prefix (`unsafe f()`, `unsafe { }`), the treatment of owners and links in
hybrid borrow checking, and the rule that items can be declared only at module level.
