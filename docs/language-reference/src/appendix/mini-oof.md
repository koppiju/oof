# Appendix: Differences to mini-oof

mini-oof is a small language that was made to demonstrate
[hybrid borrow checking](../hbc/index.md). It has a compiler and a language reference of its own. This page is for readers
who know mini-oof. Most ideas are the same in oof, but some things are written differently, so mini-oof programs do not
compile as oof programs.

## Changed spellings

| mini-oof | oof | Remarks |
|---|---|---|
| files `.moof` | files `.oof` | |
| `void` | `u0` | |
| `int` | `i64` | there are also `i8` to `i32`, `u8` to `u64`, `isize` and `usize` |
| `float` | `f64` | there is also `f32` |
| `bool` | `u1` | |
| `struct S ( T a, T b )` | `@copy struct S(T a, T b)` | values are copied, so all fields must be copy types ([Structs](../items/structs.md)) |
| `class C ( fields )` | `struct C(fields)` | values are moved and may own memory; with `@linear struct` they must be consumed explicitly |
| `with drop(C c) { ... }`, `__drop__(C c)` | `impl C { @implicit pub u0 drop(Self self) { ... } }` | without `@implicit`, the program calls the destructor itself ([Object lifecycle](../ownership/lifecycle.md)) |
| `extern { ... }` | `extern "C" { ... }` | |
| `bool(e)`, `char(e)`, `int(e)` | `e != 0`, `e as char`, `e as i64` | |
| `&[T]` (slice) | `[]T`, `[]mut T` | made by `a[lo..hi]`; in oof, `&[T]` is a link to a growable array |

The other types with symbols mean the same in both languages: `*T` and `*mut T` own a value, `&T` and `&mut T` link to
one, `#T` is a raw pointer, `[T]` a growable array and `[T; N]` an array. Two things are new:

- `new` gives a `*mut T`. Everything that is reached through a `*T` is read-only, and a `*T` never becomes a `*mut T`
  again ([Frozen values](../types/indirection.md#frozen-values)).
- `#mut T` is a raw pointer through which the target can be written.

## Changed semantics

| Topic | mini-oof | oof |
|---|---|---|
| implicit conversions | `bool` to `char` to `int` to `float`, up to three in a row; `&T` to `#T`; `[T; N]` to `[T]` | only between numbers, and only if no value can be lost ([Conversions](../types/conversions.md)) |
| condition of `if` and `while` | converted to `bool` | must have the type `u1` |
| `if` | a statement | an expression with a value ([Control flow](../expr/control-flow.md)) |
| `a[i]` | a link `&T`, read with `*a[i]` | the element itself ([Arrays](../types/arrays.md)) |
| string literals | arrays `[char; len]` | slices `[]char`, with a zero byte after the end ([Literals](../lexical/literals.md)) |
| `[e; n]` | evaluates `e` `n` times | evaluates `e` once and copies or clones the value |
| global variables | never change | may change, as `@tls` or `sync` ([Global variables](../items/globals.md)) |
| functions with the same name | not allowed | allowed with different parameters ([Calls](../expr/calls.md#overload-resolution)) |
| integer overflow | not specified | panics ([Primitive types](../types/primitive.md)) |
| `?T` | has no operations | `none`, `some(e)`, `if some(x) = e`, `else`, `?!`, `match` ([Optionals](../types/optionals.md)) |

## Constructs new in oof

- enums and pattern matching with `match`
- [errors](../errors.md): `!E` in signatures, `oof::E`, `!`, `!!` and `catch`
- `impl` blocks with methods and associated functions, and traits
- generic types and functions, `Name[T]`
- [linear types](../ownership/lifecycle.md#destructors), whose values must be consumed explicitly
- [preconditions and other conditions](../conditions.md) that the compiler proves
- tasks, `sync` storage and `lock` blocks ([Concurrency](../concurrency.md))
- `loop`, `for`, `break` and `continue`
- `x := e` for declarations and `x, y := s` for unpacking, instead of the keywords `var` and `unpack`
- `discard`, `typeof` and `sizeof`
- compound assignments like `+=`, `%`, bitwise operators, ranges
- lambdas, function pointers and named arguments
- [statements that end at a line break](../expr/blocks.md#statement-termination), so that `;` is optional
- `use` with lists, wildcards and renaming ([Modules](../items/modules.md)), and attributes such as `@implicit`
- the [instrumentation report](../hbc/report.md) and [static mode](../hbc/static-mode.md)

## Unchanged

- The type comes first in a declaration.
- Variables do not change unless they are declared `mut`.
- Names cannot be shadowed.
- Owners, links and the rules of hybrid borrow checking.
- `pub`, `new` and `unsafe`, module paths with dots and item paths with `::`.
- Items are declared at the top level of a module only.
