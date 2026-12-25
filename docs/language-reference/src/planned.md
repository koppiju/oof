# Planned features

This page collects what the language does not have yet. The other pages describe only what works in this version. The
order says nothing about when a feature comes, and details may still change.

## Functions and types

- **Private types in public signatures.** A public function, field or global whose type is private to the module is to
  become an error. The compiler accepts it today ([Visibility](items/visibility.md)).
- **Methods as values.** A function can be stored in a variable, a method cannot yet; wrap it in a
  [lambda](expr/lambdas.md) ([Function types](types/functions.md)).
- **Conversion to fallible function types.** A function that cannot fail does not convert to a function type with an
  error clause; wrap it in a lambda ([Error handling](errors.md#function-pointers)).
- **Type parameters on trait functions**, as in `trait T { U conv[U](U x) }`, and **generic traits as bounds**, as in
  `[I: Iterator[u32]]` ([Traits and implementations](items/traits.md)).
- **More for enum sets**: `impl` blocks and attributes for union enums, and generic or linear enums as members
  ([Enums](items/enums.md#enum-sets)).
- **Unions of other types.** `A | B` exists only for enums ([Error handling](errors.md#error-unions)).

- **Arrays of a computed length**: `new [e; n]` with a length that is known only at run time. A
  [collecting loop](expr/control-flow.md#collecting-loops) builds such an array today.
- **A trait for `in`**: a standard trait for containers; today, any type with a method `contains` works
  ([Operators](expr/operators.md)).
- **Formatted text as a value** that can be stored and written later, and more format specifications for types that
  define their own text ([Formatting](expr/format.md)).

## Compile-time evaluation

- `@const` globals for all types; today they are integers or a `char` ([Global variables](items/globals.md)).
- Computed `@const` globals as array lengths. A direct call, as in `[u32; f(9)]`, works.

## Conditions and proofs

- **Arithmetic in conditions on variables and fields.** Only preconditions, `ensure` and `assume` can calculate
  ([Conditions](conditions.md)).
- **Conditions on const parameters**, as in `usize i: i < N` ([Generics](types/generics.md)).
- **Postconditions of functions that can fail**: what holds after they have succeeded.
- **Termination** of walks along links, of loops that count in a field, and measures for `for` loops and for several
  functions together ([Capabilities](items/capabilities.md#termination)). `@halts(input)` on a trait function does not
  yet apply to its implementations.

## Concurrency

- **Coroutines**: `co::spawn` starts a coroutine and gives a `Promise[T]`. A bare `spawn { .. }` is reserved for them.
- **Detached tasks** that may outlive the scope that starts them, limited to values moved into them and `sync` storage.
- **`sync` fields**: a lock for one field of a struct.
- **Fair locks inside a value**, where waiting threads queue as they do for a whole variable
  ([Locks inside a value](concurrency.md#hierarchical-locks)).
- **Panics of tasks** that the joining code can handle. Today a panic ends the program.

## Systems programming

- **C interface**: functions with a variable number of arguments (`printf`), structs passed by value, C callbacks, oof
  functions that C can call, and global variables of C ([`extern`](items/extern.md)).
- **Interrupt handlers** as declarations of the language ([Capabilities](items/capabilities.md#interrupt-handlers)).
- **Ports** of the library to Windows, WASI and machines without an operating system
  ([The library](stdlib/index.md)).
- **More intrinsics**: fixed-point arithmetic and instructions of single architectures ([cix](stdlib/cix.md)).
- **A warning for raw writes** that overwrite a value whose destructor has not run ([Unsafe code](unsafe.md)).
