# Compiler intrinsics: `cix`

> **Preview** (*since 0.0.8*). `cix.fixed` (fixed-point arithmetic), `cix.arch` (architecture instructions) and
> `cix.libcalls` (the support routines of targets without a C library) are planned.

The modules under the root `cix` declare the machine-level operations the compiler implements itself: bit
counting, overflow-aware arithmetic, math functions, atomics, volatile accesses and hints. Each function corresponds
to one LLVM intrinsic or a small fixed pattern and has no oof body. `std` builds its safe modules on them; user
code may use them directly.

## Declarations

A function of a `cix` module declared with `@intrinsic("name")` and without a body is implemented by the compiler:

```oof
@intrinsic("llvm.ctpop") pub T popcount[T: int](T x)
```

- Only modules of `cix` may declare intrinsics; elsewhere `@intrinsic` is an error.
- The name must be one the compiler knows, and the declaration must have its number of parameters.
- Every type parameter must have a [numeric bound](numeric-bounds.md), so that each call is one operation on one
  machine type.
- An intrinsic cannot be used as a function value; wrap it in a function.
- The ordering arguments of atomic operations must be constants (`Ordering::SeqCst`), and only the orderings the
  operation allows are accepted (see `cix.atomic`).

Every safe intrinsic is total: where LLVM leaves a result undefined (the leading zeros of 0, the absolute value of
the minimum, shift amounts beyond the width), `cix` defines it. None of them panics or adds an entry to the
instrumentation report. The `unsafe` ones (`cix.mem`, `cix.atomic`, `cix.volatile`, `unchecked` division,
`unreachable`) carry the obligations of [unsafe code](../unsafe.md).

`cix.mem` is typed (*since 0.0.9*): `copy[T]`, `move[T]` and `set[T]` take pointers to elements of type `T` and
count elements, not bytes. They are ordinary generic functions over the byte-level intrinsics `llvm.memcpy`,
`llvm.memmove` and `llvm.memset`: they compute the size `count * sizeof(T)` with checked arithmetic, so a count whose
size does not fit into a `usize` panics (`integer overflow`) instead of touching a wrapped-around number of bytes,
like every other overflow (it is a [`@nopanic`](../items/capabilities.md) site, not a report entry). Owning and
mutable raw pointers are passed without casts, since raw pointers lend themselves as weaker ones
([conversions](../types/indirection.md#raw-pointers)).

The C backend lowers each intrinsic to the GCC/Clang builtin or C library function with the same meaning
(`__builtin_popcountll`, `__builtin_add_overflow`, `__atomic_fetch_add`, `sqrt`, …); Clang turns these into the LLVM
intrinsics named here.

## Modules

`cix.num` (the [numeric bounds](numeric-bounds.md) and type queries), `cix.arith`, `cix.bits`, `cix.cmp`,
`cix.float`, `cix.math`, `cix.mem`, `cix.atomic`, `cix.volatile` and `cix.hint`. Their declarations are listed in
the [standard library reference](../../../stdlib-reference/book/cix.html).

A link converted to a raw pointer that only reaches atomic (or volatile) accesses does not escape: the accesses
read and write integers and never make a link from the pointer, so hybrid borrow checking needs no bookkeeping for
it.
