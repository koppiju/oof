# Compiler intrinsics: `cix`

Processors have instructions that ordinary code cannot express well, such as one that counts the bits of a number.
The modules of `cix` offer them as functions, called *intrinsics*. The compiler replaces each call with the operation
itself:

```oof
use std.io
use cix.bits

u8 main() {
    io::println(f"{bits::popcount(255u32)} bits are set")
    io::println(f"{bits::leading_zeros(1u8)} zeros come first")
    0
}
```

```text
8 bits are set
7 zeros come first
```

Most programs do not need `cix`, because `std` has the same operations as methods (`x.count_ones()`), written with
these intrinsics.

## Modules

| Module | Contents |
|---|---|
| `cix.num` | the [numeric bounds](numeric-bounds.md), and functions that ask for the properties of a number type |
| `cix.arith` | arithmetic that wraps, saturates or reports an overflow |
| `cix.bits` | counting, reversing and shifting bits |
| `cix.cmp` | comparing in three ways, rounding |
| `cix.float`, `cix.math` | operations on floating point numbers; roots, powers, sines and so on |
| `cix.mem` | copying and filling memory |
| `cix.atomic` | operations on memory that several threads use at once |
| `cix.volatile` | accesses that the compiler must not remove, for hardware registers |
| `cix.hint` | hints for the optimizer |

Their functions are listed in the [standard library reference](../../../stdlib-reference/book/cix.html).

## Safe and unsafe intrinsics

A safe intrinsic has a defined result for every input, also where processors differ: the number of leading zeros of 0,
the absolute value of the smallest number, a shift by more bits than the number has. It never panics and adds nothing
to the [instrumentation report](../hbc/report.md).

The `unsafe` ones have conditions that the caller must keep, described with each function (see
[Unsafe code](../unsafe.md)). They are found in `cix.mem`, `cix.atomic` and `cix.volatile`; unchecked division and
`unreachable` belong to them as well.

The functions `copy[T]`, `move[T]` and `set[T]` of `cix.mem` count elements of type `T`, not bytes. If the size in
bytes does not fit into a `usize`, they panic with `integer overflow`:

```oof
use std.io
use cix.mem

u8 main() {
    from := [3u32, 4]
    mut to := [0u32, 0]
    // two elements, eight bytes
    unsafe mem::copy(&mut to[0] as #mut u32, &from[0] as #u32, 2)
    io::println(f"{to[0]} {to[1]}")
    0
}
```

```text
3 4
```

A link that is converted to a raw pointer only for an atomic or volatile access needs no bookkeeping in
[hybrid borrow checking](../hbc/index.md), because these accesses never make a new link from the pointer.

## Declarations

An intrinsic is declared with `@intrinsic("name")` and has no body:

```oof,item
@intrinsic("llvm.ctpop") pub T popcount[T: int](T x)
```

- Only the modules of `cix` can declare intrinsics.
- The compiler must know the name, and the number of parameters must fit.
- Every type parameter needs a [numeric bound](numeric-bounds.md), so that each call is an operation on one machine
  type.
- An intrinsic cannot be used as a function value. Wrap it in a function or lambda: `(x) => bits::popcount(x)`.
- The memory orderings of atomic operations must be constants (`Ordering::SeqCst`) that the operation allows.

The names are those of LLVM. The compiler translates each intrinsic to the built-in function of Clang or the function of
the C library that means the same, such as `__builtin_popcountll`, `__atomic_fetch_add` or `sqrt`.
