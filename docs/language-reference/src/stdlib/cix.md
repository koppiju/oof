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

The C backend lowers each intrinsic to the GCC/Clang builtin or C library function with the same meaning
(`__builtin_popcountll`, `__builtin_add_overflow`, `__atomic_fetch_add`, `sqrt`, …); Clang turns these into the LLVM
intrinsics named here.

## Modules

### `cix.num`

The [numeric bounds](numeric-bounds.md) `num`, `int`, `signed`, `unsigned`, `float` and the type queries `bits`,
`min_value`, `max_value`, `is_signed`.

### `cix.bits`

| Function | Result |
|---|---|
| `popcount(x)` | the number of one bits |
| `leading_zeros(x)`, `trailing_zeros(x)` | the zero bits above the highest / below the lowest one bit; the width for 0 |
| `byte_swap(x)`, `bit_reverse(x)` | the bytes / bits in reverse order |
| `funnel_shl(hi, lo, n)`, `funnel_shr(hi, lo, n)` | `hi:lo` shifted by `n` modulo the width (with `hi == lo` a rotation) |
| `little_endian()` | whether the target stores the least significant byte first |

All are generic over `T: int`.

### `cix.arith`

| Function | Result |
|---|---|
| `add_overflow`, `sub_overflow`, `mul_overflow` | `Overflowing[T](value, overflowed)`: the wrapped result and whether the exact one is out of range |
| `add_sat`, `sub_sat`, `shl_sat` | the result clamped to the range of `T` |
| `add_wrap`, `sub_wrap`, `mul_wrap` | the result modulo 2^width |
| `shl_wrap(a, u32 n)`, `shr_wrap(a, u32 n)` | `a` shifted by `n` modulo the width (arithmetic `>>` for signed types) |
| `unsafe div_unchecked`, `unsafe rem_unchecked` | `/` and `%`; the caller guarantees a nonzero divisor and no `min / -1` |

### `cix.math`, `cix.cmp` and `cix.float`

| Module | Functions |
|---|---|
| `cix.math` | `abs`, `min`, `max` (`T: num`; `abs` of the minimum wraps, float `min`/`max` ignore NaN), `minimum`, `maximum` (NaN-propagating), `pow`, `powi`, `sqrt`, `sin`, `cos`, `tan`, `exp`, `exp2`, `log`, `log2`, `log10` (`T: float`) |
| `cix.cmp` | `compare[T: int](a, b) i8` (-1, 0, 1), `floor`, `ceil`, `trunc`, `round` (halfway away from zero), `round_even` |
| `cix.float` | `fma` (one rounding), `mul_add` (fused where faster), `copy_sign`, `is_nan`, `is_infinite`, `is_finite` |

### `cix.mem` (unsafe)

`copy(#mut u8 dst, #u8 src, usize n)` (no overlap), `move` (overlap allowed) and `set(dst, u8 value, n)`. They copy
bytes, not values: copying a value with links skips their link counts. Safe code uses `std.mem`.

### `cix.atomic` (unsafe on raw pointers)

`load`, `store`, `swap`, `compare_exchange` (returning `Exchange[T](previous, exchanged)`), `fetch_add`,
`fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`, `fetch_min`, `fetch_max` for `T: int`, and the safe `fence`. Each
takes an `Ordering` (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`), which must be a constant:

| Operation | Not allowed |
|---|---|
| `load` | `Release`, `AcqRel` (it writes nothing to release) |
| `store` | `Acquire`, `AcqRel` (it reads nothing to acquire) |
| `compare_exchange`, failure ordering | `Release`, `AcqRel`, or stronger than the success ordering |
| `fence` | `Relaxed` |

A link converted to a raw pointer that only reaches atomic (or volatile) accesses does not escape: the accesses
read and write integers and never make a link from the pointer, so hybrid borrow checking needs no bookkeeping for
it.

### `cix.volatile` (unsafe)

`read[T: int](#T p)` and `write[T: int](#mut T p, T v)`: accesses that are never removed, merged or reordered with
each other, for memory-mapped device registers.

### `cix.hint`

`expect(u1 value, u1 expected)`, `black_box[T: num](x)`, `spin_loop()`, `prefetch(#u8 p)`, `trap()` and the
`unsafe unreachable()` (both `never`), and `debug_trap()`.
