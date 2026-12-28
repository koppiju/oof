# cix: compiler intrinsics

The modules under the root `cix` declare the machine-level operations that the compiler implements itself: bit
operations, overflow-aware arithmetic, math functions, atomics, volatile accesses and hints. Each is declared with
`@intrinsic("name")` and has no oof body; the compiler lowers it to one instruction or a small fixed pattern (the C
backend uses the GCC/Clang builtin or C library function with the same meaning). `std` builds its safe modules on
them; programs may use them directly:

```oof
use cix.bits
use cix.arith::{ Overflowing }
```

The rules for these declarations (only `cix` may declare intrinsics, every type parameter has a numeric bound,
intrinsics cannot be used as function values, atomic orderings must be constants) are in the language reference,
[Compiler intrinsics](../../language-reference/book/stdlib/cix.html).

Every safe intrinsic is total: where the machine leaves a result undefined (the leading zeros of 0, the absolute
value of the minimum, shift amounts beyond the width), `cix` defines it. None of them panics or adds an entry to
the instrumentation report. The `unsafe` ones (`cix.mem`, `cix.atomic` apart from `fence`, `cix.volatile`, the
unchecked division, `unreachable`) carry the obligations of [unsafe code](../../language-reference/book/unsafe.html):
the caller guarantees what the description requires.

## cix.num

The [numeric bounds](../../language-reference/book/stdlib/numeric-bounds.html) and type queries. The compiler
implements the traits for exactly the machine number types of their class; they cannot be implemented by hand. A
bound `T: int` lets a generic body use the operators, literals and `as` conversions of the integer types, and
implies `Copy`, `Eq` and `Ord`.

| Item | Description |
|---|---|
| `pub trait num {}` | Every integer and floating point type. |
| `pub trait int {}` | `u8`..`u64`, `usize`, `i8`..`i64`, `isize`. |
| `pub trait signed {}` | `i8`..`i64`, `isize`. |
| `pub trait unsigned {}` | `u8`..`u64`, `usize`. |
| `pub trait float {}` | `f32`, `f64`. |
| `@intrinsic("num.bits") pub u32 bits[T: num]()` | The width of `T` in bits (`bits[u16]()` is 16); a constant after monomorphization. |
| `@intrinsic("num.min_value") pub T min_value[T: int]()` | The smallest value of `T` (`min_value[i8]()` is -128). |
| `@intrinsic("num.max_value") pub T max_value[T: int]()` | The largest value of `T` (`max_value[u8]()` is 255). |
| `@intrinsic("num.is_signed") pub u1 is_signed[T: num]()` | Whether `T` has negative values: the signed integer types and the float types. |

## cix.arith

Integer arithmetic that never panics: with an overflow flag, saturating or wrapping. Plain `+`, `-` and `*` stay
checked; these are the explicit alternatives.

| Item | Description |
|---|---|
| `@copy pub struct Overflowing[T: int](pub T value, pub u1 overflowed)` | The wrapped result of an operation and whether the exact result was out of range. |
| `pub Overflowing[T] add_overflow[T: int](T a, T b)` | `a + b` modulo 2^width, and whether the exact sum is out of range. |
| `pub Overflowing[T] sub_overflow[T: int](T a, T b)` | `a - b` modulo 2^width, and whether the exact difference is out of range. |
| `pub Overflowing[T] mul_overflow[T: int](T a, T b)` | `a * b` modulo 2^width, and whether the exact product is out of range. |
| `pub T add_sat[T: int](T a, T b)` | `a + b`, clamped to the range of `T`. |
| `pub T sub_sat[T: int](T a, T b)` | `a - b`, clamped to the range of `T`. |
| `pub T shl_sat[T: int](T a, T n)` | `a << n`, clamped to the range of `T` if bits would be lost (an `n` of at least the width saturates any nonzero `a`). |
| `pub T add_wrap[T: int](T a, T b)` | `a + b` modulo 2^width. |
| `pub T sub_wrap[T: int](T a, T b)` | `a - b` modulo 2^width. |
| `pub T mul_wrap[T: int](T a, T b)` | `a * b` modulo 2^width. |
| `pub T shl_wrap[T: int](T a, u32 n)` | `a << (n mod width)`. |
| `pub T shr_wrap[T: int](T a, u32 n)` | `a >> (n mod width)`, arithmetic for signed and logical for unsigned types. |
| `pub unsafe T div_unchecked[T: int](T a, T b)` | `a / b` rounded toward zero. The caller guarantees that `b` is not zero and that the quotient is in range (not `min_value() / -1`). |
| `pub unsafe T rem_unchecked[T: int](T a, T b)` | The remainder of `a / b`, with the precondition of `div_unchecked`. |

Each function is declared with its intrinsic name: `@intrinsic("add.with.overflow") pub Overflowing[T]
add_overflow[T: int](T a, T b)`, `@intrinsic("wrapping.add")`, `@intrinsic("add.sat")`,
`@intrinsic("unchecked.div")`, and so on.

## cix.bits

| Function | Description |
|---|---|
| `@intrinsic("llvm.ctpop") pub T popcount[T: int](T x)` | The number of one bits. |
| `@intrinsic("llvm.ctlz") pub T leading_zeros[T: int](T x)` | The number of zero bits above the highest one bit; the width of `T` for zero. |
| `@intrinsic("llvm.cttz") pub T trailing_zeros[T: int](T x)` | The number of zero bits below the lowest one bit; the width of `T` for zero. |
| `@intrinsic("llvm.bswap") pub T byte_swap[T: int](T x)` | The bytes of `x` in reverse order (`x` itself for 8-bit types). |
| `@intrinsic("llvm.bitreverse") pub T bit_reverse[T: int](T x)` | The bits of `x` in reverse order. |
| `@intrinsic("llvm.fshl") pub T funnel_shl[T: int](T hi, T lo, T n)` | The upper half of the double-width value `hi:lo` shifted left by `n` modulo the width; with `hi == lo` a left rotation. |
| `@intrinsic("llvm.fshr") pub T funnel_shr[T: int](T hi, T lo, T n)` | The lower half of `hi:lo` shifted right by `n` modulo the width; with `hi == lo` a right rotation. |
| `@intrinsic("target.little_endian") pub u1 little_endian()` | Whether the target stores the least significant byte of a number first (a constant of the target). |

## cix.cmp

| Function | Description |
|---|---|
| `@intrinsic("cmp") pub i8 compare[T: int](T a, T b)` | -1, 0 or 1 as `a` is less than, equal to or greater than `b`. |
| `@intrinsic("llvm.floor") pub T floor[T: float](T x)` | The largest integral value not above `x`. |
| `@intrinsic("llvm.ceil") pub T ceil[T: float](T x)` | The smallest integral value not below `x`. |
| `@intrinsic("llvm.trunc") pub T trunc[T: float](T x)` | `x` rounded toward zero. |
| `@intrinsic("llvm.round") pub T round[T: float](T x)` | `x` rounded to the nearest integral value, halfway cases away from zero. |
| `@intrinsic("llvm.roundeven") pub T round_even[T: float](T x)` | `x` rounded to the nearest integral value, halfway cases to the even one. |

## cix.float

| Function | Description |
|---|---|
| `@intrinsic("llvm.fma") pub T fma[T: float](T a, T b, T c)` | `a * b + c` with a single rounding. |
| `@intrinsic("llvm.fmuladd") pub T mul_add[T: float](T a, T b, T c)` | `a * b + c`, with a single rounding where that is faster than two. |
| `@intrinsic("llvm.copysign") pub T copy_sign[T: float](T a, T b)` | The magnitude of `a` with the sign of `b`. |
| `@intrinsic("fpclass.nan") pub u1 is_nan[T: float](T x)` | Whether `x` is NaN. |
| `@intrinsic("fpclass.infinite") pub u1 is_infinite[T: float](T x)` | Whether `x` is positive or negative infinity. |
| `@intrinsic("fpclass.finite") pub u1 is_finite[T: float](T x)` | Whether `x` is neither infinite nor NaN. |

## cix.math

| Function | Description |
|---|---|
| `@intrinsic("abs") pub T abs[T: num](T x)` | The absolute value. The minimum of a signed integer type is its own absolute value (it wraps). |
| `@intrinsic("min") pub T min[T: num](T a, T b)` | The smaller value; for floats, a NaN operand is ignored. |
| `@intrinsic("max") pub T max[T: num](T a, T b)` | The larger value; for floats, a NaN operand is ignored. |
| `@intrinsic("llvm.minimum") pub T minimum[T: float](T a, T b)` | The smaller value, NaN if either is NaN; -0.0 is below 0.0. |
| `@intrinsic("llvm.maximum") pub T maximum[T: float](T a, T b)` | The larger value, NaN if either is NaN; 0.0 is above -0.0. |
| `@intrinsic("llvm.pow") pub T pow[T: float](T a, T b)` | `a` to the power `b`. |
| `@intrinsic("llvm.powi") pub T powi[T: float](T a, i32 n)` | `a` to the integer power `n`. |
| `@intrinsic("llvm.sqrt") pub T sqrt[T: float](T x)` | The square root; NaN for negative values. |
| `@intrinsic("llvm.sin") pub T sin[T: float](T x)` | The sine of `x` (radians). |
| `@intrinsic("llvm.cos") pub T cos[T: float](T x)` | The cosine of `x` (radians). |
| `@intrinsic("llvm.tan") pub T tan[T: float](T x)` | The tangent of `x` (radians). |
| `@intrinsic("llvm.exp") pub T exp[T: float](T x)` | e to the power `x`. |
| `@intrinsic("llvm.exp2") pub T exp2[T: float](T x)` | 2 to the power `x`. |
| `@intrinsic("llvm.log") pub T log[T: float](T x)` | The natural logarithm. |
| `@intrinsic("llvm.log2") pub T log2[T: float](T x)` | The base-2 logarithm. |
| `@intrinsic("llvm.log10") pub T log10[T: float](T x)` | The base-10 logarithm. |

## cix.mem

Raw memory operations, typed by their elements like [`sal.heap`](sal.md) (*since 0.0.9*): `count` is a number of
values of type `T`, not of bytes. They copy the bytes of the values, not the values: copying a value that contains
links skips their link counts, which is one of the obligations of
[unsafe code](../../language-reference/book/unsafe.html). Safe code uses [`std.mem`](mem.md).

Raw pointers lend themselves as weaker ones, so no casts are needed: a block `#own T` from `sal.heap` is passed as
`dst` or `src` and stays owned (the call only reads its address), a `#mut T` is passed as `src`. A count whose size
`count * sizeof(T)` does not fit into a `usize` panics (`integer overflow`) before any memory is touched. For raw
bytes, convert both pointers with `as #u8` (or `as #mut u8`).

| Function | Description |
|---|---|
| `pub unsafe u0 copy[T](#mut T dst, #T src, usize count)` | Copies `count` values of type `T` from `src` to `dst`. Both ranges must be valid and must not overlap. |
| `pub unsafe u0 move[T](#mut T dst, #T src, usize count)` | Copies `count` values of type `T` from `src` to `dst`. Both ranges must be valid; they may overlap. |
| `pub unsafe u0 set[T](#mut T dst, u8 byte, usize count)` | Sets every byte of `count` values of type `T` at `dst` to `byte`. The range must be valid. |

```oof
use sal.heap
use cix.mem

pub struct Vector[T](#own T buf, usize cap, usize len)

impl Vector[T: Copy] {
    pub Self .clone() {
        buf := unsafe heap::alloc[T](this.cap)!!
        unsafe mem::copy(buf, this.buf, this.len)   // `buf` lends `#mut T`, `this.buf` lends `#T`
        Self(buf, this.cap, this.len)               // `buf` is still owned: it moves into the clone
    }
}
```

Calls written for the byte-level functions of earlier versions (`copy(#mut u8 dst, #u8 src, usize n)`) that no longer
fit are errors that explain the typed signature.

## cix.atomic

Atomic operations on raw pointers. The pointer must be valid and aligned, and every concurrent access to the
location must be atomic. The ordering arguments must be constants. Safe code uses [`std.atomic`](atomic.md).

| Item | Description |
|---|---|
| `@copy pub enum Ordering(Relaxed, Acquire, Release, AcqRel, SeqCst)` | The memory ordering of an atomic operation, from the weakest to the strongest. |
| `@copy pub struct Exchange[T: int](pub T previous, pub u1 exchanged)` | The previous value of a compare-exchange and whether the new value was written. |
| `pub unsafe T load[T: int](#T p, Ordering order)` | Reads `*p` (not `Release` or `AcqRel`). |
| `pub unsafe u0 store[T: int](#mut T p, T v, Ordering order)` | Writes `v` to `*p` (not `Acquire` or `AcqRel`). |
| `pub unsafe T swap[T: int](#mut T p, T v, Ordering order)` | Writes `v` to `*p` and returns the previous value. |
| `pub unsafe Exchange[T] compare_exchange[T: int](#mut T p, T expected, T desired, Ordering success, Ordering fail)` | Writes `desired` to `*p` if it holds `expected`. `fail` orders the read of a failed exchange: not `Release` or `AcqRel`, and not stronger than `success`. |
| `pub unsafe T fetch_add[T: int](#mut T p, T v, Ordering order)` | Adds `v` to `*p` (wrapping) and returns the previous value. |
| `pub unsafe T fetch_sub[T: int](#mut T p, T v, Ordering order)` | Subtracts `v` from `*p` (wrapping) and returns the previous value. |
| `pub unsafe T fetch_and[T: int](#mut T p, T v, Ordering order)` | `*p &= v`; returns the previous value. |
| `pub unsafe T fetch_or[T: int](#mut T p, T v, Ordering order)` | `*p \|= v`; returns the previous value. |
| `pub unsafe T fetch_xor[T: int](#mut T p, T v, Ordering order)` | `*p ^= v`; returns the previous value. |
| `pub unsafe T fetch_min[T: int](#mut T p, T v, Ordering order)` | `*p = min(*p, v)`; returns the previous value. |
| `pub unsafe T fetch_max[T: int](#mut T p, T v, Ordering order)` | `*p = max(*p, v)`; returns the previous value. |
| `pub u0 fence(Ordering order)` | A memory fence (not `Relaxed`). Safe. |

The functions are declared `@intrinsic("atomic.load")`, `@intrinsic("atomic.store")`, `@intrinsic("atomic.swap")`,
`@intrinsic("atomic.cmpxchg")`, `@intrinsic("atomic.fetch_add")` ... `@intrinsic("atomic.fence")`.

## cix.volatile

Volatile accesses, for memory-mapped device registers: the compiler never removes, merges or reorders them with
each other. The pointer must be valid and aligned.

| Function | Description |
|---|---|
| `@intrinsic("volatile.read") pub unsafe T read[T: int](#T p)` | Reads `*p`. |
| `@intrinsic("volatile.write") pub unsafe u0 write[T: int](#mut T p, T v)` | Writes `v` to `*p`. |

## cix.hint

Hints to the optimizer and the processor, and traps. None of them changes what a correct program computes, except
`trap` and `unreachable`.

| Function | Description |
|---|---|
| `@intrinsic("llvm.expect") pub u1 expect(u1 value, u1 expected)` | `value`; tells the optimizer that it is probably `expected` (for the more likely branch of an `if`). |
| `@intrinsic("black_box") pub T black_box[T: num](T x)` | `x`, through an operation the optimizer cannot see into (for benchmarks). |
| `@intrinsic("spin_loop") pub u0 spin_loop()` | Tells the processor that the thread waits in a busy loop. |
| `@intrinsic("llvm.prefetch") pub u0 prefetch(#u8 p)` | Asks the processor to load the cache line of `p`; `p` need not be valid. |
| `@intrinsic("llvm.trap") pub never trap()` | Stops the program abnormally, without running anything else (no output, no destructors). |
| `@intrinsic("llvm.debugtrap") pub u0 debug_trap()` | Stops in an attached debugger; the program continues when the debugger resumes it. |
| `@intrinsic("unreachable") pub unsafe never unreachable()` | Tells the optimizer that the call is never reached. Reaching it is undefined behaviour. Not to be confused with the expression [`unreachable`](../../language-reference/book/expr/control-flow.html#unreachable), which the compiler proves or checks at run time; the hint is always called through its module (`hint::unreachable()`). |

## Example

```oof
use std.io
use cix.bits
use cix.arith
use cix.cmp

u8 main() {
    o := arith::add_overflow(250u8, 10u8)
    io::println(f"{o.value} {o.overflowed} {arith::add_sat(250u8, 10u8)} {arith::shr_wrap(-16i32, 2)}")
    io::println(f"{bits::popcount(0xf0u8)} {bits::leading_zeros(0u16)} {bits::funnel_shl(0x81u8, 0x81u8, 1u8)}")
    io::println(f"{cmp::compare(3, 7)} {cmp::round(2.5)} {cmp::round_even(2.5)}")
    0
}
```

```text
4 true 255 -4
4 16 3
-1 3 2
```

## Planned

`cix.fixed` (fixed-point arithmetic), `cix.arch` (architecture-specific instructions such as wait-for-interrupt)
and `cix.libcalls` (the support routines of targets without a C library).
