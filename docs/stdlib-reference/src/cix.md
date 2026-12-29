# cix: compiler intrinsics

Operations that correspond to single machine instructions, or to a few of them: counting bits, arithmetic with defined
overflow, atomic and volatile memory accesses, copying raw memory. The compiler implements them itself. The modules of
`std` are built on them.

Most programs should use `std` instead: [`std.num`](num.md) and [`std.bits`](bits.md) for integers, [`std.math`](math.md)
for floating point numbers, [`std.array`](array.md) for copying and filling memory and [`std.atomic`](atomic.md) for atomics. They offer the same
operations as methods. `cix` is for code that needs exactly these operations, such as device drivers and allocators.

```oof
use std.io
use cix.arith
use cix.bits

u8 main() {
    r := arith::add_overflow(250u8, 10u8)
    io::println(f"{r.value} {r.overflowed}")
    io::println(arith::add_sat(250u8, 10u8))
    io::println(bits::popcount(0xf0u8))
    0
}
```

```text
4 true
255
4
```

The functions that are not marked `unsafe` have a defined result for every input. They never panic and add nothing to the
[report](../../language-reference/book/hbc/report.html). For the `unsafe` ones, the caller must make sure that the
conditions in the description hold; see [unsafe code](../../language-reference/book/unsafe.html). The rules for intrinsics
are in the [language reference](../../language-reference/book/stdlib/cix.html).

`T` stands for any type of the kind that is given in the brackets, such as `T: int` for an integer type.

## cix.num

Kinds of numbers and questions about number types. See
[numeric bounds](../../language-reference/book/stdlib/numeric-bounds.html).

### `num`, `int`, `signed`, `unsigned`, `float` {#num}

```oof,item
pub trait num {}
pub trait int {}
pub trait signed {}
pub trait unsigned {}
pub trait float {}
```

Bounds for type parameters: all numbers; the integer types; those with a sign (`i8` to `i64`, `isize`); those without
(`u8` to `u64`, `usize`); `f32` and `f64`. The compiler implements them, and only for these types.

### `bits`, `is_signed` {#num-bits}

```oof,item
pub u32 bits[T: num]()
pub u1 is_signed[T: num]()
```

The width of the type in bits, and whether it has negative values: `num::bits[u16]()` is 16.

### `min_value`, `max_value` {#num-min_value}

```oof,item
pub T min_value[T: int]()
pub T max_value[T: int]()
```

The smallest and the largest value of the type.

## cix.arith

Integer arithmetic that never panics. The wrapping and saturating operations are also methods of the integer types, in
[`std.num`](num.md).

### `add_overflow`, `sub_overflow`, `mul_overflow` {#arith-add_overflow}

```oof,item
pub Overflowing[T] add_overflow[T: int](T a, T b)
pub Overflowing[T] sub_overflow[T: int](T a, T b)
pub Overflowing[T] mul_overflow[T: int](T a, T b)
```

The result without the bits that do not fit, and whether there were any.

### `Overflowing` {#arith-Overflowing}

```oof,item
@copy
pub struct Overflowing[T: int](pub T value, pub u1 overflowed)
```

The result of these functions.

### `add_sat`, `sub_sat` {#arith-add_sat}

```oof,item
pub T add_sat[T: int](T a, T b)
pub T sub_sat[T: int](T a, T b)
```

The exact result, or the largest or smallest value of the type if it is out of range.

### `shl_sat` {#arith-shl_sat}

```oof,item
pub T shl_sat[T: int](T a, T n)
```

`a` shifted left by `n` bits, or the largest or smallest value of the type if bits would be lost.

### `add_wrap`, `sub_wrap`, `mul_wrap` {#arith-add_wrap}

```oof,item
pub T add_wrap[T: int](T a, T b)
pub T sub_wrap[T: int](T a, T b)
pub T mul_wrap[T: int](T a, T b)
```

The result without the bits that do not fit.

### `shl_wrap`, `shr_wrap` {#arith-shl_wrap}

```oof,item
pub T shl_wrap[T: int](T a, u32 n)
pub T shr_wrap[T: int](T a, u32 n)
```

`a` shifted by the remainder of `n` divided by the width of the type. For signed types, `shr_wrap` fills the upper bits
with the sign.

### `div_unchecked`, `rem_unchecked` {#arith-div_unchecked}

```oof,item
pub unsafe T div_unchecked[T: int](T a, T b)
pub unsafe T rem_unchecked[T: int](T a, T b)
```

The quotient, rounded toward zero, and the remainder. The caller must make sure that `b` is not 0, and that `a` is not
the smallest value of a signed type while `b` is -1.

## cix.bits

As methods, most of these operations are in [`std.bits`](bits.md).

### `popcount` {#bits-popcount}

```oof,item
pub T popcount[T: int](T x)
```

The number of bits that are 1.

### `leading_zeros`, `trailing_zeros` {#bits-leading_zeros}

```oof,item
pub T leading_zeros[T: int](T x)
pub T trailing_zeros[T: int](T x)
```

The number of 0 bits above the highest 1 bit, and below the lowest one. For 0, the result is the width of the type.

### `byte_swap`, `bit_reverse` {#bits-byte_swap}

```oof,item
pub T byte_swap[T: int](T x)
pub T bit_reverse[T: int](T x)
```

The bytes or the bits of `x` in reverse order.

### `funnel_shl`, `funnel_shr` {#bits-funnel_shl}

```oof,item
pub T funnel_shl[T: int](T hi, T lo, T n)
pub T funnel_shr[T: int](T hi, T lo, T n)
```

Shift the double-width number made of `hi` and `lo` by `n` bits and return its upper half (`funnel_shl`) or its lower
half (`funnel_shr`). With the same value for `hi` and `lo`, they rotate it. `n` counts modulo the width.

### `little_endian` {#bits-little_endian}

```oof,item
pub u1 little_endian()
```

Whether the processor stores the lowest byte of a number first.

## cix.cmp

### `compare` {#cmp-compare}

```oof,item
pub i8 compare[T: int](T a, T b)
```

-1, 0 or 1 if `a` is less than, equal to or greater than `b`.

### `floor`, `ceil`, `trunc`, `round`, `round_even` {#cmp-floor}

```oof,item
pub T floor[T: float](T x)
pub T ceil[T: float](T x)
pub T trunc[T: float](T x)
pub T round[T: float](T x)
pub T round_even[T: float](T x)
```

Round to an integral value: down, up, toward zero, to the nearest one with halves away from zero, and to the nearest one
with halves to the even one.

## cix.float

### `fma`, `mul_add` {#float-fma}

```oof,item
pub T fma[T: float](T a, T b, T c)
pub T mul_add[T: float](T a, T b, T c)
```

`a * b + c`. `fma` always rounds once; `mul_add` does so only where that is faster than rounding twice.

### `copy_sign` {#float-copy_sign}

```oof,item
pub T copy_sign[T: float](T a, T b)
```

The absolute value of `a` with the sign of `b`.

### `is_nan`, `is_infinite`, `is_finite` {#float-is_nan}

```oof,item
pub u1 is_nan[T: float](T x)
pub u1 is_infinite[T: float](T x)
pub u1 is_finite[T: float](T x)
```

Whether `x` is NaN, infinite, or neither of them.

## cix.math

Mathematical functions; as methods, those for floating point numbers are in [`std.math`](math.md).

### `abs` {#math-abs}

```oof,item
pub T abs[T: num](T x)
```

The absolute value. For the smallest value of a signed integer type, whose absolute value does not fit, the result is that
value itself.

### `min`, `max` {#math-min}

```oof,item
pub T min[T: num](T a, T b)
pub T max[T: num](T a, T b)
```

The smaller and the larger value. If one of two floating point numbers is NaN, the result is the other.

### `minimum`, `maximum` {#math-minimum}

```oof,item
pub T minimum[T: float](T a, T b)
pub T maximum[T: float](T a, T b)
```

The smaller and the larger number, or NaN if one of them is NaN. -0.0 is smaller than 0.0.

### `pow`, `powi` {#math-pow}

```oof,item
pub T pow[T: float](T a, T b)
pub T powi[T: float](T a, i32 n)
```

`a` to the power `b`, and to the integer power `n`.

### `sqrt` {#math-sqrt}

```oof,item
pub T sqrt[T: float](T x)
```

The square root; NaN for a negative number.

### `sin`, `cos`, `tan` {#math-sin}

```oof,item
pub T sin[T: float](T x)
pub T cos[T: float](T x)
pub T tan[T: float](T x)
```

Sine, cosine and tangent of an angle in radians.

### `exp`, `exp2` {#math-exp}

```oof,item
pub T exp[T: float](T x)
pub T exp2[T: float](T x)
```

e and 2 to the power `x`.

### `log`, `log2`, `log10` {#math-log}

```oof,item
pub T log[T: float](T x)
pub T log2[T: float](T x)
pub T log10[T: float](T x)
```

The logarithms to the base e, 2 and 10.

## cix.mem

Copying and filling raw memory. The safe counterparts are the methods
[`copy_from`](array.md#copy_from) and [`fill`](array.md#fill) of arrays.

`count` is a number of values of the type `T`, not of bytes. If their size does not fit into a `usize`, the functions
panic. They copy the bytes of the values and nothing else; for values that contain links or own memory, this has
consequences that [unsafe code](../../language-reference/book/unsafe.html) describes. To copy bytes, convert both pointers
with `as #mut u8` and `as #u8`.

```oof
use std.io
use cix.mem

u8 main() {
    src := [1u32, 2, 3]
    mut dst := [0u32; 3]
    unsafe mem::copy(&mut dst as #mut u32, &src as #u32, 3)
    io::println(dst)
    0
}
```

```text
[1, 2, 3]
```

### `copy` {#mem-copy}

```oof,item
pub unsafe u0 copy[T](#mut T dst, #T src, usize count)
```

Copies `count` values from `src` to `dst`. Both ranges must be valid and must not overlap.

### `move` {#mem-move}

```oof,item
pub unsafe u0 move[T](#mut T dst, #T src, usize count)
```

Like `copy`, for ranges that may overlap.

### `set` {#mem-set}

```oof,item
pub unsafe u0 set[T](#mut T dst, u8 byte, usize count)
```

Sets every byte of `count` values at `dst` to `byte`. The range must be valid.

## cix.atomic

Atomic operations on raw pointers. [`std.atomic`](atomic.md) offers them as a safe type and explains the memory order.

The pointer must be valid and aligned, and all threads must access the location only atomically while others may use it.
The memory order must be a constant.

### `Ordering` {#atomic-Ordering}

```oof,item
@copy
pub enum Ordering(
    /// Atomicity only: orders no other access.
    Relaxed,
    /// For a load: the accesses after it are not moved before it.
    Acquire,
    /// For a store: the accesses before it are not moved after it.
    Release,
    /// For a read-modify-write: both `Acquire` and `Release`.
    AcqRel,
    /// `AcqRel`, and one total order of all `SeqCst` operations.
    SeqCst,
)
```

How an atomic operation orders the other memory accesses of its thread, from the weakest to the strongest.

### `load`, `store` {#atomic-load}

```oof,item
pub unsafe T load[T: int](#T p, Ordering order)
pub unsafe u0 store[T: int](#mut T p, T v, Ordering order)
```

Reads or writes the value. `load` does not accept `Release` and `AcqRel`, and `store` does not accept `Acquire` and
`AcqRel`.

### `swap` {#atomic-swap}

```oof,item
pub unsafe T swap[T: int](#mut T p, T v, Ordering order)
```

Writes `v` and returns the previous value.

### `compare_exchange` {#atomic-compare_exchange}

```oof,item
pub unsafe Exchange[T] compare_exchange[T: int](
    #mut T p,
    T expected,
    T desired,
    Ordering success,
    Ordering fail,
)
```

Writes `desired` if the value is `expected`. `success` is the order if it was written, `fail` if not; `fail` cannot be
`Release` or `AcqRel`, nor stronger than `success`.

### `Exchange` {#atomic-Exchange}

```oof,item
@copy
pub struct Exchange[T: int](pub T previous, pub u1 exchanged)
```

The result of `compare_exchange`: the previous value, and whether `desired` was written.

### `fetch_add`, `fetch_sub`, … {#atomic-fetch_add}

```oof,item
pub unsafe T fetch_add[T: int](#mut T p, T v, Ordering order)
pub unsafe T fetch_sub[T: int](#mut T p, T v, Ordering order)
pub unsafe T fetch_and[T: int](#mut T p, T v, Ordering order)
pub unsafe T fetch_or[T: int](#mut T p, T v, Ordering order)
pub unsafe T fetch_xor[T: int](#mut T p, T v, Ordering order)
pub unsafe T fetch_min[T: int](#mut T p, T v, Ordering order)
pub unsafe T fetch_max[T: int](#mut T p, T v, Ordering order)
```

Combine the value with `v`, write the result and return the previous value. Additions and subtractions wrap around.

### `fence` {#atomic-fence}

```oof,item
pub u0 fence(Ordering order)
```

Orders the memory accesses before and after it without accessing memory itself. Does not accept `Relaxed`.

## cix.volatile

Memory accesses that the compiler never removes, combines or reorders with each other. They are needed for the registers
of devices, where every access has an effect. The pointer must be valid and aligned.

### `read`, `write` {#volatile-read}

```oof,item
pub unsafe T read[T: int](#T p)
pub unsafe u0 write[T: int](#mut T p, T v)
```

Read from and write to `p`.

## cix.hint

### `expect` {#hint-expect}

```oof,item
pub u1 expect(u1 value, u1 expected)
```

Returns `value` and tells the compiler that it is probably `expected`, so that this case can be made faster.

### `black_box` {#hint-black_box}

```oof,item
pub T black_box[T: num](T x)
```

Returns `x` in a way the compiler cannot see through. In measurements, this keeps a computation from being removed because
its result is not used.

### `spin_loop` {#hint-spin_loop}

```oof,item
pub u0 spin_loop()
```

Tells the processor that the thread waits in a loop.

### `prefetch` {#hint-prefetch}

```oof,item
pub u0 prefetch(#u8 p)
```

Asks the processor to load the memory at `p` into its cache. `p` need not be valid.

### `trap` {#hint-trap}

```oof,item
pub never trap()
```

Ends the program at once and abnormally, without a message and without destructors.

### `debug_trap` {#hint-debug_trap}

```oof,item
pub u0 debug_trap()
```

Stops the program in a debugger, which can let it continue.

### `unreachable` {#hint-unreachable}

```oof,item
pub unsafe never unreachable()
```

Promises the compiler that this place is never reached; if it is, anything can happen. The expression
[`unreachable`](../../language-reference/book/expr/control-flow.html#unreachable) of the language is the safe
alternative: the compiler proves or checks it.
