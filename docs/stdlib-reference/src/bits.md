# std.bits

Operations on the bits of integers: counting, rotating and reversing them, changing the byte order, and using an integer
as a set of flags.

```oof
use std.io

u8 main() {
    x := 0b0110_1000u8
    io::println(x.count_ones())
    io::println(x.trailing_zeros())
    io::println(f"{x.rotate_left(4):b}")

    mut flags := 0u32
    flags = flags.with_bit(3)
    io::println(f"{flags} {flags.bit(3)} {flags.bit(4)}")
    0
}
```

```text
3
3
10000110
8 true false
```

No `use` is needed: these are methods of the integer types. In generic code, they are available for a type parameter
with the bound `T: int`. In the signatures below, `T` stands for the integer type itself. The methods return a new
value and leave the receiver unchanged.

Every method has a result for every input and never panics, waits or allocates. All are declared
`@nowait @nopanic @noalloc @pure` ([capabilities](../../language-reference/book/items/capabilities.html)); as pure
methods, they can be used in [conditions](../../language-reference/book/conditions.html).

## Counting bits

### `count_ones`, `count_zeros` {#int-count_ones}

```oof,item
pub u32 .count_ones()
pub u32 .count_zeros()
```

The number of bits that are 1 and 0.

### `leading_zeros`, `leading_ones` {#int-leading_zeros}

```oof,item
pub u32 .leading_zeros()
pub u32 .leading_ones()
```

The number of equal bits at the upper end, before the first other bit: `0b0110_1000u8.leading_zeros()` is 1. For a
value without another bit, the result is the width of the type: `0u8.leading_zeros()` is 8.

### `trailing_zeros`, `trailing_ones` {#int-trailing_zeros}

```oof,item
pub u32 .trailing_zeros()
pub u32 .trailing_ones()
```

The number of equal bits at the lower end, before the first other bit: `0b0110_1000u8.trailing_zeros()` is 3 and
`0u8.trailing_zeros()` is 8.

## Moving bits

### `rotate_left`, `rotate_right` {#int-rotate_left}

```oof,item
pub T .rotate_left(u32 n)
pub T .rotate_right(u32 n)
```

The bits shifted by `n` places, where those pushed out at one end come in at the other. `n` may be larger than the
width; the bits then go around more than once.

### `reverse_bits` {#int-reverse_bits}

```oof,item
pub T .reverse_bits()
```

The bits in reverse order: `0b0110_1000u8` becomes `0b0001_0110`.

### `swap_bytes` {#int-swap_bytes}

```oof,item
pub T .swap_bytes()
```

The bytes in reverse order: `0x1234u16.swap_bytes()` is `0x3412`.

## Byte order

File formats and network protocols fix the order of the bytes of a number: *big-endian* stores the highest byte first,
*little-endian* the lowest. Most current processors are little-endian.

### `to_be`, `T::from_be` {#int-to_be}

```oof,item
pub T .to_be()
pub T from_be(T x)
```

Convert between the order of the processor and big-endian. `x.to_be()` is the number whose bytes in memory are those of
`x` in big-endian order; `T::from_be` turns it back.

### `to_le`, `T::from_le` {#int-to_le}

```oof,item
pub T .to_le()
pub T from_le(T x)
```

The same for little-endian. On a little-endian processor, both return their argument.

## Single bits

Bit 0 is the lowest. A position beyond the width of the type is not an error: `bit` returns `false` for it, and the
other methods return `this` unchanged.

### `bit` {#int-bit}

```oof,item
pub u1 .bit(u32 i)
```

Whether bit `i` is 1.

### `with_bit`, `without_bit` {#int-with_bit}

```oof,item
pub T .with_bit(u32 i)
pub T .without_bit(u32 i)
```

`this` with bit `i` set to 1 or to 0.

### `with_bit_flipped` {#int-with_bit_flipped}

```oof,item
pub T .with_bit_flipped(u32 i)
```

`this` with bit `i` changed from 0 to 1 or from 1 to 0.

## Powers of two

Only the unsigned types have these methods.

### `is_power_of_two` {#unsigned-is_power_of_two}

```oof,item
pub u1 .is_power_of_two()
```

Whether `this` is 1, 2, 4, 8 and so on, that is, has exactly one bit that is 1.

### `next_power_of_two` {#unsigned-next_power_of_two}

```oof,item
pub ?T .next_power_of_two()
```

The smallest power of two that is not smaller than `this`: `100u32.next_power_of_two()` is 128, and for 0 it is 1. The
result is `none` if it does not fit into the type, as for `200u8`.
