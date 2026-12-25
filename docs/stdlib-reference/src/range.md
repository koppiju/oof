# std.range

Ranges as values. `lo..hi` contains the values from `lo` up to but not including `hi`; `lo..=hi` includes `hi`. Written
where a value is expected (a variable, an argument, a field, a return value), a range is a value of the type `Range[T]`,
which can be stored, passed on and asked for its length.

```oof
use std.io

u8 main() {
    r := 2usize..5
    for i in r { io::println(i) }
    io::println(f"{r} has {r.len()} values")
    io::println(4 in r)

    letters := ['a', 'b', 'c', 'd', 'e', 'f']
    io::println(letters[r])
    0
}
```

```text
2
3
4
2..5 has 3 values
true
cde
```

`Range` needs no `use`: it is part of the [prelude](prelude.md). A range value can be used in the same places as a
written range:

- `for i in r` counts through a range of integers or `char` values,
- `x in r` tests whether `x` lies in the range,
- `a[r]` is the slice of `a` with these positions (`r` must be a `Range[usize]`).

Printed with `{r}`, a range looks as in the code: `2..5` or `2..=5`. See also
[range values](../../language-reference/book/expr/operators.html#range-values) in the language reference.

## The type

### `Range` {#Range}

```oof,item
@copy @impl(Eq)
pub struct Range[T](pub T lo, pub T hi, pub u1 inclusive)
```

The values from `lo` to `hi`; `inclusive` says whether `hi` itself is included. `Range` is a
[copy type](../../language-reference/book/ownership/copy-move.html), and `==` compares all three fields, so `0..3` and
`0..=2` are different ranges although they contain the same integers.

## Methods

### `contains` {#range-contains}

```oof,item
pub u1 .contains(&T x)
```

Whether `x` lies in the range. `T` can be any type with an order (`T: Ord`). `x in r` calls this method.

### `is_empty` {#range-is_empty}

```oof,item
pub u1 .is_empty()
```

Whether the range contains no value: `(3..3).is_empty()` is `true`, `(3..=3).is_empty()` is `false`. `T` can be any
type with an order (`T: Ord`).

### `len` {#range-len}

```oof,item
pub usize .len()
```

The number of values, for a range of integers: `(2..5).len()` is 3, `(2..=5).len()` is 4, and an empty range has the
length 0. Panics if the number does not fit into a `usize`; for 64-bit types that happens for the few ranges with more
than `usize::MAX` values, such as `0..=u64::MAX`.
