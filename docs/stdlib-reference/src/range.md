# std.range

*Since 0.0.16.* Ranges as values: `lo..hi` and `lo..=hi` written where a value is expected (a variable, an argument,
a field, a return value) make a `Range[T]`
([range values](../../language-reference/book/expr/operators.html#range-values)). The prelude re-exports `Range`, so
no `use` is needed.

The head of a `for` loop, an index and the right side of `in` take a written range directly and never make a value:
`for i in 0..n` stays a counting loop. A `Range` value is iterated by the same counting loop (`for i in r`, integer
and `char` bounds), tested with `x in r` (`contains`), and slices with `a[r]` (a `Range[usize]`).

## Items

| Item | Description |
|---|---|
| `@copy @impl(Eq) pub struct Range[T](pub T lo, pub T hi, pub u1 inclusive)` | The values from `lo` up to `hi`: `lo..hi` leaves `hi` out, `lo..=hi` includes it (`inclusive`). A copy value of three fields; `==` compares all three. |
| `pub u1 .contains(&T x)` | For an ordered `T` (`T: Ord`): whether `x` lies in the range, `lo <= x` and `x < hi` (`x <= hi` if inclusive). `x in r` calls it. |
| `pub u1 .is_empty()` | For an ordered `T`: whether the range holds no value, `hi <= lo` (`hi < lo` if inclusive). `(3..3).is_empty()` is true, `(3..=3).is_empty()` false. |
| `pub usize .len()` | For an integer `T` (`T: int`): the number of values, `(2..5).len()` is 3, `(2..=5).len()` is 4, 0 if the range is empty. Panics if the count does not fit in a `usize` (only `0..=u64::MAX` and the full `i64` range). |

None of the methods fails or allocates. The language implements `Fmt` for a range of `Fmt` values: `{r}` writes it as
it is written in code, `2..5` or `2..=5`.

## Example

```oof
use std.io

Range[usize] inner(usize n) { 1..n - 1 }

u8 main() {
    a := [3u32, 1, 4, 1, 5, 9]
    r := inner(a.len)
    mut sum := 0u32
    for i in r { sum += a[i] }
    io::println(f"{r} has {r.len()} values, sum {sum}, slice {a[r]}")
    io::println(f"{2 in r} {5 in r} {(0..=0).is_empty()}")
    0
}
```

```text
1..5 has 4 values, sum 11, slice [1, 4, 1, 5]
true false false
```
