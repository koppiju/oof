# std.slice

Algorithms on slices: searching, counting, reversing and sorting in place.

```oof
use std.slice
```

The functions take any slice; an array or growable array `a` is passed as `&a` (`&mut a` where a `[]mut T` is
needed). Nothing here allocates, fails or panics, and the elements are only linked, never moved.

## Functions

| Function | Description |
|---|---|
| `pub ?usize index_of[T: Eq]([]T s, &T x)` | The index of the first element equal to `x`, or `none`. |
| `pub ?usize last_index_of[T: Eq]([]T s, &T x)` | The index of the last element equal to `x`, or `none`. |
| `pub u1 contains[T: Eq]([]T s, &T x)` | Whether an element equals `x` (the same as `*x in s`). |
| `pub u1 starts_with[T: Eq]([]T s, []T prefix)` | Whether `s` begins with the elements of `prefix`; true for an empty `prefix`. |
| `pub usize count[T: Eq]([]T s, &T x)` | The number of elements equal to `x`. |
| `pub u0 reverse[T: Copy]([]mut T s)` | Reverses the order of the elements, in place. |
| `pub u1 is_sorted[T: Ord]([]T s)` | Whether the elements are in ascending order. |
| `pub u0 sort[T: Ord + Copy]([]mut T s)` | Sorts the elements in ascending order, in place. Insertion sort: stable and without allocation, but quadratic, so meant for short or nearly sorted slices. |
| `pub ?usize binary_search[T: Ord]([]T s, &T x)` | The index of an element equal to `x` in the ascending slice `s`, or `none`; if several are equal, any of their indices. On an unsorted slice the result is unspecified (but no error). |
| `pub ?T min[T: Ord + Copy]([]T s)` | A copy of the smallest element, `none` for an empty slice. |
| `pub ?T max[T: Ord + Copy]([]T s)` | A copy of the largest element, `none` for an empty slice. |

## Example

```oof
use std.io
use std.slice

u8 main() {
    mut [i32; 8] a = [5, -2, 9, 1, 7, 1, 0, 3]
    io::println(f"{slice::index_of(&a, &1) ?? 99} {slice::last_index_of(&a, &1) ?? 99} {slice::count(&a, &1)}")
    io::println(f"{slice::min(&a) ?? 0} {slice::max(&a) ?? 0} {slice::is_sorted(&a)}")
    slice::sort(&mut a)
    io::println(f"{a[0]} {a[7]} {slice::is_sorted(&a)} {slice::binary_search(&a, &7) ?? 99}")
    slice::reverse(&mut a)
    io::println(f"{a[0]} {a[7]} {slice::starts_with(&a, &[9, 7])}")
    0
}
```

```text
3 5 2
-2 9 false
-2 9 true 6
9 -2 true
```

## Planned

`rotate`, `split` and `windows`.
