# std.slice

Algorithms on slices: access by index without a panic, searching, counting, reversing and sorting in place, as
methods of the slice types (`s.get(i)`, `s.index_of(&x)`, `a.sort()`).

```oof
use std.slice
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.slice` is needed only to name its items through the module (`slice::x`).

The methods are declared for `[]T` (and `[]mut T` where they change the elements), with the bounds each needs:
`impl []T: Eq`, `impl []T: Ord`, `impl []mut T: Ord`, ... Arrays and growable arrays have them too: a method
call on an array or growable array that finds no method of its own uses the slice of its elements. The methods
that change the elements need a receiver that may be changed (`mut a`). Nothing here allocates, fails or panics;
the elements are only linked, never copied or moved out; `reverse` and `sort` exchange them in place (*preview*), so
they work for elements of any type, owned text (`[char]`) and move structs included. `get` and `get_mut` are declared without bounds (`impl []T`,
`impl []mut T`); growable arrays have a `get_mut` of their own (`impl [T]`, *preview*), whose receiver is the array
itself rather than a slice of it: the call keeps no slice alive besides the link it returns, which lets hybrid
borrow checking prove more about calls through that link.

Text (`[]char`) has these methods as well: `"hello".starts_with("he")`, `line.ends_with("\n")`. The text methods of
[`std.str`](str.md) add what is specific to text.

## Methods

| Method | Description |
|---|---|
| `pub ?&T .get(usize i)` | A link to the element at index `i`, or `none` if `i` is not below the length: `if some(x) = s.get(i) { .. }`. Unlike `s[i]`, it cannot panic, and it costs no bounds check. |
| `pub ?&mut T mut.get_mut(usize i)` | A mutable link to the element at index `i`, or `none` if `i` is not below the length. Needs `[]mut T`. |
| `pub ?&mut T mut.get_mut(usize i)` (on `[T]`) | The same for a growable array (*preview*). |
| `pub ?usize .index_of(&T x)` | The index of the first element equal to `x`, or `none`. Needs `T: Eq`. |
| `pub ?usize .last_index_of(&T x)` | The index of the last element equal to `x`, or `none`. Needs `T: Eq`. |
| `pub u1 .contains(&T x)` | Whether an element equals `x` (the same as `*x in s`). Needs `T: Eq`. |
| `pub u1 .starts_with([]T prefix)` | Whether the slice begins with the elements of `prefix`; true for an empty `prefix`. Needs `T: Eq`. |
| `pub u1 .ends_with([]T suffix)` | Whether the slice ends with the elements of `suffix`; true for an empty `suffix`. Needs `T: Eq`. |
| `pub usize .count(&T x)` | The number of elements equal to `x`. Needs `T: Eq`. |
| `pub u1 .is_sorted()` | Whether the elements are in ascending order. Needs `T: Ord`. |
| `pub ?usize .binary_search(&T x)` | The index of an element equal to `x` in the ascending slice, or `none`; of several equal elements, any. On an unsorted slice the result is unspecified. Needs `T: Ord`. |
| `pub ?T .min()` | A copy of the smallest element, `none` for an empty slice. Needs `T: Ord + Copy`. |
| `pub ?T .max()` | A copy of the largest element, `none` for an empty slice. Needs `T: Ord + Copy`. |
| `pub u0 mut.reverse()` | Reverses the order of the elements: `a.reverse()`. Needs `[]mut T` (before the preview also `T: Copy`). |
| `pub u0 mut.sort()` | Sorts the elements in ascending order: insertion sort, stable and without allocation, but quadratic, so meant for short or nearly sorted slices. Needs `[]mut T`, `T: Ord` (before the preview also `T: Copy`). Text sorts by its bytes: `["bo", "Zoe", "ann"]` becomes `[Zoe, ann, bo]`. |

## Example

```oof
use std.io

u8 main() {
    mut [i32; 8] a = [5, -2, 9, 1, 7, 1, 0, 3]
    io::println(f"{a.index_of(&1) else 99} {a.last_index_of(&1) else 99} {a.count(&1)} {a.contains(&9)}")
    io::println(f"{a.min() else 0} {a.max() else 0} {a.is_sorted()} {a.starts_with(&[5, -2])} {a.ends_with(&[0, 3])}")
    a.sort()
    io::println(f"{a[0]} {a[7]} {a.is_sorted()} {a.binary_search(&7) else 99}")
    a.reverse()
    io::println(f"{a[0]} {a[7]}")
    mut [[char]] names = ["mia", "bo", "Ann"]
    names.sort()
    io::println(f"{names}")
    0
}
```

```text
3 5 2 true
-2 9 false true true
-2 9 true 6
9 -2
[Ann, bo, mia]
```

## Planned

`rotate`, `split` and `windows`.
