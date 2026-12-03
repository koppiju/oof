# std.mem

Safe memory operations on slices and growable arrays of copy types: copying, appending, filling and exchanging
elements, as methods (`dst.copy_from(src)`, `v.append(items)`); emptying growable arrays of any element type
(`v.clear()`); and the size of a type.

```oof
use std.mem
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.mem` is needed only to name its items through the module (`mem::x`).

Each operation means exactly the element-wise assignments it is described by (`dst[i] = src[i]`,
`out.push(x)`), including the link counts of elements that are links, so they are safe for every `T: Copy`. For
plain data the C compiler turns the loops into `memcpy` and `memset`. Raw byte copies are
[`cix.mem`](cix.md#cixmem) (unsafe).

None of them fails or panics: an operation on slices of different lengths works on their common prefix and returns
how many elements it touched. The methods of slices apply to arrays and growable arrays too; the ones that change
elements (`copy_from`, `fill`, `swap_with`) need the receiver to be a place that may be changed (`mut a`).
Comparing slices needs no method: `a == b` and `a < b` compare element by element.

## Methods

| Method of `[]T` | Description |
|---|---|
| `pub [T] .to_array()` | A new growable array with copies of the elements, owned by the caller: `s.to_array()`. |

| Method of `[]mut T` | Description |
|---|---|
| `pub usize mut.copy_from([]T src)` | Copies `src[i]` to `this[i]` for every index of the shorter slice; returns the number of elements copied. The slices cannot overlap: a `[]mut T` excludes every other link to its elements. |
| `pub u0 mut.fill(T value)` | Sets every element to `value`. |
| `pub usize mut.swap_with([]mut T other)` | Exchanges `this[i]` and `other[i]` for every index of the shorter slice; returns the number exchanged. |

| Method of `[T]` | Description |
|---|---|
| `pub u0 mut.append([]T items)` | Appends copies of the elements of `items`, in order. May relocate the buffer, so no link into the array may be alive. |

| Method of `[T]` (any `T`) | Description |
|---|---|
| `pub u0 mut.clear()` | Removes and drops all elements, keeping the buffer for new ones. |

## Functions

| Function | Description |
|---|---|
| `pub usize size_of[T]()` | The size of a value of type `T` in bytes, a constant: `mem::size_of[i64]()` is 8. |

## Example

```oof
use std.io
use std.mem

u8 main() {
    mut [i32; 4] a = [1, 2, 3, 4]
    mut [i32; 2] b = [0, 0]
    copied := b.copy_from(&a)
    a.fill(7)
    mut grown := b.to_array()
    grown.append(&a)
    io::println(f"{copied} {b[1]} {grown.len} {grown == [1, 2, 7, 7, 7, 7]} {mem::size_of[u64]()}")
    0
}
```

```text
2 2 6 true 8
```

## Planned

`align_of`, and `zeroed` (unsafe).
