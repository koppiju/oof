# Built-in types

The compiler provides some operations on built-in types directly; they need no import. Beyond them, modules of the
standard library declare methods, associated functions and constants of the built-in types. The prelude loads these
modules into every program, so their methods need no import either:

| Type | Module | Examples |
|---|---|---|
| integers | [`std.num`](num.md), [`std.bits`](bits.md) | `u32::MAX`, `u32::parse("42")`, `x.try_add(y)`, `x.count_ones()` |
| `f32`, `f64` | [`std.math`](math.md) | `f64::EPSILON`, `x.sqrt()`, `x.floor()` |
| `char` | [`std.num`](num.md), [`std.str`](str.md) | `c.digit_value(16)`, `c.is_space()` |
| slices, arrays, growable arrays | [`std.slice`](slice.md), [`std.mem`](mem.md) | `a.sort()`, `s.index_of(&x)`, `dst.copy_from(src)`, `v.append(items)` |
| text (`[]char`, `[char]`) | [`std.str`](str.md), [`std.string`](string.md) | `s.trim()`, `s.split(',')`, `parts.join(", ")` |

Type `.` after a value to see what can be done with it.

## Arrays and slices: `[T; N]`, `[]T`, `[]mut T`

| Operation | Result |
|---|---|
| `a.len` | the number of elements (`usize`), a field, not a method |
| `a[i]` | element `i`; bounds-checked unless the compiler proves `i` in range |
| `a[i..j]`, `a[i..]`, `a[..j]`, `a[..]` | a slice of the elements `i` to `j - 1` (`[]mut T` where a mutable slice is expected) |
| `x in a`, `x !in a` | whether an element `== x` exists (a linear scan, *since 0.0.7*, see [Membership](../../language-reference/book/expr/operators.html#membership)) |
| `a == b`, `a != b` | equal lengths and equal elements; arrays, growable arrays and slices compare with each other |
| `a < b`, `a <= b`, `a > b`, `a >= b` | the lexicographic order; a prefix comes before the longer sequence |

An array or growable array converts implicitly to a slice of its elements (`[]u32 all = a` for an array,
`[]u32 view = v` for a growable array, the same as `&a` and `&v`; a `[]mut u32` needs `&mut a`). A method of a slice type that the standard library declares applies to
arrays and growable arrays too: `fixed.contains(" ")` for a `[char; 3]`. See
[Arrays and slices](../../language-reference/book/types/arrays.html).

## Growable arrays: `[T]`

| Operation | Result |
|---|---|
| `new [T]` | an empty growable array |
| `new [a, b, c]`, `new [e; n]` | a growable array holding the listed elements, or `n` copies of the copy value `e` |
| `v.push(x)` | appends `x`, which is moved into the array; may relocate the buffer |
| `v.pop()` | removes the last element and returns it as `?T`: `none` if the array is empty |
| `v.swap_remove(i)` | removes the element at `i` and returns it as `?T` (`none` if `i` is not below `v.len`); the last element takes its place, so the order of the others changes (*since 0.0.8*) |
| `v.clear()` | removes and drops all elements, keeping the buffer ([`std.mem`](mem.md), *since 0.0.9*) |
| `v.len`, `v[i]`, slicing, comparisons | as for arrays |
| `for x in v`, `for &x in v`, `for &mut x in v` | copies of the elements (copy types) or the elements themselves, consuming `v`; links to the elements ([`for`](../../language-reference/book/expr/control-flow.html#for)) |

Where a growable array `[T]` is expected (a parameter, a declaration with a type, a return value, a field of a
constructor, ...), an array `[T; N]` and a link `&[T; N]` to an array of copy elements (a string literal) convert to
a new growable array, and an f-string converts to a new `[char]` (*since 0.0.14*): `m.insert(0, "ada")` for a
`Map[u32, [char]]`, `[char] label = f"item {n}"`. The conversion allocates. A slice `[]T` and a link to a growable
array do not convert, since that would copy a sequence of any length without a trace: copy them explicitly with
`s.to_array()` (`s.copy()` for text). See
[Conversions](../../language-reference/book/types/conversions.html#growable-arrays).

`v.push`, `v.pop` and `v.swap_remove` need `v` to be a mutable place. Growing the buffer may move its elements, so
`push` is rejected or checked while links into the array exist
([address stability](../../language-reference/book/hbc/address-stability.html)). The result of `v.pop()` may be
dropped by ending the statement with `;` (`v.pop();`); the other results must be used or dropped with `discard`.

## Text

Text is a sequence of bytes: the owned, growable `[char]` and the view `[]char`. A string literal `"abc"` is a link
to a constant array (`&[char; 3]`) that converts to `[]char` wherever a slice is expected; it is not a `[char]`,
but converts to a new one where a `[char]` is expected.
An f-string becomes a new `[char]` where text is expected (`[char] s = f"x = {x}"`) or with `.to_str()`.

## Futures: `Future[T]`

The value of `thread::spawn { .. }`, `thread::spawn f(x)` and `executor.spawn { .. }`
([concurrency](../../language-reference/book/concurrency.html#spawning-threads), [std.thread](thread.md)); it was
called `Promise[T]` before D232 (`Promise` is reserved for coroutines). A future is linear: it must be consumed by
exactly one of

```oof
pub T  Future::join(Future[T] f)      // waits for the task and returns its value
pub u0 Future::cancel(Future[T] f)    // requests cancellation, waits for the task to stop, discards the value
```

called as `f->join()` and `f->cancel()` (the move-call operator, *since 0.0.6*; `Future::join(f)` is the same
call).

## Example

```oof
use std.io

u8 main() {
    mut v := new [10, 20, 30, 40]
    v.push(50)
    last := v.pop() else 0
    moved := v.swap_remove(0) else 0
    io::println(f"{last} {moved} {v.len} {v[0]}")
    []i32 view = &v
    io::println(f"{view[1..] == [20, 30]} {20 in v} {new [1, 2] < new [1, 3]}")
    0
}
```

```text
50 10 3 40
true true true
```
