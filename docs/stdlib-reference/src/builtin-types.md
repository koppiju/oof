# Built-in types

What numbers, text and arrays can do without any `use`. Some operations are part of the language, others are methods
that the standard library declares for the built-in types. Both are called the same way: type `.` after a value to see
them in the [editor](../../compiler-reference/book/editors.html).

```oof
use std.io

u8 main() {
    mut v := new [10, 20, 30]
    v.push(40)
    io::println(v.pop() else 0)
    io::println(f"{v.len} elements, the first is {v[0]}")
    io::println(v[1..])

    io::println("  Ada ".trim())
    io::println(u8::MAX)
    0
}
```

```text
40
3 elements, the first is 10
[20, 30]
Ada
255
```

| Type | Methods and constants, for example | Described in |
|---|---|---|
| integers | `u32::MAX`, `u32::parse("42")`, `x.try_add(y)`, `x.count_ones()` | [std.num](num.md), [std.bits](bits.md) |
| `f32`, `f64` | `f64::EPSILON`, `x.sqrt()`, `x.floor()` | [std.math](math.md) |
| `char` | `c.is_digit()`, `c.digit_value(16)` | [std.str](str.md), [std.num](num.md) |
| arrays, slices, growable arrays | `a.sort()`, `a.contains(&x)`, `a.fill(0)` | [std.slice](slice.md), [std.mem](mem.md) |
| text | `s.trim()`, `s.split(',')`, `s.to_upper()` | [std.str](str.md), [std.string](string.md) |
| numbers, `char` and other ordered copy types | `a.max(b)`, `a.clamp(lo, hi)` | [std.cmp](cmp.md) |

This page describes the operations that are part of the language.

## Arrays and slices

An array `[T; N]` has a fixed number of elements. A slice (`[]T`, or `[]mut T` to change the elements) is a view of
elements that belong to something else. See [arrays and slices](../../language-reference/book/types/arrays.html).

- `a.len` is the number of elements. It is a field, so there are no parentheses.
- `a[i]` is the element at index `i`, counted from 0. If the compiler cannot prove that the index is in range, the
  program checks it and panics if it is not.
- `a[i..j]` is the slice of the elements from `i` up to but not including `j`. Either end can be left out: `a[1..]`,
  `a[..3]`, `a[..]`.
- `x in a` and `x !in a` test whether an element equals `x`.
- `a == b` and `a < b` compare element by element; see [std.cmp](cmp.md#which-types-can-be-compared).

Where a slice is expected, an array and a growable array convert to one: `[]u32 all = a`. For a mutable slice, write
`&mut a`.

## Growable arrays: `[T]`

A growable array owns its elements and can change its length. `new [T]` is an empty one, `new [1, 2, 3]` has the given
elements, and `new [0; 100]` contains 100 copies of a value. It can do everything arrays can, and in addition what
follows. More methods, such as `append` and `clear`, are in [std.mem](mem.md#growable-arrays).

### `push` {#push}

```oof,item
u0 mut.push(T x)
```

Adds `x` at the end. When there is no room left, the elements move to a larger block of memory, so there must be no link
to an element at that time; the compiler proves this or adds a check
([address stability](../../language-reference/book/hbc/address-stability.html)). Panics if no memory is left;
[`try_push`](mem.md#try_push) returns an error instead.

### `pop` {#pop}

```oof,item
?T mut.pop()
```

Removes the last element and returns it, or `none` if the array is empty. If you don't need the element, end the call
with a semicolon: `v.pop();`.

### `swap_remove` {#swap_remove}

```oof,item
?T mut.swap_remove(usize i)
```

Removes the element at index `i` and returns it, or `none` if there is no such element. The last element takes its place,
so the order changes, but no other element has to move.

## Converting to a growable array

Where a growable array is expected, an array and a string literal convert to a new one, and an f-string converts to a new
`[char]`:

```oof
use std.io

u8 main() {
    [char] name = "Ada"
    [char] label = f"user {name}"
    [u32] numbers = [1, 2, 3]
    io::println(f"{label} {numbers.len}")
    0
}
```

```text
user Ada 3
```

A slice does not convert by itself, because copying it could take long without anyone noticing. Copy it with
[`s.to_array()`](mem.md#to_array), or `s.copy()` for text. See
[conversions](../../language-reference/book/types/conversions.html#growable-arrays).

## Text

Text is a sequence of `char`, and a `char` is one byte. There are two types: `[char]` is text that belongs to its variable
and can grow, and `[]char` is a view of text stored elsewhere. A string literal such as `"abc"` converts to either. An
[f-string](../../language-reference/book/expr/format.html) such as `f"x = {x}"` creates new text.

## Futures: `Future[T]`

The result of starting a task with `thread::spawn { .. }` or on a [pool](thread.md#Pool): a value of type `T` that will be
there when the task has ended. A future is a [linear type](../../language-reference/book/ownership/lifecycle.html): the
compiler requires that each one is joined or cancelled, so no task is forgotten.

```oof
use std.io
use std.thread

u8 main() {
    f := thread::spawn { 6 * 7 }
    io::println(f->join())
    0
}
```

```text
42
```

### `join` {#future-join}

```oof,item
pub T join(Future[T] f)
```

Waits until the task has ended and returns its value: `f->join()`.

### `cancel` {#future-cancel}

```oof,item
pub u0 cancel(Future[T] f)
```

Asks the task to stop, waits until it has ended and throws its value away: `f->cancel()`. The task finds out with
[`thread::cancelled()`](thread.md#cancelled).
