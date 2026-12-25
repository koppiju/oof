# std.mem

Copying, filling and appending several elements at once, emptying a growable array, and growing one without a panic when
no memory is left.

```oof
use std.io

u8 main() {
    mut a := [1, 2, 3, 4]
    mut b := [0, 0]
    copied := b.copy_from(&a)
    io::println(f"{copied} copied: {b}")

    a.fill(7)
    io::println(a)

    mut v := b.to_array()       // a growable copy
    v.append(&a)
    io::println(v)
    v.clear()
    io::println(v.len)
    0
}
```

```text
2 copied: [1, 2]
[7, 7, 7, 7]
[1, 2, 7, 7, 7, 7]
0
```

The methods need no `use`; `mem::size_of` needs `use std.mem`. Methods of slices work for arrays and growable arrays
too. Copying needs elements of a [copy type](../../language-reference/book/ownership/copy-move.html), such as numbers.

## Copying and filling

### `to_array` {#to_array}

```oof,item
pub [T] .to_array()
```

A new growable array with copies of the elements.

### `copy_from` {#copy_from}

```oof,item
pub usize mut.copy_from([]T src)
```

Copies the elements of `src` to the same positions of `this` and returns how many it copied. If the lengths differ, the
shorter one counts.

### `fill` {#fill}

```oof,item
pub u0 mut.fill(T value)
```

Sets every element to `value`.

### `swap_with` {#swap_with}

```oof,item
pub usize mut.swap_with([]mut T other)
```

Exchanges the elements at the same positions of `this` and `other` and returns how many it exchanged. If the lengths
differ, the shorter one counts.

## Growable arrays

A growable array keeps its elements in one block of memory. When the block is full, growing the array moves the elements
to a larger one, so there must be no link to an element at that time. The compiler proves this or inserts a check, see
[address stability](../../language-reference/book/hbc/address-stability.html).

`push` and `append` panic if no memory is left. The `try_` methods return the error `HeapErr::OutOfMemory` instead, and
the array stays as it was.

### `append`, `try_append` {#append}

```oof,item
pub u0 mut.append([]T items)
pub u0 mut.try_append([]T items) !HeapErr
```

Adds copies of all elements of `items` at the end.

### `try_push` {#try_push}

```oof,item
pub u0 mut.try_push(T value) !HeapErr
```

Adds `value` at the end, like the built-in [`push`](builtin-types.md#push). If no memory is left, `value` is destroyed.

### `try_reserve` {#try_reserve}

```oof,item
pub u0 mut.try_reserve(usize n) !HeapErr
```

Makes room for `n` more elements, so that the next `n` calls of `push` need no new memory.

```oof
use std.io

u8 main() {
    mut v := new [u32]
    v.try_reserve(3) catch e {
        io::eprintln(f"cannot store the numbers: {e}")
        return 1
    }
    for i in 0..3 { v.push(i) }
    io::println(v)
    0
}
```

```text
[0, 1, 2]
```

### `clear` {#clear}

```oof,item
pub u0 mut.clear()
```

Removes and destroys all elements. The memory is kept for new ones.

### `HeapErr` {#HeapErr}

```oof,item
@copy
pub enum HeapErr(
    /// No memory is left, or the size of the block (`count * sizeof(T)`) does not fit into a `usize`.
    OutOfMemory,
)
```

Why memory could not be allocated. The type is declared in [`sal.heap`](sal.md#salheap).

## The size of a type

### `size_of` {#size_of}

```oof,item
pub usize size_of[T]()
```

The size of a value of type `T` in bytes: `mem::size_of[i64]()` is 8.
