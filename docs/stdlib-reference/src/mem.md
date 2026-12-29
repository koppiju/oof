# std.mem

The size of types, and the error of an allocation that fails.

```oof
use std.io
use std.mem

u8 main() {
    io::println(mem::size_of[i64]())
    0
}
```

```text
8
```

Copying, filling and growing arrays are methods of the arrays, see [`std.array`](array.md).

### `size_of` {#size_of}

```oof,item
pub usize size_of[T]()
```

The size of a value of type `T` in bytes.

### `HeapErr` {#HeapErr}

```oof,item
@copy
pub enum HeapErr(
    /// No memory is left, or the size of the block (`count * sizeof(T)`) does not fit into a `usize`.
    OutOfMemory,
)
```

Why memory could not be allocated. The type is declared in [`sal.heap`](sal.md#salheap).
