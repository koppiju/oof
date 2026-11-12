# Arrays and slices

## Arrays

`[T; N]` is a fixed-size sequence of `N` values of type `T`, stored inline. `N` is a constant expression of type
`usize`. Multi-dimensional arrays are arrays of arrays: `[[f32; 4]; 4]`.

```oof
[u32; 3] a = [1, 2, 3]
[u8; 64] buf = [0; 64]        // repetition: the element is copied (Copy) or cloned (Clone) N-1 times
```

An array type with `N = 0` is equivalent to `u0` and therefore cannot be used as the type of a variable; the compiler
warns when such a type is written.

## Indexing

`a[i]` denotes the `i`-th element of `a` (`i` of type `usize`, untyped literals adapt). The expression is a *place*:
it can be read, assigned, and linked to (`&a[i]`, `&mut a[i]`).

If `i` is a constant the compiler checks it against the length. Otherwise the index is checked at run time and
an out-of-range index panics; the check is listed in the [instrumentation report](../hbc/report.md) unless the compiler
can prove the index in range (e.g. a loop `for i in 0..a.len` over the same array).

## Slices

A slice link `&[T]` (or `&mut [T]`) refers to a contiguous sequence of elements stored elsewhere: in an array, in a
growable array or in static storage. It consists of a link to the first element and a length (`s.len`).

```oof
[u32; 5] a = [1, 2, 3, 4, 5]
&[u32] all  = &a           // arrays convert to slices
&[u32] mid  = &a[1..4]     // elements 1, 2, 3
```

Slice links are links: they protect the storage they point into in the same way as `&T`.

## Growable arrays

`*[T]` is an owner of a heap buffer of `T`s with a length and a capacity. It is a move type.

```oof
mut v := new [u32]                 // *[u32], empty
v.push(1)
v.push(2)
&[u32] view = &v                   // slice of the current elements
```

Growing the buffer may move its elements to a new allocation. While a link into the buffer exists, an operation that
would relocate it is rejected statically or panics at run time (see [Address stability](../hbc/address-stability.md)).
