# std.slice

Methods for the elements of slices and arrays: access that cannot panic, searching, sorting and reversing.

```oof
use std.io

u8 main() {
    mut a := [5, -2, 9, 1, 7]
    io::println(a.contains(&9))
    io::println(a.max() else 0)

    a.sort()
    io::println(a)

    if some(x) = a.get(2) { io::println(f"element 2 is {x}") }
    io::println(a.get(100) == none)
    0
}
```

```text
true
9
[-2, 1, 5, 7, 9]
element 2 is 5
true
```

The methods need no `use`. They are declared for the slice types `[]T` and `[]mut T`, and arrays (`[T; N]`) and growable
arrays (`[T]`) have them too, because a call on an array uses the slice of its elements. Text is a slice of `char`, so
`"hello".starts_with("he")` works as well; [`std.str`](str.md) adds methods that only make sense for text.

The methods do not copy or move the elements, unless their description says so. None of them allocates, fails or panics.
Values to search for are passed as a link: `a.index_of(&x)`.

## Access by index

### `get` {#get}

```oof,item
@pure pub ?&T .get(usize i)
```

A link to the element at index `i`, or `none` if there is no such element. Use it instead of `a[i]`, which panics, when
the index may be out of range.

### `get_mut` {#get_mut}

```oof,item
pub ?&mut T mut.get_mut(usize i)
```

A mutable link to the element at index `i`, or `none`: `if some(x) = a.get_mut(0) { *x += 1 }`. The receiver must be
mutable. Growable arrays have a method of their own with the same signature and the same meaning.

## Searching

The elements must implement [`Eq`](cmp.md#Eq).

### `contains` {#contains}

```oof,item
@pure pub u1 .contains(&T x)
```

Whether an element equals `x`. The operator `in` does the same: `x in a`.

### `index_of`, `last_index_of` {#index_of}

```oof,item
@pure pub ?usize .index_of(&T x)
@pure pub ?usize .last_index_of(&T x)
```

The index of the first and of the last element that equals `x`, or `none`.

### `count` {#count}

```oof,item
@pure pub usize .count(&T x)
```

The number of elements that equal `x`.

### `starts_with`, `ends_with` {#starts_with}

```oof,item
@pure pub u1 .starts_with([]T prefix)
@pure pub u1 .ends_with([]T suffix)
```

Whether the slice begins with the elements of `prefix`, or ends with those of `suffix`. For an empty argument, the
result is `true`.

## Order

The elements must implement [`Ord`](cmp.md#Ord).

### `sort` {#sort}

```oof,item
pub u0 mut.sort()
```

Sorts the elements in ascending order. The receiver must be mutable. Elements of every type can be sorted, also text:
`["bo", "Zoe", "ann"]` becomes `[Zoe, ann, bo]`, because upper-case letters come before lower-case ones.

The method is an insertion sort. It needs no additional memory and keeps the order of equal elements, but its running
time grows with the square of the length, so it is meant for short or almost sorted slices.

### `is_sorted` {#is_sorted}

```oof,item
@pure pub u1 .is_sorted()
```

Whether the elements are in ascending order.

### `binary_search` {#binary_search}

```oof,item
@pure pub ?usize .binary_search(&T x)
```

The index of an element that equals `x`, or `none`, in a slice sorted in ascending order. The method halves the
searched part in every step, so it is much faster than `index_of` for long slices. If several elements are equal to `x`,
the index can be that of any of them. If the slice is not sorted, the method may miss the element.

### `min`, `max` {#min}

```oof,item
@pure pub ?T .min()
@pure pub ?T .max()
```

A copy of the smallest and of the largest element, `none` for an empty slice. The elements must be of a
[copy type](../../language-reference/book/ownership/copy-move.html) (`T: Ord + Copy`).

## Reversing

### `reverse` {#reverse}

```oof,item
pub u0 mut.reverse()
```

Reverses the order of the elements in place. The receiver must be mutable.
