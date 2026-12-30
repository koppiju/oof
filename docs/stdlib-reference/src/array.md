# std.array

Methods for arrays and slices: access that cannot panic, searching, sorting, copying and filling, methods that take a
[function](#functions), such as `map` and `filter`, and methods for [growing](#growable-arrays) an array.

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

The methods do not copy or move the elements, unless their description says so. Only the `try_` methods can fail. Of the
others, [`sum`](#sum) panics if the sum is too large. The methods that allocate memory panic if none is left: those that
return a new array (`to_array`, `map`, `filter`), those that grow one (`append`), `reduce` for the clone of an element
that owns memory, and `sort_by` for the keys.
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
@pure pub usize .count(&T x) ensure count <= this.len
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

The [methods with a key](#min_key) compare the elements by a value computed from them.

## Reversing

### `reverse` {#reverse}

```oof,item
pub u0 mut.reverse()
```

Reverses the order of the elements in place. The receiver must be mutable.

## Copying and filling

The elements must be of a [copy type](../../language-reference/book/ownership/copy-move.html), such as numbers.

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

These methods are loops over the elements. If the elements are plain data (numbers, `u1`, `char`, and structs, enums,
optionals and arrays of them), the compiler replaces the loop by one copy of the whole memory block (`memcpy`), or by a
loop that only writes the value (`memset` where all bytes are equal). It does the same for such loops in your own code:

```oof
use std.io

[u32] copied([]u32 from) { for x in from => x }

u0 add_all(&mut [u32] to, []u32 from) { for x in from { to.push(x) } }

u0 clear([]mut u32 a) { for i in 0..a.len { a[i] = 0 } }

u8 main() {
    mut a := copied([1, 2])
    add_all(&mut a, [3])
    clear(a[1..])
    io::println(f"{a}")
    0
}
```

```text
[1, 0, 0]
```

The loop may do nothing else in an iteration, and the compiler must have proven its checks. A build with debug information
(`-g`) keeps the loops, so that a debugger can step through them.

### `to_array` {#to_array}

```oof,item
pub [T] .to_array() ensure to_array.len == this.len
```

A new growable array with copies of the elements. For a text, the method is called [`copy`](str.md#copy).

### `copy_from` {#copy_from}

```oof,item
pub usize mut.copy_from([]T src) ensure copy_from <= this.len && copy_from <= src.len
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
pub usize mut.swap_with([]mut T other) ensure swap_with <= this.len && swap_with <= other.len
```

Exchanges the elements at the same positions of `this` and `other` and returns how many it exchanged. If the lengths
differ, the shorter one counts.

## Methods that take a function {#functions}

These methods call a function for the elements, usually a [lambda](../../language-reference/book/expr/lambdas.html):

```oof
use std.io

struct User([char] name, u32 age)

u8 main() {
    users := [User("Ann", 31), User("Bo", 17), User("Cleo", 45)]

    if some(u) = users.min(u => u.age) { io::println(f"{u.name} is the youngest") }
    if some(u) = users.find(u => u.age > 30) { io::println(f"{u.name} is over 30") }

    io::println(users.map(u => u.name.len))
    io::println(users.count(u => u.age >= 18))
    io::println(users.all(u => u.age >= 18))
    0
}
```

```text
Bo is the youngest
Ann is over 30
[3, 2, 4]
2
false
```

- The function gets a link to an element, so nothing is moved: `u.age` works directly, and for a number write `*x`, as in
  `xs.any(x => *x > 3)`.
- It is called once for each element at most, from the first to the last.
- The lambda may use the variables around it. It must not change the array it runs over: growing or replacing the array
  while the method still links to its elements stops the program with a panic.
- A [`@pure`](../../language-reference/book/items/capabilities.html) function may use the methods if the function it
  passes has no side effects.

### `any`, `all` {#any}

```oof,item
pub u1 .any(fn u1 (&T) pred)
pub u1 .all(fn u1 (&T) pred)
```

Whether `pred` holds for at least one element, or for every element. They stop as soon as the result is known. For an
empty slice, `any` is `false` and `all` is `true`.

### `find`, `position` {#find}

```oof,item
pub ?&T .find(fn u1 (&T) pred)
pub ?usize .position(fn u1 (&T) pred)
```

A link to the first element for which `pred` holds, or its index; `none` if there is no such element. If you already have
the element to search for, use [`index_of`](#index_of).

### `count` with a function {#count_pred}

```oof,item
pub usize .count(fn u1 (&T) pred) ensure count <= this.len
```

The number of elements for which `pred` holds: `words.count(w => w.len > 4)`. The other [`count`](#count) takes a link
to a value and counts the elements that equal it.

### `min`, `max` with a key {#min_key}

```oof,item
pub ?&T .min[K: Ord](fn K (&T) key)
pub ?&T .max[K: Ord](fn K (&T) key)
```

A link to the element with the smallest or the largest key, `none` for an empty slice. If several elements have that key,
it is the first of them.

The result is the **element**, not the key. To get the key, read it from the element with `?.`:

```oof
use std.io

u8 main() {
    [[char]] ls := ["flower", "flow", "flight"]
    if some(word) = ls.min((e) => e.len) { io::println(word) }
    if some(n) = ls.min((e) => e.len)?.len { io::println(n) }
    0
}
```

```text
flow
4
```

The key can be of any type that implements [`Ord`](cmp.md#Ord). To compare by text, return a slice of it:
`users.max(u => u.name[..])`.

### `sum` {#sum}

```oof,item
pub T .sum()
pub K .sum[K: num](fn K (&T) key)
```

The sum of the elements, or of the results of `key` for all elements; 0 for an empty slice. The elements or keys must be
[numbers](num.md).

The sum has the same type as what is added. If an integer sum does not fit, the program panics, as with `+`, and the
[instrumentation report](../../language-reference/book/hbc/report.html) lists the check. There is no check if the compiler
[knows that every sum in the program fits](../../language-reference/book/hbc/report.html#arithmetic-checks), as for
`[1, 2, 3].sum()`. To exclude an overflow in practice, add in a wider type:

```oof
use std.io

u8 main() {
    bytes := [200u8, 100, 50]
    io::println(bytes.sum(b => *b as u64))
    0
}
```

```text
350
```

Or call one of the following methods, which never panic.

### `try_sum`, `wrapping_sum`, `saturating_sum` {#try_sum}

```oof,item
@pure pub ?T .try_sum()
@pure pub T .wrapping_sum()
@pure pub T .saturating_sum()
```

The sum of integers, for sums that may not fit into the type of the elements. The elements are added one after the other,
starting with 0. When a sum does not fit,

- `try_sum` returns `none`, even if a later element would bring the sum back into the range of the type,
- `wrapping_sum` continues at the other end of the range, like [`wrapping_add`](num.md#int-wrapping_add),
- `saturating_sum` stops at the largest or smallest value, like [`saturating_add`](num.md#int-saturating_add), and
  continues from there with the next element. With positive and negative elements, the result therefore depends on their
  order.

```oof
use std.io

u8 main() {
    bytes := [200u8, 100]
    io::println(bytes.try_sum() == none)
    io::println(bytes.wrapping_sum())
    io::println(bytes.saturating_sum())
    io::println([100i8, 100, -100].saturating_sum())
    io::println([100i8, -100, 100].saturating_sum())
    0
}
```

```text
true
44
255
27
100
```

### `fold`, `reduce` {#fold}

```oof,item
pub B .fold[B](B init, fn B (B, &T) f)
pub ?T .reduce(fn T (T, &T) f)
```

Combine all elements into one value. `f` gets the value so far and a link to the next element, and returns the new
value. `fold` starts with `init`, which can be of any type. `reduce` starts with a clone of the first element, and its
result is `none` for an empty slice.

```oof
use std.io

u8 main() {
    xs := [2u64, 3, 7]
    io::println(xs.fold(1u64, (acc, x) => acc * *x))
    io::println(xs.reduce((acc, x) => acc.max(*x)) else 0)
    0
}
```

```text
42
7
```

### `map` {#map}

```oof,item
pub [U] .map[U](fn U (&T) f) ensure map.len == this.len
```

A new growable array with the result of `f` for every element: it has as many elements as the slice.

### `filter` {#filter}

```oof,item
pub [T] .filter(fn u1 (&T) pred) ensure filter.len <= this.len
```

A new growable array with clones of the elements for which `pred` holds: `xs.filter(x => *x > 0)`. The elements must
implement [`Clone`](../../language-reference/book/items/traits.html#clone). The original array stays as it is.

### `sort_by` {#sort_by}

```oof,item
pub u0 mut.sort_by[K: Ord](fn K (&T) key)
```

Sorts the elements in ascending order of their keys: `users.sort_by(u => u.age)`. The receiver must be mutable. Elements
with equal keys keep their order. To sort by text, return a slice of it: `users.sort_by(u => u.name[..])`.

`key` is called once per element, before any element moves. The method needs memory for the keys and the new order. As
with [`sort`](#sort), the running time grows with the square of the length.

### `keep` {#keep}

```oof,item
pub u0 mut.keep(fn u1 (&T) pred)
```

Keeps the elements for which `pred` holds, in their order, and destroys the others: `xs.keep(x => *x > 0)`. It changes the
array itself, while [`filter`](#filter) makes a new one. Only growable arrays have this method.

## Growable arrays {#growable-arrays}

A growable array keeps its elements in one block of memory. When the block is full, growing the array moves the elements
to a larger one, so there must be no link to an element at that time. The compiler proves this or inserts a check, see
[address stability](../../language-reference/book/hbc/address-stability.html).

`push` and `append` panic if no memory is left. The `try_` methods return the error [`HeapErr::OutOfMemory`](mem.md#HeapErr) instead, and
the array stays as it was.

### `append`, `try_append` {#append}

```oof,item
pub u0 mut.append([]T items)
pub u0 mut.try_append([]T items) !HeapErr
```

Adds copies of all elements of `items` at the end. The elements must be of a copy type.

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

### `drain` {#drain}

```oof,item
pub u0 drain(Self self, fn u0 (T) consumer)
```

Consumes the array and passes every element to `consumer`, in order. This is a way to end an array of
[linear values](../../language-reference/book/ownership/lifecycle.html#arrays-of-linear-elements), which are never
destroyed implicitly.

```oof
use std.io
use std.thread

u8 main() {
    futures := new [thread::spawn { 1u32 }, thread::spawn { 2u32 }]
    futures->drain((f) => io::println(f->join()))
    0
}
```

```text
1
2
```

The consumer handles its errors itself. To stop early, use `while some(x) = v.pop() { .. }`, which leaves the other elements
in the array.

### `free` {#free}

```oof,item
pub u0 free(Self self: self.len == 0)
```

Ends an array that is empty. Where the compiler cannot prove that it is empty, the program checks it and panics otherwise.
