# Arrays and slices

oof has three types for a sequence of elements of the same type:

| Type | Name | The elements are stored | Length |
|---|---|---|---|
| `[T; N]` | array | in the variable itself | fixed: `N` |
| `[T]` | growable array | on the heap | changes when elements are added or removed |
| `[]T` | slice | elsewhere: a slice is a view of a part of a sequence | fixed when the slice is made |

```oof
use std.io

u32 total([]u32 numbers) {            // takes any part of any sequence
    mut sum := 0u32
    for n in numbers { sum += n }
    sum
}

u8 main() {
    [u32; 4] week = [3, 1, 4, 1]      // an array
    mut [u32] log = [5, 9]            // a growable array
    log.push(2)

    io::println(f"{total(week)} {total(log)} {total(week[1..3])}")
    io::println(f"{week.len} {log.len} {log[0]}")
    0
}
```

```text
9 16 5
4 3 5
```

All three have the field `len`, the number of elements, of type `usize`. The library adds methods for searching, sorting
and more; see [std.array](../../../stdlib-reference/book/array.html).

## Arrays

`[T; N]` holds exactly `N` elements. `N` is known at compile time: a number, a constant, or an expression of them. An
array of arrays is a table: `[[f32; 4]; 4]`.

`[x; N]` repeats a value:

```oof
# use std.io
@impl(Clone)
struct Name([char] text)

# u8 main() {
[u32; 3] a = [1, 2, 3]
[u8; 64] zeros = [0; 64]
guests := [Name("anonymous"); 3]           // three names of their own
#     io::println(f"{a} {zeros.len} {guests[2].text}")
#     0
# }
```

`x` is evaluated once and then copied. A value of a move type is cloned, so its type must implement
[`Clone`](../items/traits.md#clone).

An array of length 0 stores nothing and cannot be the type of a variable, parameter or field. Use a growable array or
a slice for a sequence that may be empty.

A value occupies at most 2^60 - 1 bytes (1152921504606846975), so that its size in bits fits a signed 64-bit integer.
A type that needs more, e.g. `[u64; 2305843009213693952]`, is an error ("type is too large"), also as a field or as
the target of a link.

## Indexing

`a[i]` is the element at position `i`, counted from 0. The index has the type `usize`. An element can be read, assigned
and linked to (`&a[i]`, `&mut a[i]`).

An index outside of the sequence is an error at compile time if the compiler sees it, and a panic otherwise:

```oof,panic
# use std.io
# u8 main() {
scores := new [10, 20]
for i in 0..3 {
    io::println(f"{scores[i]}")       // panics for the index 2
}
#     0
# }
```

```text
10
20
```

The program does not check an index that the compiler can prove to be inside: that of a loop `for i in 0..a.len`, or
one that was compared with the length before.

```oof,static
u0 copy_into(&mut [i32] a, []i32 b) {
    for i in 0..a.len {
        if i < b.len { a[i] = b[i] }          // no check for either index
    }
}

u8 main() {
    mut a := new [0, 0, 0]
    copy_into(&mut a, [1, 2])
    if a == [1, 2, 0] { 0 } else { 1 }
}
```

The remaining checks are listed in the [instrumentation report](../hbc/report.md) (*bounds checks* `B`).

A type of your own can be indexed if it implements [`Index`](../items/traits.md#indexing-traits). For raw pointers,
`p[i]` is an address and not an element ([Arithmetic operators](../expr/operators.md#arithmetic-operators)).

## Slices

A slice `[]T` refers to consecutive elements that are stored in another sequence. It consists of a link to the first
element and a length. A slice is made by indexing with a *range*:

| Range | Elements |
|---|---|
| `a[..]` | all |
| `a[lo..]` | from `lo` to the end |
| `a[..hi]` | from the start up to `hi`, without `hi` |
| `a[lo..hi]` | from `lo` up to `hi`, without `hi` |
| `a[lo..=hi]` | from `lo` up to `hi`, with `hi` |

`[]mut T` is a slice whose elements can be written:

```oof
# use std.io
# u8 main() {
mut [u32; 5] a = [1, 2, 3, 4, 5]
[]u32 middle = a[1..4]      // 2, 3, 4
rest := middle[1..]         // 3, 4: a slice of a slice
[]mut u32 front = a[..2]    // a mutable slice, since the variable is declared as one
front[0] = 7
io::println(f"{a[0]} {middle} {rest}")
#     0
# }
```

```text
7 [2, 3, 4] [3, 4]
```

A range index gives a `[]mut T` where one is expected and the sequence can be written, and a `[]T` otherwise. A
`[]mut T` converts to a `[]T`. A range that reaches outside of the sequence, or whose start is after its end, panics.
As for single elements, this check is left out where the compiler can prove the range.

**Whole sequences.** An array or a growable array converts to a `[]T` of all its elements, as in `total(week)` above.
If the elements may be changed, the call has to say so: `clear(&mut week)`. See [Whole arrays as
slices](conversions.md#whole-arrays-as-slices).

**Slices are links.** While a slice exists, the elements it refers to are neither freed nor moved, as for a link `&T`
([Links](indirection.md#links)). A slice is not made with `&`: `&a[1..3]` is an error.

`&[T]` is not a slice but a link to a growable array.

## Growable arrays

A growable array `[T]` owns a block of memory on the heap that grows when elements are added.

```oof
# use std.io
# u8 main() {
mut names := new [[char]]     // empty; the element type is `[char]`, a growable text
names.push("Ada")
names.push("Alan")
names.push("Grace")
last := names.pop()            // removes the last element: `some("Grace")`
first := names.swap_remove(0)  // removes the first one, and moves the last one there
io::println(f"{last} {first} {names}")
#     0
# }
```

```text
some(Grace) some(Ada) [Alan]
```

Ways to create one:

| Form | Creates |
|---|---|
| `new [T]` | an empty growable array of a type `T` |
| `new [a, b, c]` | one with these elements |
| `new [x; N]` | one with `N` copies of `x`; `N` is known at compile time |
| `for _ in 0..n => x` | one with `n` elements, for any `n` ([Collecting loops](../expr/control-flow.md#collecting-loops)) |
| `[u8] v = [1, 2]` | from an array, where a growable array is expected ([Conversions](conversions.md#growable-arrays)) |

The basic methods:

| Method | Effect |
|---|---|
| `v.push(x)` | adds `x` at the end |
| `v.pop()` | removes the last element and gives it back; `none` if there is none |
| `v.swap_remove(i)` | removes the element at `i` and puts the last element in its place; `none` if `i` is not below `v.len` |

`swap_remove` takes the same time for every length, but changes the order. More methods are described under
[std.array](../../../stdlib-reference/book/array.html).

**Growing moves the elements.** When the block is full, `push` allocates a larger one and moves the elements there. A
link or slice to an element would then point to freed memory. So while such a link is in use, a `push` is a compile
error, or a panic if the compiler cannot decide it:

```oof,error
# use std.io
# u8 main() {
mut v := new [1, 2]
first := &v[0]
v.push(3)             // error: this may move the elements, and `first` is used below
io::println(f"{*first}")
#     0
# }
```

See [Address stability](../hbc/address-stability.md).

**When memory runs out,** `push` panics. The methods `try_push`, `try_reserve` and `try_append` of
[std.array](../../../stdlib-reference/book/array.html) report the error `HeapErr::OutOfMemory` instead and leave the array
as it was. In a function marked [`@nopanic`](../items/capabilities.md), arrays can only grow in this way:

```oof
use std.mem::{ HeapErr }

@nopanic
pub [u8] doubled([]u8 bytes) !HeapErr {
    mut out := new [u8]
    out.try_reserve(bytes.len +| bytes.len)!      // room for all elements at once
    for b in bytes {
        out.try_push(b)!
        out.try_push(b)!
    }
    out
}
```

## The empty list

`[]` is an empty sequence. It has no elements that could tell their type, so it takes the type that is expected. For a
growable array, `new []` means the same:

```oof
use std.io
use std.collections::{ Map }

usize count([]u32 list) { list.len }

u8 main() {
    [u8] bytes = []                      // an empty growable array
    []u8 none_of_them = []               // an empty slice
    mut groups := Map[u32, [u32]]()
    discard groups.insert(1, [10, 20])
    io::println(f"{bytes.len} {none_of_them.len} {count([])}")
    io::println(f"{count(groups.get(&1) else [])} {count(groups.get(&2) else [])}")
    0
}
```

```text
0 0 0
2 0
```

| Expected type | `[]` is |
|---|---|
| `[T]` | a new growable array; nothing is allocated until an element is added |
| `[]T`, `[]mut T` | a slice of no elements |
| `&[T]` | a link to an empty growable array that exists as long as the program |
| `&mut [T]`, `&[]T` | a link to a new empty value in a [temporary](../expr/index.md#places-and-values) |

An empty slice and an empty `&[T]` point to nothing that could go away, so a function may return them. Without an
expected type, `x := []` is an error that asks for the element type.

## Collection literals

The collections of the library, such as sets and maps, are written like arrays:

```oof
use std.io
use std.collections::{ Map, Set }

u8 main() {
    Set primes = [2, 3, 5, 7]                       // a `Set[i32]`
    Map names = [(1, "one"), (2, "two")]            // a `Map[i32, [char]]`
    Map[u32, [[char]]] groups = [(0, ["a", "b"]), (1, [])]
    Set[u8] empty = []
    io::println(f"{primes.len()} {names.len()} {groups.len()} {empty.len()}")
    0
}
```

```text
4 2 2 0
```

This works wherever the collection type is expected: in declarations, arguments, results and fields. A `for` loop that
collects values can be used in the same way: `Set[u32] squares = for x in xs { x * x }`
([Collecting loops](../expr/control-flow.md#collecting-loops)).

- **Type arguments.** The declaration of a local variable may leave them out, as in `Set primes`. They are then taken
  from the elements, where text counts as `[char]` and numbers as `i32`. An empty literal needs them.
- **Maps** take pairs `(key, value)`. If a key occurs twice, the last entry counts; the compiler warns if both are
  constants.
- **Only literals** convert. An array variable `a` does not become a set by itself; write `Set[u8](a)`.
- **Cost.** The literal allocates memory, so it is an error in a [`@noalloc`](../items/capabilities.md) function.

Types of your own can take literals too. All they need is an
[implicit constructor](conversions.md#implicit-constructors) with one growable array as its parameter.
