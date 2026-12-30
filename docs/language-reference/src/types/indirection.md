# Owners, links and raw pointers

A pointer refers to a value that is stored somewhere else. oof has three kinds. They differ in who is responsible for
the value, and in what the language guarantees.

```oof
use std.io

struct Point(i32 x, i32 y)

// a link: works with the point of somebody else
u0 move_right(&mut Point p) { p.x += 1 }

u8 main() {
    // an owner: responsible for a point on the heap
    *mut Point owner = new Point(1, 2)
    &Point link = owner                        // a link to the same point
    move_right(owner)
    io::println(f"{link.x}")
    0
}                                       // the owner goes away, and the point with it
```

```text
2
```

| Type | Name | Responsible for its target | Can be copied | Always valid |
|---|---|---|---|---|
| `*T`, `*mut T` | owner | yes | no, it moves | yes |
| `&T`, `&mut T` | link | no | yes | yes |
| `#T`, `#mut T` | raw pointer | no | yes | no: only for `unsafe` code |
| `#own T` | owning raw pointer | yes, but unchecked | no, it moves | no: only for `unsafe` code |

Without `mut`, the target can only be read through the pointer; with `mut`, it can be written too. For sequences of
elements there are [slices and growable arrays](arrays.md).

A field or a method of the target is reached with a dot, as if the pointer were the value itself: `p.x` is short for
`(*p).x`. This holds for owners and links, but not for raw pointers.

## Owners

`new e` allocates memory on the heap, stores the value of `e` there and gives its owner. Each heap object has exactly
one owner. The object is destroyed and its memory freed when the owner is destroyed: at the end of the block that
declares it, when it is overwritten, or together with the object it is stored in.

Assigning or passing an owner *moves* it: the new place is now responsible, and the old one cannot be used any more. The
object itself stays where it is.

```oof,error
struct Point(i32 x, i32 y)

u8 main() {
    // `*mut Point`: `new` creates an object that can be changed
    p := new Point(1, 2)
    p.x = 3
    *Point q = p               // moves; through `q`, the point can only be read
    q.x = 4                    // error: `q` is a read-only owner
    q.x as u8
}
```

Whether the object can be changed is a different question from whether the variable can take another owner. `mut` in
front of the type is about the variable, `mut` after the `*` about the object:

| Declaration | `v = new ..` | `v.x = ..` |
|---|---|---|
| `*T v` | no | no |
| `mut *T v` | yes | no |
| `*mut T v` | no | yes |
| `mut *mut T v` | yes | yes |

An object can own others through its fields, but it can never own itself, directly or through others. See
[The ownership forest](../hbc/ownership-forest.md). Objects that tasks share have owners of the types `*sync T` and
`*mut sync T` ([Shared variables](../concurrency.md#shared-variables)).

### Frozen values

A `*mut T` converts to a `*T`, but nothing converts back: the object is *frozen* and stays read-only until it is
destroyed. This includes everything that is reached through it, whatever the types of its fields say:

```oof,error
struct Node(i32 value, ?*mut Node next)

u8 main() {
    *Node list = new Node(1, some(new Node(2, none)))
    // error: the second node is reached through the read-only owner `list`
    list.next?!.value = 3
    0
}
```

What is reached through a link `&T`, a slice `[]T` or a [global variable](../items/globals.md#rules) that is neither
`@tls` nor `sync` is read-only in the same way. So a `&mut` link that is stored in
such a value can only be used for reading:

```oof,error
@copy
struct Cursor(&mut i32 position)

pub i32 peek(&Cursor c) {
    *c.position = 0              // error: `c` only reads, and so does the link in it
    *c.position                  // reading is fine
}
```

A copy would be a way around this, so a value that stores `&mut` links cannot be copied out of a frozen place, wherever the
copy is made: in an assignment, as an argument, as an element of another value or by a `for` loop. Link to the value
instead:

```oof,error
@copy
struct Cursor(&mut i32 position)

u0 reset([]Cursor cs) {
    for c in cs { *c.position = 0 }      // error: `c` would be a copy that can write
}
```

```oof
@copy
struct Cursor(&mut i32 position)

i32 total([]Cursor cs) {
    mut sum := 0
    for &c in cs { sum += *c.position }  // `c` is a link and only reads
    sum
}
```

A `&mut` link on its own is read as `&` when it is copied: in `for l in ls` over a `[]&mut i32`, `l` is a `&i32`.

Two things can be written in spite of this: [`sync` storage](../concurrency.md#shared-variables) in a `lock` block,
and the targets of `#mut` raw pointers in `unsafe` code.

**Taking a frozen object apart.** The owner of a frozen object may move its parts out, but they stay frozen: a field
of type `*mut U` gives a `*U`.

```oof
# use std.io
struct Node(i32 value, ?*mut Node next)

# u8 main() {
*Node list = new Node(1, some(new Node(2, none)))
rest := list.next                  // the type of `rest` is `?*Node`
io::println(f"{rest?!.value}")
#     0
# }
```

- A struct that contains a `*mut U` or a `&mut U` cannot be moved or copied out as a whole, since its type would still
  promise write access. Move its parts out one by one, or link to it.
- Nothing can be moved out of a frozen value that is reached through a link, because that would change the value.

## Links

A link refers to a value without being responsible for it. `&a` makes a link that reads, `&mut a` one that also
writes. For `&mut a`, the variable `a` must be `mut`.

```oof
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut a := Point(1, 2)
&Point r = &a
&mut Point w = &mut a
w.x = 10
io::println(f"{r.x}")          // sees the change
#     0
# }
```

```text
10
```

Links can be used wherever values are used: in variables, fields, arrays and heap objects, as arguments and as
results. Any number of links may point to the same value at the same time, also several `&mut` links, and links may
form circles. A `&mut T` converts to a `&T`, and an owner converts to a link to its object.

**A link is always valid.** While it is in use, the value it points to is neither destroyed nor moved. A link does not
keep the value alive, though. If a program would destroy a value that a link still points to, this is a compile error.
Where the compiler cannot decide it, the program checks it and panics *before* the value is destroyed:

```oof,error
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut p := new Point(1, 2)
&Point r = p
p = new Point(3, 4)         // error: destroys the first point, and `r` is used below
io::println(f"{r.x} {p.x}")
#     0
# }
```

How this works, and how to find the checks that remain, is the topic of
[Memory safety: hybrid borrow checking](../hbc/index.md).

`mut` in front of a link type is about the variable: `mut &Point r` can be made to point to another point, but cannot
change the point. `&mut Point r` can change the point, but always points to the same one.

## Raw pointers

A raw pointer `#T` is just an address. Nothing guarantees that a value is stored there, so reading or writing through
it is only possible in [`unsafe` code](../unsafe.md). Raw pointers are for working with C and for building data
structures that manage their own memory.

```oof
# use std.io
u0 fill(#mut u32 p, usize n) {
    for i in 0..n { unsafe *p[i] = 7 }    // `p[i]` is the address of the element `i`
}

u32 first(#u32 p) { unsafe *p }

# u8 main() {
mut [u32; 4] numbers = [0; 4]
#mut u32 p = &mut numbers as #mut u32        // from a link, with `as`
fill(p, 4)
io::println(f"{first(p)}")                   // a `#mut u32` is accepted as a `#u32`
#     0
# }
```

```text
7
```

Making and copying a raw pointer and computing with it is safe. A pointer converts by itself to a weaker one, from
`#own T` to `#mut T` and to `#T`. The other direction needs an `as`.

### Owning raw pointers

An owning raw pointer `#own T` is responsible for the memory it points to, such as a block from C's `malloc`. The
compiler does not check the memory, but it makes sure that nobody forgets to free it. Every `#own T` must be used up
exactly once (it is [linear](../ownership/lifecycle.md#destructors)):

- pass it to a function, such as `free`, return it, or store it,
- or give it up with `ignore(p)`, which leaks the memory on purpose.

```oof,error
extern "C" {
    #own u8 malloc(usize bytes)
    u0 free(#own u8 p)
}

u8 main() {
    good := unsafe malloc(16)
    unsafe free(good)
    lost := unsafe malloc(16)      // error: `lost` is never freed
    0
}
```

Everything else does not use the pointer up: computing with it (`p + 1`, `p[i]`), comparing it, reading or writing its
target, and converting it to a plain pointer. These work with a copy of the address.

| From | To | How |
|---|---|---|
| `#own T` | `#mut T`, `#T` | by itself; the owning pointer stays responsible |
| `#own T` | `#own K` | `as`; uses the pointer up |
| `#T`, `#mut T`, `usize` | `#own K` | `as` in `unsafe` code: you state that nothing else is responsible for the memory |

A type with a field `#own T` needs a [destructor](../ownership/lifecycle.md#destructors) that frees the memory, or is
linear itself. With the functions of [`sal.heap`](../../../stdlib-reference/book/sal.html), which allocate room for a
number of elements, a simple growable array looks like this:

```oof
use std.io
use std.mem
use sal.heap

pub struct Vector[T](#own T buf, usize cap, usize len)

impl Vector[T] {
    pub Self empty() { Vector(unsafe heap::alloc[T](8)!!, 8, 0) }

    pub u0 mut.push(T elem) {
        if this.len == this.cap {
            this.cap = this.cap * 2
            // resizes the block in the field
            unsafe heap::realloc(&mut this.buf, this.cap)!!
        }
        unsafe mem::put(this.buf + this.len, elem)
        this.len += 1
    }

    @implicit
    pub u0 drop(Self self) {
        buf, _, len := self                // takes the value apart
        unsafe mem::destroy_all(buf, len)
        unsafe heap::dealloc(buf)
    }
}

u8 main() {
    mut v := Vector::empty[u32]()
    for i in 0u32..20 { v.push(i) }
    io::println(f"{v.len} {v.cap}")
    0
}
```

```text
20 32
```

The destructor destroys the elements before it frees the block. `mem::destroy_all` does nothing for a type that needs no
destruction, such as `u32`, so the vector works with every type of element. See
[values in raw memory](../unsafe.md#values-in-raw-memory).
