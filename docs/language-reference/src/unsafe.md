# Unsafe code and FFI

oof guarantees memory safety: every link is valid when it is used, every object has one owner, and every access stays
within bounds. The compiler proves this or adds a check to the program (see [Memory safety](hbc/index.md)).

A few operations can be neither proven nor checked, such as calling a function written in C or using a plain memory
address. They are allowed only in code that is marked `unsafe`. There, *you* are responsible for what the compiler
cannot see:

```oof
extern "C" {
    i32 puts(#char s)                           // a function of the C library
}

u8 main() {
    discard unsafe puts("hello from C" as #char)
    0
}
```

```text
hello from C
```

Most programs need no unsafe code: the [standard library](../../stdlib-reference/book/introduction.html) wraps it. This
page is for those who write such wrappers. It lists what is allowed, and the rules that unsafe code must keep.

## Unsafe contexts

```ebnf
unsafe_block = "unsafe" block ;
unsafe_expr  = "unsafe" expression ;        (* extends to the end of the expression, see Operators *)
```

An unsafe context is

- the block of an `unsafe { ... }` expression, including everything nested in it except lambda bodies,
- the operand of the prefix operator `unsafe e`.

`unsafe { }` is a block-like expression; its value is the value of the block. `unsafe e` has the type and value of
`e`. The operand extends as far to the right as possible, like the operand of `return`: in
`unsafe f() + g()` both calls are in the unsafe context, and `unsafe *addr = value` is `unsafe { *addr = value }`.
`x := unsafe malloc(n)` covers the call only, since the declaration is not an expression.

The body of a function declared `unsafe` is *not* automatically an unsafe context; unsafe operations in it must be
wrapped as well. `unsafe` on a function declaration states that *callers* must uphold conditions that the compiler
cannot check (documented by the function); see [Functions](items/functions.md).

```oof,error
unsafe u8 read_byte(#u8 p) {
    unsafe *p                   // the operation itself still needs an unsafe context
}

u8 main() {
    x := 7u8
    p := &x as #u8
    b := unsafe read_byte(p)
    c := read_byte(p)  // error: call of an unsafe function outside an unsafe context
    b - c
}
```

## Unsafe operations

The following operations require an unsafe context:

1. dereferencing a raw pointer: `*p` for `p` of type `#T` or `#mut T`, as a read, a write, or as the base of a field
   access or index (`(*p).x`, `(*p)[i]`, `*p[i]`); raw pointers are never dereferenced automatically (`p[i]` alone
   is the address `p + i`),
2. calling a function declared `unsafe`, including every function declared in an `extern` block,
3. calling through a function pointer of type `unsafe fn R (…)`,
4. calling standard library functions that are declared `unsafe` (for example those creating owners from raw
   pointers or reading uninitialized memory).

All other operations are safe, including creating raw pointers (`&x as #T`, `&mut x as #mut T`), converting them
to and from `usize` and to other raw pointer types (`p as #mut u8`), comparing them and computing
addresses with `p + n` (see [Operators](expr/operators.md)).

An unsafe context does not switch off any check: bounds checks, overflow checks and the checks inserted for
hybrid borrow checking are performed as everywhere else. Every unsafe context is listed in the
[instrumentation report](hbc/report.md), so that the places where safety depends on the programmer can be found.

## Raw pointers

A raw pointer `#T` / `#mut T` is an address without any guarantee (see
[Owners, links and raw pointers](types/indirection.md#raw-pointers)). It may be null, dangling, misaligned or point to
something that is not a `T`. It does not participate in hybrid borrow checking: a raw pointer neither protects its
target from destruction nor is it invalidated when its target is destroyed or relocated.

`*p` is a place of type `T`. Reading it, writing it and creating a link from it (`&*p`, `&mut *p`) are the ways in which
raw pointers interact with safe code.

A raw pointer made from a shared link may be written through (`&c.x as #usize as #mut usize`): that is how std's
`Atomic` stores into a value all threads reach by shared links. The target must be writable storage: not an immutable
global and not a string literal, which may lie in read-only memory. Making a raw pointer of a shared link *exposes*
it: casting a shared link or slice to a raw pointer, taking a raw address of a place reached through one, or making a
raw pointer to storage that holds one. Handing such a `#T` pointer to foreign code is an exposure too, whatever the
types of the call: foreign code may keep the pointer, or store it where the program reads it back writable, by
means no type shows (an out-parameter of any type, an address passed as an integer, a slot it was told about in an
earlier call).

What foreign code may do with a pointer it is given as `#T`: it must never write through it. It may keep it and
hand it back by any means; the exposure accounts for that. The one exception is the foreign functions of std's
runtime and SAL ports declared `@readonly`, through which std prints, parses and sends text: they only read
through the pointer, during the call, and neither keep it nor make it reachable for writing by oof code, so
passing a `#T` to them or to an intrinsic (possibly after casts to other `#T` pointers, and if they return no raw
pointer) is no exposure, as long as the storage it points to holds no pointer (no link, slice, raw pointer, owner,
growable array, function or future), at the origin and after every cast. Reading storage that holds one would hand
back an address as an integer (`volatile::read(&l as #&u8 as #usize)` returns the bits of the link `l`), and
`addr as #mut T` makes a writable pointer of it; such a pointer is an exposure whatever it is passed to.
`@readonly` is a contract between the compiler and its own library, not a safety annotation: programs
cannot use it (`@readonly` outside the `extern` blocks of the library is an error).

Once a program exposes a shared link anywhere, the compiler assumes that the targets of shared links may change:
in a function that exposes one, may hold a raw pointer (a variable, or a global it uses, holds or
reaches one), calls foreign code or a function pointer, or calls, starts as a task or destroys values with such a
function, a variable a shared link is taken of counts as changeable by the calls its links reach, like one a `mut`
link is taken of; a call given a shared link may write its target if it runs such a function; and a link taken of a
global may write it. Facts about
these places (preconditions, integer ranges, recursion bounds, the freshness of new objects, the emptiness of linear
globals) do not carry across such calls. Programs without an exposure keep them.

The memory behind a raw pointer is often uninitialized (fresh from `malloc`, the free capacity of a
buffer), so the compiler cannot know whether `*p` holds a value. Therefore:

- **an assignment through a raw pointer does not destroy the old value**: `*p = v` (also `(*p).x = v`) only writes
  `v`; for a place reached through a link or an owner, an assignment destroys the old value first, as everywhere;
- **a value can be moved out** of `*p` (`old := *p`, for `p` of type `#mut T` or `#own T`): afterwards the memory
  counts as uninitialized again, and the program must not read it before it is written. Moving out is how an
  initialized old value is destroyed: `old` destroys it at the end of its scope. An optional behind a raw pointer is not
  set to `none` when its value, or a part of it (`a := (*p)?!.first`), moves out: it still looks full.

Links stored through a raw pointer are counted like all others, and what is not destroyed keeps its counts: writing a
value that holds links to `*p` counts them, and neither overwriting the value nor `heap::dealloc` gives the counts back.
End the value with `mem::destroy` or `mem::take` ([below](#values-in-raw-memory)); otherwise the linked objects count as
linked for good, and the lifetime check stops the program when it destroys one. This also holds for `@copy` values:
`old := *p` only copies them.

```oof
use std.io
use sal.heap

struct Noisy(u32 id)

impl Noisy {
    @implicit pub u0 drop(Self self) { io::println(f"drop {self.id}") }
}

u8 main() {
    #own Noisy slot = unsafe heap::alloc[Noisy](1)!!
    unsafe *slot = Noisy(1)          // nothing destroyed: the block is uninitialized
    {
        // moves the value out; `_old` destroys it at the end of the block
        _old := unsafe *slot
        unsafe *slot = Noisy(2)
    }
    last := unsafe *slot
    unsafe heap::dealloc(slot)
    io::println(f"last: {last.id}")
    0
}
```

```text
drop 1
last: 2
drop 2
```

The typed heap of the library, `sal.heap`, computes the size of the block itself and fails instead of handing out a
block that is too small: `unsafe heap::alloc[Noisy](1)!!` has room for exactly one value, and
`unsafe heap::dealloc(slot)` gives it back (see the
[standard library reference](../../stdlib-reference/book/sal.html)). With `malloc` of the C library, compute the size
with [`sizeof`](expr/operators.md#typeof-and-sizeof): `sizeof(Noisy)` is the size of the C type emitted for `Noisy`.

Overwriting an initialized value of a type with a destructor without moving it out first leaks the old value (its
destructor never runs).

### Values in raw memory

A container that manages its own block of memory uses four functions of [`std.mem`](../../stdlib-reference/book/mem.html)
for the values in it. All are `unsafe` and take a `#mut T`:

| Function | What it does | The memory before | and after |
|---|---|---|---|
| `mem::put(p, value)` | stores a value, destroys nothing | uninitialized | holds the value |
| `mem::take(p)` | moves the value out and returns it | holds a value | uninitialized |
| `mem::destroy(p)` | destroys the value; nothing happens for types like `u32` | holds a value | uninitialized |
| `mem::destroy_all(p, count)` | destroys `count` values from `p` on together | holds `count` values | uninitialized |

```oof
use sal.heap
use std.io
use std.mem

struct Guest(u32 id)
impl Guest { @implicit pub u0 drop(Self self) { io::println(f"guest {self.id} leaves") } }

u8 main() {
    room := unsafe heap::alloc[Guest](3)!!
    for i in 0..3usize { unsafe mem::put(room + i, Guest(i as u32 + 1)) }
    {
        last := unsafe mem::take(room + 2)
        io::println(f"guest {last.id} goes first")
    }
    unsafe mem::destroy_all(room as #mut Guest, 2)
    unsafe heap::dealloc(room)
    0
}
```

```text
guest 3 goes first
guest 3 leaves
guest 1 leaves
guest 2 leaves
```

The functions work for every type, so a generic container needs only one version of its code. The
[standard library reference](../../stdlib-reference/book/mem.html#put) shows a complete `Vector[T]`.

**What you guarantee.** `p` points to memory in the state that the table shows, and nothing else destroys the value: not
the variable it came from, and not another call of `destroy` that is still running, for example because the destructor of
the value calls a method of the same container. Before `put` stores a value where another one was, no link may lead to the
old value, not even to a part of it: `put` checks nothing, and such a link would read the new value, for example the payload
of another variant.

**Destructors that reach the container.** The destructor of a value may have a link to the container and push into it. In a
`drop` that takes `self` apart (`data, len := self`) this cannot happen: the compiler rejects such links. A method like `clear`,
after which the container is used again, must move each value out before it is destroyed, since a `push` may otherwise write
into a place that is just being destroyed, or move the block:

```oof,item
u0 mut.clear() {
    while this.len > 0 {
        this.len -= 1
        discard unsafe mem::take(this.data + this.len)
    }
}
```

It is not enough to set `len` to 0 and then call `destroy_all`.

**What the compiler checks.** Links into a block of `sal.heap` are counted like links into an object of `new`. These
functions have a [lifetime check](hbc/lifetime.md), which panics if a link still exists:

| Function | Links that stop it |
|---|---|
| `mem::take(p)` | those to the value at `p` |
| `mem::destroy(p)` | those to the value at `p`, except from the value itself |
| `mem::destroy_all(p, count)` | those to one of the values, except from the values themselves |
| `heap::dealloc(p)` | those into the block, except from values in the block |
| `heap::realloc(&mut p, count)` | all links into the block, since its values move |

The compiler leaves a check out where it can prove that no such link exists, and `--report` lists the others.

Values that link to each other are destroyed together with `destroy_all`. `destroy` would stop at the first value if a later
one links to it.

`take` and `destroy` have a check only for types where a link to the old value could be wrong afterwards: types whose values
are destroyed, and types with payloads (enums with payloads, optionals). A link to a `u32` still reads a `u32` when another
one is stored in its place. `realloc` and `dealloc` have the check for every type.

**Arenas.** A program may allocate a block of `u8` and cast addresses in it to other types: `(mem + used) as #mut Point`. The
compiler sees the cast, and the checks before the block is freed or resized include links to a `Point`. As it does not know
which values are where in such a block, every link into the block stops `take`, `destroy` and `dealloc`, also a link from one
value in the arena to another one. Reset such links before the arena is freed, and do it through a link:

```oof,item
node := unsafe &mut *p
node.next = none
```

An assignment through the raw pointer, `(*p).next = none`, doesn't give the old link back, because the compiler cannot know
whether there was one: raw memory may be uninitialized. The link then counts forever, and `dealloc` panics.

Links into memory from elsewhere, such as C's `malloc`, are not counted. Blocks of `sal.heap` need the
[metadata table](hbc/runtime-checks.md#where-the-metadata-lives): with `--metadata=header`, their use is an error.

**Linear values.** A value of a [linear type](ownership/lifecycle.md#destructors) cannot be passed to `destroy`: move it out
with `take` and consume it. If the `drop` of a generic container frees its block and neither it nor a function that it calls
takes values out, the use of the container with a linear type is an error, since the values would be forgotten. The compiler
does not know which places of a block hold values, so it cannot find a value that is forgotten in any other way:
`heap::dealloc` of a block with values leaks them.

## Undefined behavior

A program whose execution performs one of the following has *undefined behavior*: the language makes no promise
about what it does, before or after that point. Undefined behavior can be caused only by code in unsafe contexts
(or by foreign code).

- dereferencing a raw pointer that is null, dangling, misaligned, or does not point into a single live object of
  type `T` (or into the elements of an array or buffer of `T`),
- writing through a raw pointer derived from an immutable owner `*T`, into an immutable global, or into the static
  storage of a string literal; writing through one derived from an immutable link `&T` is allowed only as described
  under [Raw pointers](#raw-pointers) (the compiler then assumes the target may change),
- writing, in foreign code, through a pointer it was given as `#T` (keeping it and handing it back is allowed: the
  pointer is exposed, see [Raw pointers](#raw-pointers)),
- reading a value that is not valid for its type: uninitialized memory; a `u1` other than 0 or 1; an enum
  discriminant that names no variant; a link, owner or function pointer that is null or does not point to a valid
  object of its type; a struct value that breaks the [conditions of its fields](conditions.md#conditions-on-struct-fields),
- violating one of the obligations below,
- a data race (see [Concurrency](concurrency.md)),
- calling a foreign function with a declaration that does not match its definition, or violating its documented
  preconditions.

Panics, integer overflow, failed bounds checks and failed hybrid borrow checks are *not* undefined behavior; they are
well-defined aborts (see [Runtime checks](hbc/runtime-checks.md)).

## Obligations towards hybrid borrow checking

Hybrid borrow checking keeps links valid by tracking, statically or at run time, which links point into which objects,
which accesses are in progress, and which object owns which (see [Overview](hbc/overview.md)). Raw pointers bypass
this tracking. Unsafe code must therefore maintain the following invariants:

1. **Lifetime.** An object must not be destroyed, freed or reused while a link into it exists. Unsafe code that frees
   memory or ends the life of an object by other means than the language's own destruction (for example through a C
   `free`) must ensure that no link points into it. See [Lifetime protection](hbc/lifetime.md).
2. **Links created from raw pointers.** `&*p` and `&mut *p` may be created only if `p` points to a live object of type
   `T` that was created by oof code (a local, a global, a heap object, an element of an array or buffer). The new link
   is then an ordinary link and is checked like every other one. A link to memory not created by oof (for example
   returned by a C library) is allowed, but the programmer must guarantee that this memory outlives the link and is
   not moved; no check can detect a violation.

   A raw pointer is a plain address, and so is a link: the runtime finds the storage root that contains an address
   in its table of metadata ([Runtime checks](hbc/runtime-checks.md#where-the-metadata-lives)). A link created from
   a raw pointer therefore counts against the root that contains its address, like a link created from a place. The
   address may have been computed (through `usize`, pointer arithmetic or C code). A link created from an address
   that lies in no root with metadata (memory of C, static data, an object none of whose links are counted) is not
   counted: the obligation above is then the programmer's alone. An address that pointer arithmetic moved into
   *another* object counts against that object (but see obligation 7 for using it).

   With `--metadata=header`, the root cannot be found from an address.
   Converting a link (or slice) to a raw pointer then *exposes* its target: the conversion records the target's
   address range together with its storage root, and a link created from a raw pointer counts against the exposed
   object that contains its address. An exposure ends with the storage of its root: when the object is destroyed,
   when a growable array relocates its elements, at the end of the function for a local. The report lists every
   exposure as link-count bookkeeping (`l`, "counts every link created from the raw pointer `p`"); it is removed
   like any other link count when no remaining check can observe the links, and when the pointer is only compared
   or only passed (directly, or through copies and tuples of pointers) to [`@noescape`](items/extern.md#noescape)
   foreign functions. A link created from an address
   that lies in no exposed object is not counted.

   The bits of a link, an owner or a growable array are an address too. Reading them as an integer with an intrinsic
   (`volatile::read(&l as #&T as #usize)`, `atomic::load`) counts as making a raw pointer of the link: the checks of its
   target stay. (With `--metadata=header` this exposes nothing, so a link made from the number is not counted.)
   A `@noescape` function that copies such bits to a place where the program can read them breaks the
   [promise of the attribute](items/extern.md#noescape): the checks may be missing, and nothing detects it.

   ```oof,panic
   struct Node(u32 value)
   struct Holder(?&Node link)

   u8 main() {
       mut n := new Node(7)
       h := new Holder(none)
       #Node p = &*n as #Node            // a plain address
       // counts against the object `*n`, which contains the address
       unsafe { h.link = some(&*p) }
       // the lifetime check fails: `h.link` still points into the old node
       n = new Node(8)
       if some(l) = h.link { l.value as u8 } else { n.value as u8 }
   }
   ```

   A link created from a pointer that a cast gave another target type (`p as #B` for a pointer to an `A`) breaks this
   obligation. As a safety net, the compiler follows such pointers through variables, memory, arithmetic, calls and
   integers and lets the links count against the storage they point into (*preview*). That includes a pointer that is
   written to the storage of a `usize`, by the program or behind a parameter `#mut #T` of a foreign function, and read
   from there as a number. It does **not** follow
   - an address read from the bytes of a link or pointer (`volatile::read(&mut l as #mut &T as #mut usize)`), even if
     it becomes a pointer to the same type again,
   - storage of foreign code (`malloc`, a memory map, an arena of a library) that is written as one type and read as
     another while links stored in it exist,
   - links and pointers copied byte by byte to storage of another type (`memcpy`),
   - an address that is stored or passed on in parts, such as bytes or two `u32`, or in storage of another type than a
     pointer or a 64-bit integer, such as `f64`,
   - an address that a `@noescape` function leaves where its [declaration](items/extern.md#noescape) shows no pointer,
   - an address put together from the results of comparisons of pointers.

   Two more cases are not covered, not even with `--hbc=full`:
   - a `&B` read from a field that was written as another type (a `&A`, an integer, a raw pointer): it was never
     counted as a `&B`, and a check through it may find no metadata,
   - an access through a `&mut B` in a program that holds views on values of type `A` only: whether an access is
     checked at all is decided by the types that views are held on, so it gets no check.

   An optimized build may then remove the check that would have failed, and the program uses freed memory. Convert a
   link with `&*l as #T` instead of reading its bytes, and give foreign storage one type for as long as links are in
   it.
3. **Accesses.** A write through a raw pointer must not take place while another access to the same object is in
   progress, in particular during a held view (`lock` block) of it, and a read must not take place during a conflicting
   write access. See [Links and views](hbc/links-views.md).
4. **Ownership.** Every object has at most one owner and the ownership graph is a forest
   (see [The ownership forest](hbc/ownership-forest.md)). Unsafe code must not duplicate an owner (for example by
   copying its bits through a raw pointer and using both copies), must not create an owner for an object that already
   has one or that was not allocated by `new` or the corresponding library function, and must not install an object
   as a descendant of itself.
5. **Initialization state.** Moving a value out through a raw pointer leaves the source logically uninitialized; the
   program must not use or destroy the source afterwards, unless a valid value is written back first.
6. **Address stability.** An object that a link points into must not be moved to another address by raw memory
   operations (for example `memcpy` followed by freeing the source). See
   [Address stability](hbc/address-stability.md).
7. **Within the value.** A raw pointer, and every link created from it, is used only within the value it was taken
   of: the object, or the array whose elements pointer arithmetic steps through. Reaching another object from it
   (by arithmetic past the end of its value, or by an address computed through `usize` or C code) is not allowed,
   except for memory not created by oof. The static analysis relies on this: it treats every field of the type of
   a value whose address is taken as a raw pointer as written through that pointer (so the
   [object invariants](hbc/runtime-checks.md#object-invariants) about those fields are not used), and no other
   field. A write through a pointer that left its value could break an invariant that a proof relies on, and no
   check would notice it.
8. **Metadata.** The bookkeeping data that the compiler maintains for runtime checks (link counts, access states,
   parent pointers; see [Runtime checks](hbc/runtime-checks.md)) must not be read or modified through raw pointers.
   Its layout is not part of the language.
9. **Shared-mutable storage.** [`sync`](concurrency.md#lock-blocks) storage may be read through a raw pointer only
   while the thread holds a lock that covers the place: a read or write lock on the storage, or, under a
   [frame](concurrency.md#hierarchical-locks), an inner read or write lock of the place. It may be written only under
   a write lock on the storage or an inner write lock of the place. Safe code reaches such storage only through the
   binding of a `lock` block, which is why the compiler inserts no check for the lock in any mode (not even with
   `--hbc=full`): a raw access outside the block, or a raw pointer kept past it, is a data race that nothing detects.
10. **Sequence handles describe memory.** A slice (`[]T`, `[]mut T`) or growable array (`[T]`) that unsafe code
    creates or writes (through a raw pointer, in memory not created by oof, or in values that C code fills in) must
    describe memory that exists: its elements lie in one allocation, it has at most `isize::MAX` elements, and they
    take at most `isize::MAX` bytes (this is the rule of Rust's `slice::from_raw_parts`). The runtime keeps every
    sequence that oof itself creates within these limits, and the overflow analysis relies on them: the sum of a
    length and a small constant, or of two lengths, cannot overflow `usize`, so its check is removed in every mode
    except `--hbc=full`. A handle with a larger length is undefined behavior, and no mode checks for it.
11. **What foreign code writes.** Foreign code writes a growable array or slice handle, a link, an owner or a raw
    pointer stored in memory of the program only while a foreign function that the program called is running, and only
    within the values whose address the program has handed out as a raw pointer (obligation 7: a pointer reaches the
    value it was taken of, whatever type a cast gives it) and within what it reaches from there through mutable
    pointers, mutable links, mutable slices, owners and the elements of growable arrays. It runs oof code only on the
    thread that called it, only while a foreign function that the program called is running, and only by calling
    function pointers that the program gave to it (in such memory, or by writing them into memory of the foreign code):
    no signal handler and no thread of the foreign code runs oof code between the program's own statements. So a
    function given to `atexit` may run when the program calls `exit`, but not when C ends the program after `main` has
    returned: the globals are destroyed by then. Writing plain data at other times (a byte buffer that the kernel fills
    in the background, the buffer of `setvbuf`) is not restricted by this obligation, but such memory must not hold
    values that the program tests and relies on afterwards (a length it compared, a number it checked): the compiler
    assumes that such values change only by the program's own writes and by calls as described here. Keeping a pointer
    beyond the call is allowed (see [`@noescape`](items/extern.md#noescape) for what that costs).

    Foreign code must not store a link or slice, not even one that the program gave it: nothing counts it, so its
    target may be destroyed while the link exists. The only exception is exchanging links with each other within the
    same storage, as a sorting function does. The compiler rejects a declaration whose types lead foreign code to a
    place for a link ([Links behind raw pointers](items/extern.md#links-behind-raw-pointers)). It cannot see the
    following cases, so there the program must make sure that the foreign code stores no link:

    - links beside other fields in a struct, or in an enum, behind a writable pointer, also in an array, owner or
      growable array there;
    - storage with links whose raw pointer was converted to another type, such as `#mut u8`, `#mut #T` or `usize`;
    - storage with links behind a pointer that is not writable (`#?&T`): foreign code must not write there at all;
    - functions with links or places for links in their type, if the pointer to them passes the border after a
      conversion to `#u8` or `usize`;
    - memory given away as `#own ?&T`, if the program still has another pointer to it.

    ```oof
    struct Entry(u32 id, ?&Entry next)

    extern "C" {
        u0 set_id(#mut Entry e, u32 id)                     // fine: writes only `id`
        u0 copy_entry(#mut Entry to, #Entry from)           // wrong: also stores the link in `next`
    }
    ```

    Owners may be moved by foreign code, as long as each object keeps exactly one, but only with the default
    representation of ownership (not with `--ownership-repr`, which is meant for tests).

    The compiler relies on this when it decides which facts about lengths survive a call of a foreign function: the
    length of an array or slice that lies outside this memory, and is not reached through a pointer, link or owner
    stored in it, is the same after the call, unless an oof function that the foreign code may call back
    changes it. The values are known by their types: those of the places whose address is taken as a raw pointer,
    and the targets of the links, slices and pointers that are converted to raw pointers or appear in the parameters
    and results of foreign functions.

    ```oof
    extern "C" {
        #mut u8 memset(#mut u8 p, i32 c, usize n)
    }

    struct Grid([[u8]] rows, u8 cell)

    u8 first(&mut Grid g, usize i) {
        if i < g.rows.len {
            discard unsafe memset(&mut g.cell as #mut u8, 0, 1)
            // no bounds check: no `[[u8]]` is handed to foreign code
            g.rows[i].len as u8
        } else { 0 }
    }
    ```

    Writes through raw pointers in oof code are treated the same way: a write through a pointer whose type a cast
    has changed (`&mut g.rows as #mut [[u8]] as #mut u8`) may change any of the values above, not only one of
    the pointer's type.

Code in [static mode](hbc/static-mode.md) has no runtime bookkeeping to protect, but obligations 1–7 and 9–11 apply
all the same: the compiler's static proofs assume them.

## Interfacing with C

Functions written in C are declared in an `extern "C"` block (see [`extern`](items/extern.md)):

```oof
extern "C" {
    i32 puts(#char s)
    #mut u8 malloc(usize size)
    u0 free(#mut u8 p)
}

u8 main() {
    buffer := unsafe malloc(3)
    unsafe {
        *buffer = 'h' as u8
        *(buffer + 1) = 'i' as u8
        *(buffer + 2) = 0                      // the zero byte that ends a C string
        discard puts(buffer as #char)          // the `i32` result is not used
        free(buffer)
    }
    0
}
```

```text
hi
```

- Foreign functions are implicitly `unsafe`. They have no body, use the C calling convention of the target, and their
  names are not mangled. The C standard library is always linked.
- Their parameter and return types must be *C-compatible*: integer and floating point types, `u1`, `char`, raw
  pointers, and `u0` as return type. They correspond to C types as follows:

  | oof | C |
  |---|---|
  | `u0` (return type) | `void` |
  | `u1` | `_Bool` |
  | `char` | `char` |
  | `u8` … `u64`, `i8` … `i64` | `uint8_t` … `uint64_t`, `int8_t` … `int64_t` |
  | `usize`, `isize` | `size_t`, `ptrdiff_t` |
  | `f32`, `f64` | `float`, `double` |
  | `#T`, `#mut T` | `const T*`, `T*` |

  Links, owners, slices, optionals, structs and enums cannot appear in foreign signatures.
- **Strings.** String literals are stored with a terminating zero byte after their last byte, which is not part of
  the array (see [Literals](lexical/literals.md#string-literals)). Converting a slice or a link to an array to a raw
  pointer (`s as #char`) yields the address of its first element, so a *string literal* converted this way is a
  valid C string. Other slices are not zero-terminated; passing them to functions that expect C strings is undefined
  behavior unless a zero byte has been appended explicitly.
- Memory allocated by C must be released by C; memory allocated by `new` must not be passed to C's `free`.
- A panic must not propagate into C code; since panics abort the program (no unwinding), this needs no precaution.
