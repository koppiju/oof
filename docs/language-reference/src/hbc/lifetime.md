# Lifetime protection

A link that points to a value that no longer exists is called *dangling*. Using it reads or writes memory that may
belong to something else by now. Safe oof code never has such a link.

## The rule

> A storage root must not be destroyed while a link into it exists.

A [storage root](owners.md#storage-roots) is destroyed when a local variable goes out of scope, when the owner of a heap
object is destroyed or overwritten, or when the buffer of a growable array is freed or replaced.

If the compiler sees that a program breaks the rule, it rejects the program:

```oof,error
use std.io

struct Point(i32 x, i32 y)

u8 main() {
    mut p := new Point(1, 2)
    r := &*p
    // error: destroys the first point while `r` still links to it
    p = new Point(3, 4)
    io::println(f"{r.x}")
    0
}
```

If it sees that the program is right, no check is needed. If it cannot tell, it puts a **lifetime check** in front of
the destruction. If a link still exists when the check runs, the program panics, and nothing is destroyed:

```oof,panic
struct Shape(u32 id)
struct Selection(?&Shape current)

u0 clear(&mut [*Shape] shapes) {
    while some(s) = shapes.pop() { discard s }
}

u0 select(&mut Selection sel, &Shape s) { sel.current = some(s) }

u8 main() {
    mut shapes := new [*Shape]
    shapes.push(new Shape(1))
    mut sel := Selection(none)
    select(&mut sel, &*shapes[0])
    clear(&mut shapes)                  // panics: `sel` still links to the shape
    if some(s) = sel.current { discard s.id }
    0
}
```

```text
panic: runtime check L0001 in clear failed: the object is destroyed or relocated while links to it still exist
```

## How long a link lives

A link in a local variable ends after the **last use** of the variable, not at the end of its scope. So a value may
change as soon as the links to it are not needed any more:

```oof,static_memory
# use std.io
struct Shape(u32 id)

# u8 main() {
mut shapes := new [Shape]
shapes.push(Shape(1))
first := &shapes[0]
io::println(f"{first.id}")             // the last use of `first`: the link ends here
shapes.push(Shape(2))                  // fine: no link into the array exists
#     0
# }
```

A variable that is never used does not keep its link at all, and a parameter that is never used ends at the start of
the function.

Other links live as long as the place that stores them:

- Links in fields of heap objects, in growable arrays and in globals live until they are overwritten or their holder is
  destroyed. The same holds for links in a local value that owns heap storage or has a destructor.
- The names bound by a `lock` block, or by a `match` arm that binds a part of the value in place, live until the end of
  the block or arm.
- A link that a task uses lives until the task is joined.
- A variable that is itself linked (`&r`) keeps its link until the end of its scope.

A test for `none` also tells the compiler that a variable holds no link. In the following function, the variable
`table` may be destroyed on the way out, because the result of `find` is `none` there:

```oof,static
?&u8 find([]u8 row, u8 key) {
    for &x in row { if *x == key { return some(x) } }
    none
}

?u8 first(u8 key) {
    table := new [3u8, 1, 4]
    // `table` is destroyed here, and nothing links into it
    cell := find(table[..], key) else return none
    some(*cell)
}

u8 main() { if first(4) == none { 1 } else { 0 } }
```

The other side of the rule: **a link variable that is used after its target may have been destroyed is a compile
error**, even if this happens on some paths only. This is the same as in Rust.

```oof,error
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut p := new Point(1, 2)
q := new Point(0, 0)
mut r := &*q
if p.x > 0 { r = &*p }
p = new Point(3, 4)        // error: `r` may link to the old point, and is used below
io::println(f"{r.x}")
#     0
# }
```

If you know more than the compiler here, `assume unlinked(*p)` before the destruction turns the error into a check at run
time ([Assumptions](assume.md)).

### Links that are stored

Links stored in fields are not followed one by one, so a destruction that they forbid is usually found by a check at
run time. Where the compiler sees that the check always fails, it reports an error instead. A common case is a
pattern that takes a value out of an optional field:

```oof,error
struct Node(u32 value, ?*mut Node next)
struct List(?*mut Node head, ?&mut Node tail, usize len)

impl List {
    u0 mut.push_first(u32 v) {
        this.head = some(new Node(v, none))
        if some(n) = this.head {         // takes the node out of `this.head`
            this.tail = some(&mut *n)    // `this.tail` links to it ...
        }                                // error: ... and here the node is destroyed
        this.len += 1
    }
}
```

The error offers a fix: `if some(n) = &mut this.head` links to the node instead of taking it out. If the link is
stored on some paths only, or may be cleared before the destruction, a lifetime check remains.

## Link counts

Where a lifetime check is needed, the program counts the links to the storage:

| Operation | Effect on the count |
|---|---|
| create or copy a link | one more |
| move a link | none |
| overwrite a link, or a link ends | one less |
| destroy the storage | checks that the count is zero |

The count never keeps an object alive. The program looks at it only when the storage is about to be destroyed.

The compiler leaves out all counting that no remaining check needs. A program without lifetime checks does not count at
all. The [report](report.md) lists the places that count, below the check that needs them.

## When no counting is needed

The compiler proves many common shapes without counting. For example:

- A link points to a local variable that lives longer than the link and does not change meanwhile.
- Nothing that runs while the link exists can destroy an object of the link's target type. This covers a function that
  walks through a list and only reads it.
- The link points to a global variable that is never destroyed or changed meanwhile.
- The value that is destroyed is an optional that is known to be `none`, for example after a failed `some(..)` test or
  in a new object ([Facts from predicates](assume.md#facts-from-predicates)).
- The links to a value are all inside the value itself, like the `prev` links of a list that is destroyed as a whole.

Whether the links in a parameter must be counted is decided by the function, not by its callers. Here, `cut` destroys a
node while `y` may link to it:

```oof,panic
use std.io

struct Node(i32 value, ?*mut Node next)

u0 cut(&mut Node x, &Node y) {
    assume unlinked(x.next)         // panics: `y` links to the node
    x.next = none
    io::println(f"{y.value}")
}

u8 main() {
    a := new Node(1, some(new Node(2, none)))
    if some(second) = &a.next { cut(&mut *a, second) }
    0
}
```

### Links into owned storage

A local variable and all heap storage it owns, directly or through other objects, form a **region**. The compiler knows
all links into the region as long as they are in variables of the function. So it can see that nothing links into an
array when the array grows, or into an object when it is overwritten:

```oof,static_memory
# use std.io
struct Shape(u32 id)

# u8 main() {
mut shapes := new [Shape]
shapes.push(Shape(1))
{
    first := &shapes[0]                 // a link into the region of `shapes`
    io::println(f"{first.id}")          // it ends here
}
shapes.push(Shape(2))                   // no check
#     0
# }
```

If an owner moves from one region into another (`team.players.push(ada)`), a link to the moved object now points into
the other region, so the compiler treats both as one from there on.

This works across calls, too. The compiler knows for every function which links it stores and which owners it moves. A
region of a parameter is followed if every caller passes storage that no other link of the caller points into.

The compiler can no longer follow a region, and its checks stay, once

- a link into it is stored in a global variable, or in storage that was reached through a link of unknown origin;
- a link into it is given to a function whose effects are not known (an `extern` function, or a function pointer that
  can hold unknown functions);
- a value from storage that the compiler does not follow is moved into it.

**New objects.** A function may create an object, store a link to it and hand out both. For the caller, the link then
points into the storage that the object has moved to:

```oof
struct Person(u32 id)
struct Club([*mut Person] people, ?&Person newest)

impl Club {
    u0 mut.join(u32 id) {
        p := new Person(id)
        this.newest = some(&*p)         // links to the new object ...
        this.people.push(p)             // ... which moves into the same club
    }
}

u8 main() {
    mut club := Club(new [*mut Person], none)
    club.join(1)
    club.join(2)
    if club.people.len == 2 { 0 } else { 1 }
}   // the club is destroyed as a whole, with the link in it
```

**Destructors** are functions that get the destroyed value. If a destructor stores a link to a part of the value
somewhere, the destruction is checked. Checks also remain in a destructor if it may run at a time when another value
links into the storage it works on, for example another variable of the same scope whose destructor uses a stored link.

#### Tasks bounded by their join

A task that gets a link to a variable may take links into everything the variable owns. All of them end when the task is
joined, if the task does not store them anywhere else. After the join, the variable is as free as before:

```oof
use std.thread

i64 first(&[i64] v) {
    rest := v[1..]                      // a link into the elements
    if rest.len > 0 { rest[0] } else { 0 }
}

u8 main() {
    mut items := new [1i64, 2, 3]
    workers := for _ in 0..4 { thread::spawn first(&items) }
    mut total := 0i64
    for w in workers { total += w->join() }
    items.push(4)                       // no check: all tasks have been joined
    if total == 8 { 0 } else { 1 }
}
```

If the value of the task contains a link, the variable that receives it links into the storage, as after a call.

### Storage locked for writing

While a `lock` block holds a `sync` variable for writing, nothing else can link into its heap storage: links of other
blocks have ended with their blocks, and a value that links point into cannot
[move into the variable](../concurrency.md#values-that-move-in-are-unlinked). So the compiler treats the storage like
that of a local variable, and most changes need no check:

```oof,static_memory
struct Todo(u64 id, [char] title)
struct Todos([Todo] items, u64 next)

u0 create(&mut sync Todos db, [char] title) {
    lock db as mut d {
        d.items.push(Todo(d.next, title))               // no check
        d.next += 1
    }
}

u0 remove(&mut sync Todos db, u64 id) {
    lock db as mut d {
        mut kept := new [Todo]
        for t in replace(&mut d.items, new [Todo]) {
            if t.id != id { kept.push(t) }
        }
        d.items = kept                                  // no check
    }
}

u8 main() {
    sync Todos db = Todos(new [Todo], 1)
    create(&mut db, "write")
    remove(&mut db, 1)
    0
}   // no check for the destruction of `db` either
```

A link that the block itself takes, and that is still used when the array grows, is checked as everywhere else.

The rule does not apply to storage that can hold links itself (such as `sync [&sync Job] jobs`, or a type with a
function pointer in it), as such a link stays there after the block. It does not apply either to storage that owns further
`sync` objects, to an object that is locked through its owner (`lock *p as mut x`), and to storage into which the program
moves values that the compiler could not prove free of links. Checks may remain there.

### Thread-local globals

A `@tls` global belongs to one thread, like a local variable of the function the thread starts in. The compiler follows
its heap storage in the same way, through all functions that use it:

```oof,static
use std.collections::{ Map }

@tls
mut Map[usize, usize] memo = Map()

usize fib(usize n: n <= 300) {
    if n <= 2 { 1 }
    // the link into the map ends in this branch
    else if some(r) = memo.get(&n) { *r }
    else {
        r := fib(n - 1) +% fib(n - 2)
        // no check: no function on the way here holds a link
        discard memo.insert(n, r)
        r
    }
}

u8 main() { if fib(10) == 55 { 0 } else { 1 } }
```

A link that is still used across a call that changes the map keeps the check. The compiler cannot follow the global in
functions that run without a call it sees: functions called through unknown function pointers, `@implicit` destructors,
initializers of other globals, `@test` functions and `extern` functions.

### Links in local values

A local variable may hold links without being a link itself: a struct with link fields, or an array of links. The
compiler follows it as a whole. It knows where the links in the variable may point, and forgets them when the variable
ends:

```oof,static_memory
struct Token(u32 kind)
struct Cursor([]Token rest, u32 moves)

# u8 main() {
mut tokens := new [Token(1), Token(2)]
{
    c := Cursor(tokens[..], 0)          // a struct with a slice of `tokens`
    mut seen := new [&Token]            // an array of links into `tokens`
    for t in &tokens { seen.push(t) }
    discard c.rest.len + seen.len
}                             // `c` and `seen` have ended, and their links with them
tokens.push(Token(3))         // no check
#     0
# }
```

- Storing a link into a part of the variable adds to what the variable may link to. Only assigning the whole variable
  replaces it: after `c.best = none`, the variable still counts as holding the old link.
- If the value moves, or is copied, its links go with it.
- A function that gets the variable gets its links as well. If it stores one of them elsewhere, the compiler follows the
  link there.
- Converting a link into a raw pointer makes the storage unknown to the compiler, because `unsafe` code could make a
  link from it again. Raw pointers that are only compared, or passed to
  [`@noescape`](../items/extern.md#noescape) functions, do no harm.

Links that point back into the same region need no counting either. A list whose nodes link to each other is destroyed
as a whole:

```oof,static
struct Node(?*mut Node next, ?&mut Node prev, u32 value)

u8 main() {
    mut head := Node(none, none, 0)
    head.next = some(new Node(none, some(&mut head), 1))
    0
}
```

Links in heap objects that a function reaches only through other links, like the edges of a graph, usually cannot be
followed one by one. The compiler proves many such structures by
[invariants of their fields](runtime-checks.md#object-invariants); in the remaining cases the links are counted.

## Links to links

A link to a link variable (`&&T`) protects the variable, not the target of the inner link. The variable must not end
while the outer link exists, like every other variable.
