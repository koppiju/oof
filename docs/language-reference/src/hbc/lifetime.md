# Lifetime protection

## The rule

> A storage root must not be destroyed while a link into it exists.

Destroying a storage root means: a local variable going out of scope, a heap allocation being destroyed because its
owner is destroyed or overwritten, or the buffer of a growable array being freed or replaced.

A program that definitely violates the rule is rejected, and so is a program that uses a link after its target may
have been destroyed (see [How long a link lives](#how-long-a-link-lives)):

```oof
mut ?*Point p = some(new Point(1, 2))
&Point r = &*p?!
p = none                // error: the point is destroyed while 'r' still links to it
io::println(f"{r.x}")
```

*Since 0.0.7 (D158)* this includes links stored in fields of other objects: a destruction while such a link still
points into the value on every path — it is neither overwritten nor cleared before, and no call in between could
change it — is rejected too. A typical case is a binding that moves a value out of an optional field:

```oof
u0 mut.push(u32 v) {
    this.head = some(new Node(v, none, none))
    if some(head) = this.head {         // the binding moves the node out of `this.head`
        this.tail = some(&mut *head)    // `this.tail` links into `head`
    }                                   // error: `head` is destroyed here, but `this.tail` still points into it
}
```

The error labels the move, the stored link and the destruction; its fix binds by link instead, which leaves the node
in `this.head`: `if some(head) = &mut this.head`. If the link is stored only on some paths, or something may clear
it before the destruction, the lifetime check stays a runtime check.

Where the compiler cannot decide whether links into a storage root may still exist when it is destroyed, it inserts a
*lifetime check* before the destruction. If the check fails, the program panics before the storage is invalidated:

```text
panic: lifetime check L0007 failed at list.oof:58:5
       destroying a 'Node' that is still linked to by 1 link
```

## How long a link lives

*Since 0.0.6.* A link held in a local variable ends after its **last use** on every path, not at the end of the
variable's scope — as in Rust. Assigning a new link to the variable ends the old one at the latest there. Until 0.0.5
a link lived until the end of its scope, used or not.

```oof
mut shapes := new [Shape]
shapes.push(Shape(1))
first := &shapes[0]
io::println(f"{first.id}")              // the last use of `first`: its link ends here
shapes.push(Shape(2))                   // valid: no link into the elements exists
```

An optional link that failed its test holds no link (*since 0.0.16, preview*): on the path where `some(..)` does
not match, the tested variable is `none`, whatever it may hold on the other path. This is used for a test of a
whole local variable or temporary (the result of a call, as below) that the program branches on at once. A test
of a field (`if some(l) = c.best`), of a place behind a link, or one whose result is stored and branched on
later, clears nothing: the links stay known as possible on both paths.

```oof
?u8 first(u8 key) {
    table := rows()
    row := find(table[..], key) else return none    // returning destroys `table`: the result of `find` is `none`
    some(row[0])                                    // here, so no link into `table` exists, and no check is needed
}
```

The same holds for local values whose destruction does nothing but end their links: structs, enums, optionals and
arrays of links without owners, growable arrays and destructors (`@copy struct Cursor([]Token rest, i32 moves)`). A
link keeps the extent it had before 0.0.6 where its end is part of what the program means:

- links stored in fields of heap objects, in growable arrays and in globals live until they are overwritten or
  their holder is destroyed; so do links in a local value that has a destructor (the destructor may use them) or
  owns heap storage;
- the binding of a `lock` block and an in-place binding of a `match` arm (and the views they hold) last until the
  end of their block or arm;
- a link a task uses lives until the task is joined: the future holds it, and it ends where the future is
  joined or cancelled — in the function, by a function the future is passed to, or by a consuming loop over an
  array of futures (*since 0.0.7*);
- a link variable that another link points into (`&r`) lives until the end of its scope. A temporary link value
  that another link points into lives until the end of its statement, or less: if every such link is only passed
  to calls that can keep it neither in their result nor through their other arguments (no mutable link, slice or
  owner, raw pointer, function or shared storage among them), the temporary ends after the last of those calls
  (*since 0.0.9, preview*). This is what a method of slices sees of its receiver: `x.concat("b")` passes a link to
  the temporary slice `x[..]`, which therefore ends right after the call, so replacing the receiver by the result
  needs no check:

  ```oof
  mut name := "ada".to_str()
  name = name.concat("!")      // the slice of the old `name` ends with the call, before the old value is destroyed
  ```

Ending links early only removes failures: a lifetime check fails only while a link into the checked storage exists,
and a link that has ended can no longer be followed. The other side of the rule is a **static obligation**: a link
that is used after its target may have been destroyed or moved would dangle at that use, so such a program is
rejected — where the link is held by a local variable, exactly the programs Rust rejects:

```oof
mut p := new Point(1, 2)
q := new Point(0, 0)
mut &Point r = &*q
if p.x > 0 { r = &*p }
p = new Point(3, 4)                     // error: overwriting `p` destroys the `Point` it holds, but `r` may
io::println(f"{r.x}")                   //        still link into it and is used afterwards
```

The error names the destruction (or move), where the link was created and where it is used afterwards. If the
program knows better than the analysis — the paths that use `r` never link into `p` —, `assume unlinked(p)` before
the destruction states it, and the lifetime check runs at run time as the check of the assumption (see
[Assumptions](assume.md)). Links stored in heap objects are not followed by this rule: their checks stay runtime
checks.

## Link counts

Lifetime checks are implemented with **link counts**. Every storage root for which a lifetime check may be needed
carries a counter of the links that point into it and that are not covered by a static proof:

| Operation | Effect on the target's count |
|---|---|
| create a link (`&x`, `&mut x`, implicit conversion) | `+1` |
| copy a link | `+1` |
| move a link | none (the contribution is transferred) |
| overwrite a link, or a link ends (after its last use, or with its holder) | `-1` on its old target |
| destroy the storage root | check: count must be `0` |

The counter never keeps an object alive. It is only inspected when the object is about to be destroyed, and a
non-zero count at that point is a failure.

A count overflow panics.

## When no counting is needed

The compiler omits the counting for a link if it proves that the link's target is not destroyed while the link
exists. This is the case, for example, when

- the link is a local variable pointing into a local variable of the same or an enclosing scope that is neither
  moved, overwritten nor destroyed while the link lives;
- the link is a local variable or parameter, and neither the function nor any function it calls (including the
  destructors run when values are destroyed) destroys, overwrites or relocates an object of the link's target type
  while the link exists — for example the cursor of a traversal that only reads a list;
  a growable array that grows meanwhile does not count if it is a local array (or an array owned by a local) that
  no link points into, whatever its type: a search may hold the slice `v.out[..]` of the edges of a vertex while it
  pushes their targets onto a local work list `[&mut Vertex]`;
- the link points into a global variable;
- the link points into an object that is only destroyed at the end of a scope enclosing the whole lifetime of the link.
- the destroyed value is an optional that is known to be `none` (after a failed `some(..)` test, `p == none` or
  `p = none`; *since 0.0.6*, see [Facts from predicates](assume.md#facts-from-predicates); and, *since 0.0.9*, a
  field of a new object built with `none` there). Moving the value out of an element leaves `none` there; *since
  0.0.16 (preview)* that is known for the element under every copy of its index, as long as neither variable
  changes: `e := new Entry(key, a[slot])` followed by `a[slot] = some(e)` destroys nothing.

If no link into a storage root needs counting, the storage root carries no counter at all.
A storage root may also keep its counter because other runtime checks read it, for example a test of `unlinked` in a
method the variable is passed to. *Since 0.0.7 (D160)* that alone does not check its destruction: if the compiler
sees every link into the variable and none of them is left when it is destroyed — a list whose nodes and tail link
only into the list itself — the destruction needs no check, and only the counting the other checks need stays.
Likewise, destroying (or relocating) an object needs no check if no counted link can point into it: when every link
the program may create into objects of a type is uncounted, the counts of those objects stay zero, and their
destructions are not checked — even though links into them exist.

Whether a link parameter is counted is decided by the called function, not by its callers: a caller cannot keep the
target alive if the callee destroys it through another link. In

```oof
u0 f(&mut Node x, &Node y) {
    x.next = none           // may destroy the target of `y`
    io::println(f"{y.value}")
}
...
f(&mut *a, &*a.next?!)
```

`f` destroys `Node`s while `y` exists, so `y` is counted on entry to `f` and the overwrite of `x.next` checks the
count — and fails, as it must.

### Links into owned storage

*Since 0.0.6.* Heap storage that a local variable owns — the object behind an owner, the elements of a growable array, and
everything those own in turn — is tracked like the variable itself: the variable and all it owns form its *region*.
A destruction, an overwrite, a `push` or a `pop` inside a region needs no check if no link into the region's heap
storage can exist at that point:

```oof
mut shapes := new [Shape]
shapes.push(Shape(1))
{
    first := &shapes[0]                 // a link into storage owned by `shapes`
    io::println(f"{first.id}")          // the link ends here, at its last use
}
shapes.push(Shape(2))                   // no check: no link into the elements exists
```

The compiler follows the links of a function through its link variables, through the local values that hold links
([below](#links-in-local-values)), and the links of its callees through their summaries. Owners move while their
objects stay, so regions between which an owning value moved are treated as one from the move on
(`b.items.push(a)` joins the region of `a` to that of `b`: a link created into `a` earlier now points into storage
owned by `b`). If no link into the region of `a` exists when the value moves, there is nothing to join: after
`rest := list.next`, `rest` and `list` are two lists that a function can be given as two separate arguments.

A region stays tracked as long as the compiler knows where every link into it is. It becomes *open*, and its checks
stay (with the reason of the report), from the point on where

- a link into it is stored in a global variable or in storage the function reaches only through a link whose
  origin it does not know, kept by a called function, given to a task that keeps links beyond its end or changes
  the storage in ways the compiler cannot follow ([below](#tasks-bounded-by-their-join)), or returned (unless the
  link is *lodged*, see below);
- an owning value that comes from storage the compiler does not track (a global variable, a place behind a stored
  link, the value of a task) is stored into it;
- a function whose effects are not known (a function pointer, an `extern` function) is given access to it.

A function may link an object of its own and hand both the link and the object to its caller — an insert
function that links the new object before it moves it into the structure, or a constructor that returns a value
whose links point into its own storage:

```oof
u0 mut.join(u32 id) {
    mut p := new Person(id, none)
    link := &mut *p
    this.last = some(link)              // a link to an object that is still a local of `join`
    this.people.push(p)                 // the object moves into the structure the link is stored in
}
```

Such a link is *lodged*: for the caller it is a link into the storage the object arrived in (here: stored in the
ring, into the ring), exactly as if the function had moved the object in first and linked it afterwards. The
caller's regions stay tracked. Inside the function the region of the object counts as open from the store on, so
if the object is destroyed there instead (it is moved in only on some paths), that destruction keeps its check,
which fails while the link exists. Links are lodged only in functions that move owned values nowhere but into
the storage their link parameters point into and into their result; a function that also moves one into a
global variable, into storage it reaches only through a stored link, into a task or into a function whose
effects are not known opens the region as described above.

An `@implicit` destructor lodges links too: what it leaves of its receiver is destroyed by the destruction that
runs it, right after it returns. For the destruction, a link the destructor lodges is a link into the destroyed
value, so its check sees the link wherever it is stored:

```oof
struct Reg(&mut Hold h, *mut Room r)
impl Reg { @implicit pub u0 drop(Self self) { self.h.at = some(&mut *self.r) } }
u0 build(&mut Hold h) {
    _reg := Reg(h, new Room(7))
}                                       // check stays: `h.at` links into the room destroyed here
```

A destructor may also leave such a link in its receiver (`self.own.at = some(&*self.r)`). The destructors that run
after it in the same destruction — those of the objects the value owns, inner after outer — find it there and may
move it on (`self.out.at = self.at`): the destruction composes its destructors in sequence, each acting on what the
ones before it left, so the link is followed to wherever the last one stores it (*since 0.0.9*).

A function that moves an owned value into or out of storage it reaches through a link stored in what a parameter
gives access to (`child := node.parent?!.detach(name)`) does not know which variable of its caller owns that
storage. The caller does: it treats the regions it finds behind the argument and the region of the other
argument (or of the result) as one from the call on. The same holds for a function that moves an owned value
from one such place to another (`h.to.next = replace(&mut h.from.next, none)` with two links stored in `h`): the
caller treats all regions it finds behind that argument as one, because a link into the moved object now points
into storage that the other variable owns. A destructor that moves owned values through the links stored in the
value it destroys, and a function whose effects are not known, open the regions found there.

What a function finds behind an argument may be a link it stored there itself during the call
(`s.spot = some(p.here)`, read back through `s` or through another argument that reaches the same shelf). The
caller therefore looks for these links in its storage as the function may leave it, not only as it was before the
call. Whether the function reads such a link back is not known, so a region the caller reaches only through it
is opened rather than merged: its checks stay at run time instead of being proven or turned into errors.

#### Tasks bounded by their join

*Preview.* A task that is given a link to a variable may create links into what the variable owns (a slice of its
array, objects that link into its elements) without opening the variable's region, if none of them outlives the
task: the task function keeps nothing it derives from the link once it returns (it stores no such link in a global,
behind another parameter or anywhere else that outlives it; only its result may carry one, see below), and it
neither merges the region with another nor moves owned values into or out of it. Its future then stands for those
links: from the start on, the variable's region counts as linked, and the links end where the future ends — at the
join or `cancel` (both return only after the task has returned), in a function the future is passed to that joins
it, or in a consuming join loop over an array of futures. A future that leaves the function without being joined
opens the region where it does. A panic in a task ends the whole program, so no code after the join runs with a link
of the task left.

```oof
i64 first(&[i64] v) {
    s := v[1..]                         // a link into the elements: ends when `first` returns
    s[0]
}

mut items := new [1i64, 2, 3]
workers := for _ in 0..4 { thread::spawn first(&items) }
mut i64 t = 0
for w in workers { t += w->join() }
items.push(4)                           // no check: every task that linked into the elements was joined
```

The value of the join is the task's result: if it may link into what the task was lent, the caller's variable
that holds it does so too, like the result of a called function.

What a parameter gives access to was built by the callers. The region of an owner parameter, and the region a link
parameter points into, are tracked only if every call passes a tracked region into which no link variable of the
caller points during the call (other than the passed link itself and the links it was derived from) and that no
other argument of the call reaches. Functions that are called through function pointers or run as tasks never have
tracked parameter regions.

*Preview.* An `@implicit` destructor is called wherever a value of its type is destroyed: at the end of a scope, by
an overwrite, by discarding what `replace` or `pop` gives back, in generic code. Each of these destructions counts
as a call that passes the destroyed value, so the destructor's parameter region is tracked if every destruction in
the program happens while no link points into the value:

```oof
struct Holder(?[u8] buf)

impl Holder {
    @implicit pub u0 drop(Self self) {
        if some(b) = self.buf {
            mut all := b
            while some(x) = all.pop() { discard x }   // no check: nothing links into `all`
        }
    }                                                 // destroying `all`: no check either
}
```

A value that owns objects with destructors of their own runs them one after the other, outer first, and the inner
ones get what the outer ones left behind. So an outer destructor that may link into the storage it is given, or
change it (store an owned value into it, give it to a function whose effects are not known), leaves the parameter
regions of the destructors that run inside untracked; so does a destructor whose type may own values of its own
type, for itself.

One destruction also runs the destructors of values side by side: the variables that end together at the end of a
scope, the fields of a value in their order, the elements of an array. A destructor whose value holds a link to
other storage may use it to link into a value destroyed after it, which no variable accounts for:

```oof
struct Guard(&mut Holder h, &mut [View] vs)

impl Guard {
    @implicit pub u0 drop(Self self) {
        if some(b) = &self.h.buf { keep(self.vs, &b) }   // a slice of `h`'s array is kept in `vs`
    }
}

{
    mut h := fresh()
    g := Guard(&mut h, &mut vs)
}   // `g` is destroyed first, then `h`: `Holder::drop` must keep its checks
```

So if one of the destructors a destruction runs belongs to a type whose values may hold links, slices or values of
a type parameter, none of the destructors it runs gets a tracked parameter region there. (A raw pointer into the
value was made from a link, which escaped there: the value has no tracked region from then on.)

The globals are destroyed after `main` has returned. No task runs then (futures must be joined, and no global
holds one) and no `lock` block is open, so nothing links into the heap storage of a `sync` global
([values that move in are unlinked](../concurrency.md#lock-blocks)): destroying it passes a tracked region too.
Any other global that owns heap storage, a `@tls` one included, may be linked from storage that outlives every
function, and so may a `sync` global that owns `sync` objects (a link to such an object is not tied to a `lock`
block). The destructors these may run never have a tracked parameter region.

A link variable that may still point into a tracked region at a lifetime check is used afterwards (it would have
ended otherwise), so the program is rejected (see [How long a link lives](#how-long-a-link-lives)). Other checks
that such a variable makes stay — a relocation check of `push`, which fails only if the array has to grow, or an
isolation check — and name it. (A link that definitely points into the elements and is used after the `push` on
every path is rejected too, see [Relocation checks](runtime-checks.md#relocation-checks).)

```text
R0002  check  relocation  `push` onto `items` may relocate its buffer
       reason:  `first` may still link into the checked value here
```

### Storage locked for writing

*Preview.* While a `lock` block holds `sync` storage for writing, the storage is a region of the block, like the
value of a local declared there: no other thread reaches it, and the thread itself reaches it only through the
binding. So a `push`, an overwrite or a move inside the block needs no check if no link of the block points into
the storage at that point — whoever calls the function, and whatever links the program takes in other blocks:

```oof
struct Todo(u64 id, [char] title)
struct Todos([Todo] items, u64 next)

u0 create(&mut sync Todos db, [char] title) {
    lock *db as mut d {
        d.items.push(Todo(d.next, title))   // no check: no link into the list exists while the lock is acquired
        d.next += 1
    }
}

u0 remove(&mut sync Todos db, u64 id) {
    lock *db as mut d {
        mut kept := new [Todo]
        for t in replace(&mut d.items, new [Todo]) {    // the old list is a region of its own now
            if t.id != id { kept.push(t) }
        }
        d.items = kept                                  // no check
    }
}
```

This rests on one fact: **when a write lock is acquired, no link into the heap storage of the locked variable
exists.** Links taken through a binding end with their block
([Lock blocks](../concurrency.md#lock-blocks)), no other block on the storage is running, and a thread cannot lock
storage it already holds. Inside the block the compiler follows the links as it does for a local: a link that is
alive over the `push` keeps the check, a callee that is handed the storage (`insert(&mut d.items, t)`) is handed a
region, and a value moved out of the block (`replace` above) stays tracked — also when the function returns it
or hands it to its caller through a link parameter: for the caller it is a value nothing links into.

Two other rules carry this. A thread that locks storage it already holds is stopped by the lock-order check of the
second acquisition, and that check is never removed where the storage is reached through a link (`lock *a` with a
parameter `a`, which may link to a variable that is locked already). And every value that moves into `sync` storage
from outside the block is checked for isolation, or the move is rejected — which is why a value the block hands out
to its caller is one nothing links into.

One kind of link is not taken through a binding: a link created *before* its target became part of `sync` storage.

```oof
mut y := new [Todo]
...
first := &y[0]
lock *db as mut d { d.items = y }       // `first` would point into the storage of `*db`, outside of every block
```

Such a move is rejected or checked where it happens (the isolation check of a move into `sync` storage). In
addition, where the compiler cannot rule such links out statically, it does not treat the storage as a region.
Storage of a type keeps its checks in `lock` blocks if, somewhere in the program,

- an owning value is stored into `sync` storage (or a `sync` variable, object or global is created from it) and
  the value does not come from a tracked region that no link points into — a value of unknown origin, a
  parameter of a function called through a pointer, a value the caller may still link into, the result of a
  call that a `sync` variable is initialized with directly;
- a value that owns heap storage of that type is written through an
  [inner lock](../concurrency.md#hierarchical-locks) (their installations are not followed yet).

Storage that owns `sync` objects (`*mut sync T` fields) is not treated as a region either: links to those objects
are values that tasks may hold at any time. Nor is storage that the block itself could destroy: only a `sync`
variable or global, or the object behind a `&mut sync` link in a function that reaches no owner of `sync` objects
(`lock *db` with `db` a `&mut sync Todos` parameter), is a region of its block. An object locked through its owner
(`lock *p`, `lock *v[0]`) keeps its checks, since overwriting `p` or clearing `v` inside the block would free the
storage the block works on. Read locks give `&` links, which change nothing, so there is nothing
to prove for them.

*Preview.* A `sync` variable whose heap storage can only be linked through bindings — none of the types its
storage may own is one the rules above exclude, and it owns no `sync` objects — is also a region of the function
that declares it, like a variable that is not shared. Other threads reach it only through a link to the variable,
inside their own blocks, and their links end with those blocks: where such a link leaves the function (stored in
a global, kept by a called function or by a task that is not bounded by its join), the region opens there; a link
given to a task bounded by its join is held by the future until the join. So the destruction of the variable
needs no check once every task it was lent to has been joined:

```oof
sync Todos shared = Todos(new [Todo], 1)
workers := for _ in 0..4 { thread::spawn serve(&mut shared) }      // `serve` locks `*db` and keeps no link
for w in workers { w->join() }
                                        // end of scope: `shared` is destroyed without a check
```

### Thread-local globals

*Preview.* A `@tls` global is, for the thread that owns the instance, a variable of the function the thread starts
in (`main`, or the code of a task), of which every function that uses the global is handed a link. The compiler
follows it that way: the heap storage a thread-local global owns is a region like that of a local, and what a
function needs from its callers — that none of them holds a link into the storage while it runs — is judged at
every call, through recursion as well.

```oof
@tls
mut Map[usize, usize] memo = Map()

usize fib(usize n: n <= 300) {
    if n <= 2 { 1 }
    else if some(r) = memo.get(&n) { *r }           // the only link into the entries ends in this arm
    else {
        r := fib(n - 1) + fib(n - 2)
        discard memo.insert(n, r)                   // no check: no link into the map exists, in no caller
        r
    }
}
```

A link that is alive over a call that grows or destroys the storage — in the function itself, in a caller further
up, stored in a global or in the storage itself — keeps the check, which fails as it would without the analysis.
The check is not moved to the caller: a relocation check runs only if the array has to grow, which only the callee
knows.

Nothing is proven this way about a thread-local global that a function uses which may run without a call the
compiler sees: a function called through a function pointer the compiler cannot resolve, an `@implicit`
destructor, the initializer of another global, an entry hook, a test function, or a function declared `extern`.
Each task's thread has instances of its own, which start fresh with the task. `--no-thread-locals` turns
the analysis off (for measuring what it proves).

### Links in local values

*Since 0.0.6.* A link need not be in a link variable to be followed. A local variable whose value holds links — a struct, enum or
array with link fields, an owner of such an object, a growable array of links — is followed as a whole: the
compiler knows which storage the links *somewhere in the variable's region* may point into, and forgets them when
the variable is destroyed, moved away or ends.

```oof
@copy
struct Cursor([]Token rest, i32 moves)

mut tokens := new [Token]
...
{
    mut c := Cursor(tokens[..], 0)      // a struct holding a slice of `tokens`
    mut seen := new [&Token]            // an array of links into `tokens`
    for t in &tokens { seen.push(t) }
    ...                                 // `c` ends after its last use, as a link variable does
}                                       // `seen` owns its array: it ends here, and its links with it
tokens.push(Token(0, 0))                // no check
```

- Storing a link into a field, an element or an object of the variable adds to what the variable may link to; only
  an assignment of the whole variable replaces it. Clearing a single field (`c.best = none`) is not followed: the
  variable still counts as holding the link.
- A value that holds links takes them along when it moves or is copied into another local variable. When it is
  stored where the function cannot follow it (a global variable, storage behind a link of unknown origin), its links
  escape, as above.
- A function that stores a link it is given behind another parameter — `u0 put(&mut Shelf s, &Item x)
  { s.items.push(x) }` — does not keep the link: its summary says that links given as `x` end up in what `s` gives
  access to, and the caller follows them in the variable it passed. A function that returns a value with links
  returns links derived from its arguments. Passing a variable that holds links to a function gives the function
  those links too: a function that stores one of them elsewhere makes them escape.
- A variable that other code can write to — a link to it was kept by a called function or by a task — may hold
  any link afterwards, whatever the function itself assigns to it; links stored into it escape. The same holds for
  a link variable whose address was given away.
- The user destructor of a value is a function that is given the value, with its links.
- Converting a link into a raw pointer (`&x as #T`, `l as #T`) makes the link escape: unsafe code may create a
  link from the pointer again, and the analysis cannot tell where it points. *Since 0.0.7*, a raw pointer that is
  only compared (`&*head as #Node == tail as #Node`) is an exception: it is never dereferenced, converted or stored,
  so no link can come back from it, and converting a link to it is not an escape. The same holds for a pointer
  that only reaches [`@noescape`](../items/extern.md#noescape) foreign functions, also (*since 0.0.16, preview*)
  through copies into other pointer variables and through tuples of pointers and numbers. A raw pointer gives
  access to its target only where it is dereferenced or where its value reaches another value; the compiler
  requires of every variable the value passes through that all its uses are a comparison, an argument of a
  `@noescape` function, or the definition of another such variable, so by induction the value never reaches a
  dereference, a place in memory or a function of the program.
- *Since 0.0.16 (preview)*, an escape counts from the point where it happens. A link to a local variable exists
  outside the link variables of the function only after one of the statements that let it escape has run in the
  same call of the function, so a destruction that no path from such a statement reaches — an early return before
  the variable is handed to a function that keeps links to it — needs no check on its account.

Links that point back into the variable's own region are followed the same way:

```oof
struct Node[T](?*mut Node[T] next, ?&mut Node[T] prev, T value)

mut head := Node(none, none, 0)
head.next = new Node(none, &mut head, 1)    // a link into `head`, stored in storage that `head` owns
```

The link lies in the region of `head`, which is destroyed as a whole at the end of its scope: the program needs no
runtime check and no bookkeeping.

A check that stays because of such a variable names it. If the variable keeps its links in heap storage (an owner,
a growable array), the reason is a *stored link*, like the links of heap objects in general; a struct, enum or
array of links in a local variable counts as a link variable (*path join* or *loop*):

```text
L0002  check  lifetime  overwriting `a` destroys its old value, and the compiler cannot prove that no link still
                        points into it
       Why it can't be proven: the `Shelf.items` fields of the objects `s` owns can hold links into the checked
         value here, and the compiler does not track which object a link points to once it is stored in another
         object or passed on.
```

The isolation check of a task start (see [Concurrency](../concurrency.md)) is discharged the same way: a value
that lies in a tracked region into which no link points is isolated. *Preview:* so is a variable that a task
uses for reading while the only links into what it owns are those of other tasks that read it and are bounded by
their join ([Isolation](../concurrency.md#isolation)). So is the isolation check of a value that
moves into [`sync` storage](../concurrency.md#lock-blocks); there, a link variable that may point into the value
and is used after the move is a compile error, like a link used after the destruction of its target.

Links stored in heap objects that the function reaches through links — such as the `prev` links of a doubly
linked list that a function is given a link to, or the edges of a graph — usually cannot be bounded statically and
are counted. Each counted link is listed as *bookkeeping* in the
[instrumentation report](report.md); each destruction that must check a count is listed as a *check*.

## Links to links

A link to a local link variable (`&&T`) protects the variable, not the target of the inner link. Destroying the
inner link variable while the outer link exists is subject to the rule like any other destruction.
