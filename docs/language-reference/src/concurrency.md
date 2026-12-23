# Concurrency

> **Status:** preview since 0.0.1, to be stabilised in 0.1.0. The features below are implemented, but the design
> may still change; the limitations of the current implementation are listed under [Implementation](#implementation),
> the remaining design questions under [Open points](#open-points).

## Goal

Safe oof code is free of data races and of deadlocks: two threads never access the same storage concurrently unless both accesses are
reads or the accesses are synchronized. As for memory safety, the guarantee is established statically where possible
and checked at run time otherwise, and every check — as well as every place where a thread may block — is listed in
the [instrumentation report](hbc/report.md).

The design rests on three constructs:

- **spawned tasks** (`thread::spawn { .. }`, `executor.spawn { .. }`) run code concurrently and are always joined
  before the variables they use go away;
- **shared variables** (`sync`) are the only storage that several threads may write;
- **lock blocks** give a block of code shared or exclusive access to a place.

## Spawning threads

```text
spawn_expr = "thread" "::" "spawn" spawn_body          (* a thread of its own *)
           | expr "." "spawn" spawn_body                (* a task of the executor `expr` *)
           ;
spawn_body = block | call ;
```

*Preview, planned for 0.1.0 (D232); it replaces the `context` blocks of earlier versions.* `thread::spawn`
starts the evaluation of its block concurrently with the code that follows it, on a thread of its own, and evaluates
to a `Future[T]`, where `T` is the type of the block. The code that runs this way is called a *task*. `thread` is the module `std.thread`, which must be
imported.

```oof
use std.thread

Future[i64] sum = thread::spawn {
    mut total := 0i64
    for x in left { total += x }
    total
}
i64 right_sum = sum_of(&right)                  // runs concurrently with the task
i64 all = sum->join() + right_sum              // waits for the task and takes its result
```

`spawn` is a *contextual* keyword: it is one after `thread::` or `.` when a block or a call follows on the same line;
elsewhere it is an ordinary name (`cmd.spawn()` calls a method, `process::spawn(..)` a function). A bare `spawn { .. }`
is an error with the fix `thread::spawn`: the bare form is reserved for coroutines (`co::spawn`, planned). A
`context { .. }` block is an error with the fix to write `thread::spawn { .. }` (and to import `std.thread`).

**The call form** `thread::spawn f(a, b)` runs a call on the new thread. The callee and the arguments are evaluated
by the spawning code, before the task starts: `thread::spawn parse(read(path))` reads the file first. A part that is
a literal, a variable, a link to a named place (`&x`, `&mut a.b`) or a slice of one (`v[..]`, `v[1..n]`) is used
inside the task as written, which means the same, since the task holds its view on the place from its start on.
The value of a call of a fallible function is a stored result: `thread::spawn parse(text[..])` is a
`Future[Result[i64, ParseErr]]`, handled after the join (`f->join()!`, `f->join() catch { .. }`). The same holds for a
block whose last expression is such a call.

### Futures

`Future[T]` is a *linear* type, so a future cannot be destroyed implicitly (see
[Object lifecycle](ownership/lifecycle.md#destructors)). It must be consumed on every path by one of

```oof
pub T  Future::join(Future[T] f)      // waits for the task and returns its value
pub u0 Future::cancel(Future[T] f)    // requests cancellation, waits for the task to stop, discards the value
```

usually called with the [move-call operator](expr/calls.md#move-calls): `f->join()` is `Future::join(f)`, `f->cancel()`
is `Future::cancel(f)`. Methods never consume their receiver, so `f.join()` is an error with the fix to write
`f->join()`. Before D232 the type was called `Promise[T]`; `Promise` is reserved for coroutines and an error with the
fix `Future`.

Forgetting to join or cancel a future is a compile error. Futures can be collected in a growable array; an array of
futures may be destroyed only where the compiler proves it empty — as it does after a consuming `for` loop or when
the futures are popped until `pop` returns `none`
([arrays of linear elements](ownership/lifecycle.md#arrays-of-linear-elements)):

```oof
mut workers := new [Future[i64]]
for i in 0..8 {
    k := i as i64
    workers.push(thread::spawn work(k))
}
mut total := 0i64
for w in workers { total += w->join() }        // consumes `workers`: every future is joined
```

### Cancellation

Cancellation is cooperative: a cancelled task stops when it checks `thread::cancelled()` (a `u1`, `false` outside of
tasks and in tasks that have not been cancelled); `cancel` returns only after the task has finished, and destroys its
value. *Preview (D183):* joins are cancellation points, lock acquisitions are not. A task that is cancelled while it
joins (or cancels) another task passes the cancellation on: in the joined task, and in the tasks that one joins,
`thread::cancelled()` is `true` from then on, and the join still waits for it to finish. A cancelled task that waits
for a lock takes it and runs its block as usual (blocks are short, since nothing may wait inside them). A task of an
executor that is cancelled before it starts still runs, and sees `thread::cancelled()` at once.

```oof
f := thread::spawn {
    mut i64 rounds = 0
    while !thread::cancelled() { rounds += 1 }
    rounds
}
f->cancel()
```

Why not stop the task from outside? A thread that is stopped at an arbitrary instruction may be in the middle of a
`lock` block: the lock would never be released, so every other task that needs it would wait forever; an update such
as `c += 1` might be half done, leaving the shared value inconsistent; and the destructors of the task's values would
never run. Each of these breaks a guarantee of the language — freedom from data races, freedom from deadlocks, memory
safety — so a task only stops at a point it chooses, where all its blocks are closed.

The flip side: a task that never checks `thread::cancelled()` cannot stop early, and cancelling it waits for all of
its work, exactly like a join. *Preview, not in a released version yet:* the compiler warns about such a `cancel`
(warning `cancel_without_check`, see [Warnings](../../compiler-reference/book/warnings.html)) when it knows every
task the future may belong to (the future comes from a `thread::spawn` in the same function) and none of them, nor
any function they call, calls `thread::cancelled()` or joins or cancels a task (a join passes the cancellation on,
so the joined task might check it). Code the compiler does not follow (a call through a function value, an `extern`
function, a future passed in as a parameter) counts as checking, so the warning raises no false alarms:

```oof
use std.thread

sync u64 counter = 0

u0 work() {
    for _ in 0..100000 { lock counter as mut c { c += 1 } }    // never checks `thread::cancelled()`
}

u8 main() {
    workers := for _ in 0..4 { thread::spawn work() }
    for w in workers { w->cancel() }    // warning: this `cancel` waits for the task to finish, like a `join`
    0
}
```

Checking in the loop (`if thread::cancelled() { break }`) lets the cancel stop the workers early; if waiting for
them is what is meant, `join` says so.

### Structured tasks

Tasks are *structured*: a future whose task uses variables of the enclosing function by link cannot be moved out of
the scope that owns those variables — it must be joined or cancelled there, so the task never outlives what it links
to. Instead of joining it itself, the scope may pass the future to a function that joins it (*since 0.0.7*): a
function *joins* a future parameter if every use of it is `join`, `cancel`, or passing it on to a function that joins
it (also to itself, recursively); when such a call returns, the task has finished.

```oof
u0 finish(Future[u0] f) { f->join() }

mut point := Point(23, 56)
f := thread::spawn { point.x += 1 }
finish(f)                             // joins the task
point.x += 1                          // fine: the task has finished
```

Such futures may also be collected in an array literal or pushed onto a growable array declared in the scope, if
the array is only pushed to and finally consumed by a `for` loop that joins (or cancels) its elements
(*since 0.0.7*). Since an array of futures must be empty when its scope ends, every task has finished then. The same
holds for a task that copies a link to `sync` storage (`&sync T`, `&mut sync T`): the link may point to a local `sync`
variable, so the future must be joined or cancelled in the scope of the link variable; while the task runs, the copied
link is counted like any other stored link. A future whose task only uses copies of values without links, moved
(isolated) values and `sync` globals may be moved and returned freely.

A [collecting `for` loop](expr/control-flow.md#collecting-loops) that initializes such a local collects the futures
the same way (*Preview*): it builds a growable array and moves the value of each iteration into it, exactly like a
`push`, so the array obeys the same rules — it is only consumed by a `for` loop that joins (or cancels) its
elements, and it must be empty when its scope ends. Filters (an `if` without `else`), nested blocks and `match` arms
in the body collect alike:

```oof
[i64] data = [3, 1, 4, 1, 5, 9, 2, 6]
workers := for i in 0..8 {
    if i % 2 == 0 { thread::spawn { data[i] * 2 } }   // four tasks reading `data` by link
}
mut total := 0i64
for w in workers { total += w->join() }              // every task has finished: total is 28
```

Using the loop's value in any other way — returning it, storing it in a field, passing it to a function — is an
error, as for a pushed-to array; so is a task that uses a variable of the loop's body by link, since that variable
ends with its iteration.

### Executors

*Preview, planned for 0.1.0 (D232).* An executor runs tasks on threads it owns; `executor.spawn { .. }` (or
`executor.spawn f(x)`) gives the task to it instead of starting a thread. `std.thread` has two, both values of
ordinary types that may be stored in immutable globals and used by link inside tasks:

- `thread::serial()` gives a `Serial`: one thread that runs the tasks given to it one after another, in the order
  they were spawned — for work that must not run at the same time, or output that must stay in order;
- `thread::pool(n)` gives a `Pool` of `n` threads that take the tasks from one queue, in the order they were spawned
  (`thread::pool(0)` panics).

```oof
tp := thread::pool(4)
mut parts := new [Future[i64]]
for k in 0..16 { parts.push(tp.spawn sum_chunk(&data, k)) }
mut total := 0i64
for p in parts { total += p->join() }
```

Dropping an executor (implicitly, at the end of its scope) never blocks: its threads finish the queued tasks and end.
Every task of an executor starts with fresh thread-local globals (`@tls`), as a task on a thread of its own does.

*Joins make progress (D183, leapfrogging).* A join of a pool task that has not started yet does not wait for a free
thread of the pool: the joiner claims the task, which then starts at once on a thread of its own. A joiner only ever
helps with the task it waits for, never with other queued tasks (helping with arbitrary tasks can deadlock). So tasks
may spawn and join tasks of the same pool, even of a pool of one thread, without starving it.

*A task of a serial executor must not wait (D45).* It holds its executor like a lock: a task it waited for might be
queued behind it on the same executor, and would never start. A `join` or `cancel` in such a task is a compile error,
and so is a call of a function that may wait; where a function that waits is reached otherwise (through a function
pointer), the deadlock check `D` before the wait panics. Spawning from a serial task is fine.

### What a task may use

A spawned block may use the variables of the enclosing function. How a variable may be used determines what the rest
of the function may do with it while the task runs:

| Use inside the task | Requirement | While the task runs |
|---|---|---|
| any use of a copy value (copy type without links), except `&x` / `&mut x` | `x` is not written | nothing |
| move of a value (incl. owners) | the value must be **isolated** (see below) | the variable is moved-out |
| read through `x` or `&x` | — | the enclosing code may read `x` but not write it |
| write through `x` or `&mut x` | `x` is a mutable place | the enclosing code may not access `x` |
| a `sync` variable | — | both sides access it in `lock` blocks |

The restrictions in the last column are implemented as [held views](hbc/links-views.md#held-views) that the task
holds on the storage roots it uses, from its start until it is joined. An access by the enclosing code that conflicts
with them is a compile error if it definitely happens while the task runs (the future is live and the access is
in the same function), and otherwise a runtime check `A` that panics.

A value that stores mutable links (`&mut T`, `[]mut T`, also inside objects it owns) is always used as if it were
written: a shared view would not protect the targets of those links, since the enclosing code could read such a
link out of the value and write through it while the task reads the same storage. A task that only reads a
doubly linked list with a `&mut` link to its tail therefore holds an exclusive view on the list, and the enclosing
code may not read it until the future is joined.

```oof
mut acc := Acc(5)
p := thread::spawn {
    &Acc a = &acc                 // links to `acc`: a shared view on it
    a.total * 2
}
acc.total = 7                     // error: `acc` cannot be written here: a running task reads it
i32 r = p->join()
acc.total = 7                     // fine: the task has finished
```

How a variable is used is decided by its uses in the block: a value that is moved (or a part of it) is moved; a
variable that is assigned to or linked mutably is used for writing; any other use (reading a field, linking
immutably, iterating over it) is a read.

*Copy values are captured by value* (*since 0.0.5*): a task gets its own copy of every variable of a copy type
without links that it uses, taken when it starts, also where the block reads it in place (prints it, reads a field,
calls a method on it). Such a task does not depend on the scope of the variable, so its future may be returned:

```oof
Future[u0] worker(u8 id) {
    thread::spawn { io::println(f"worker {id}") }    // `id` is copied into the task
}
```

Writing a copied variable inside the task is an error, since the enclosing code would not see the write:

```oof
mut count := 0
p := thread::spawn { count += 1 }    // error: `count` is a copy captured by the task: writes inside the task
                               // would not be seen outside
```

A local copy (`mut c := count`) changes a value inside the task only; state shared with the enclosing code is
declared `sync` and written in `lock` blocks. A task uses a copy value by link only where it links to it
explicitly (`&x`, `&mut x`, `with`, `for v in &x`); the enclosing code is then restricted as for any other variable
used by link, and the future is structured. The links the compiler inserts for method receivers and comparisons
do not count as explicit.

A task's view covers the whole storage the variable owns, not only its own storage root: while a task uses a
variable, accesses to objects it owns (through owners and growable arrays) are checked against the view on the
variable, and so is creating a link into them (`&` counts as a read, `&mut` as a write). The task itself and the
functions it calls access the storage freely.

#### Views of tasks

*Preview (D243), not in a released version yet.* The view a task holds on a variable it uses by link protects the
task: it keeps the enclosing code (and every other task) away from the variable while the task runs. The task's
own accesses through that link are exactly what the view is for, so they need no check, also in the functions the
task passes the link to:

```oof
u0 adapt(&mut usize x) { for i in 0 .. 20 { *x += i } }    // 0 checks

u8 main() {
    mut usize n = 300
    p := thread::spawn adapt(&mut n)        // also `thread::spawn { adapt(&mut n) }` and `pool.spawn adapt(&mut n)`
    p->join()
    0
}
```

The compiler proves this per link parameter from the calls it sees: the accesses through a parameter need no check
for views of other code if every call passes either a link to a variable of the caller that no view of the caller
covers at the call (no `lock` block or match arm around it, no running task the caller started with a link to it),
or a parameter of the caller for which the same holds; a task start counts as such a call, judged before the task
registers its own view. The checks stay where this is not known:

- a function that is also called with a link that a running task may hold a view on (`adapt(l)` where `l` may link
  to a variable another task uses), or through a function pointer the compiler does not resolve;
- accesses through a second link (a link stored in the target, an owner, a growable array's elements);
- links with several possible origins (assigned on several paths).

The task's other accesses (to storage it creates or reaches through further links) are checked only against the
views that may be held where it is started, as for a called function ([Which accesses are
checked](hbc/links-views.md#which-accesses-are-checked)): no `lock` block or match arm of another thread can hold
a view on storage the task reaches unless the starting code held it at the start.

A call that *definitely* passes a link to a variable a running task holds a view on is a compile error, like the
direct access, when the callee (or a function it passes the link to) accesses the variable through it in a way
that conflicts with the view:

```oof
&mut usize l = &mut n
p := thread::spawn adapt(&mut n)
helper(l)          // error: the link `l` to `n` cannot be passed to `helper` here: a running task uses `n` until
                   // its future is joined (labels: where `l` was taken, the task start, the write in `helper`)
p->join()
```

A task cannot use a copy of a link (a link variable, or a value containing links) other than a link to
shared-mutable storage: the link could reach storage of the enclosing code that no view protects. Use the linked
variable itself, which the task then uses by link, under a view.

### Isolation

A value moved into a task is *isolated* if no link from outside points into the value or into anything it owns, and
no link inside it points to storage outside of it (except to `sync` storage and to immutable static data). Links between
objects inside the value — including cycles — are allowed. A `mut` variable can therefore be moved into a task
only if no link to it exists. The same holds for the objects owned by a variable a task uses by link: no link from
outside may point into them (links into the variable's own storage are allowed: the task's view protects it).
While other tasks that read the variable run, the check does not count links from outside at all: their shared
views already rule out mutable links into its objects (they were checked when the first of them started, and writes
through the variable conflict with the views since), so such links can only read. A new task that reads the
variable is not disturbed by them; a new task that writes it is refused before, by the access check of its mutable
link, which conflicts with the readers' views. Counting the links would make the start fail or pass depending on
whether a running reader holds a link at that moment.

Isolation is proven statically where possible: when the value's type stores no links (except to shared-mutable
storage) and owns no objects of a type that any link of the program points into; or when the value is a variable
that is *sealed* where it is moved into the task (*preview, D183*): it got a fresh value
— one without links that nothing links into, or the result of a function that returns only such values or sealed
variables of its own — and since then only functions that keep it sealed were given a link to it, while no link
into its objects is left in another variable. A function keeps its link parameter sealed if every link it stores
through the parameter points into objects the parameter's target owns (among them the objects the function moves
there), it keeps no such link elsewhere, moves no object away, and has no other parameter with links or owners.
`push_back` of the list below is such a function, so the list needs no check. *Preview:* a variable used by a
task for reading is isolated as well if the only links into its objects can be those of other running tasks that
read it, each [bounded by its join](hbc/lifetime.md#tasks-bounded-by-their-join), and no task that writes it can
have been started before: the check does not count the links of running readers, and once they are joined, their
links have ended. Otherwise isolation is checked when the
task starts, and the check is listed in the report with the code `T`: the check visits the value's ownership
subtree, discounts the links between its objects, and fails if a counted link from outside points into it or one of
its links points outside.

```oof
mut l := List::empty()                 // a doubly linked list: `prev` links point into the list itself
for i in 1..=100 { l.push_back(i) }
p := thread::spawn {
    mut list := l                      // moved: isolated, the internal links are fine
    list.push_back(1000)
    list.sum_backwards()
}
```

## Shared variables

```oof
sync i64 counter = 0
sync stats := Stats(0, 0)
```

*Preview; D244 replaced the modifier `smu` (shared-mutable) by `sync`.* The modifier `sync` declares a *shared*
variable: storage that several tasks may use at the same time, read and written in `lock` blocks. Its storage
carries a reader-writer lock. A `sync` variable is always writable (through its lock); `mut sync` is an error with
the fix to remove `mut`, and immutable data needs no `sync` at all: several tasks read it through plain `&T` links,
without locks.

`sync` is also part of the types of links and owners, and there `mut` says, as everywhere, whether they may write:

| Type | Gives | Created by |
|---|---|---|
| `&sync T` | read locks (`lock l as v`, also written `lock *l as v`) | `&x` of shared storage |
| `&mut sync T` | read and write locks (`lock l as mut v`, also written `lock *l as mut v`) | `&mut x` of shared storage |
| `*sync T` | read locks on the object it owns | `new` where a `*sync T` is expected |
| `*mut sync T` | read and write locks on the object it owns | `new` where a `*mut sync T` is expected |

So a call shows whether the callee may write shared storage, like for any other storage: `add(&mut counter)` lends
`counter` for writing, `show(&counter)` for reading only. `&mut sync T` converts to `&sync T`, never the other way
round.

```oof
use std.io
use std.thread

u0 adapt(&mut sync usize x) { for i in 0..20 { lock *x as mut xl { xl += i } } }
u0 show(&sync usize x) { lock *x as v { io::println(f"{v}") } }

u8 main() {
    sync usize n = 300
    f1 := thread::spawn adapt(&mut n)          // lends `n` for writing
    f2 := thread::spawn adapt(&mut n)
    f1->join()
    f2->join()
    show(&n)                                    // lends `n` for reading: prints 680
    0
}
```

A shared place can only be accessed inside a `lock` block; a plain link `&T` to it cannot be formed. The mistakes
are compile errors with fixes:

```text
error: cannot lock this place for writing: it is reached through the read-only `&sync usize`
  hint: take a writable link: `&mut sync usize x`
error: this link lends the shared storage for reading only, but `&mut sync` is expected
  hint: lend it for writing: `&mut n`
error: `smu` is now written `sync`             (`&smu T` becomes `&mut sync T`, `*smu T` becomes `*mut sync T`)
```

Read locks are shared: several tasks that hold a read lock on the same storage run at the same time, and a writer
waits until they are done (see [Implementation](#implementation)). Pure readers therefore never wait for each other:
a read lock waits only for a writer that holds the lock or arrived before it. The deadlock rules below apply to every
lock, read or write. A
`*mut sync T` or `&mut sync T` stored inside a frozen value (reached through `*T` or `&T`) still gives write
locks: the lock, not the place holding the owner or link, protects shared storage
([Frozen values](types/indirection.md#frozen-values)).

Shared storage holds no links to other storage (only values, owners and `&sync` / `&mut sync` links): any thread
could follow such a link under the lock and reach storage that no view protects. Tasks use shared variables of the
enclosing function by link (`&mut sync`); shared globals are used directly. Struct fields cannot be declared `sync`
yet (see [Open points](#open-points)).

### Why `sync` is a modifier, not a wrapper type

Rust shares mutable data between threads with library types: the marker trait `Sync` says that a type may be
shared, and a wrapper such as `Mutex<T>` or `RwLock<T>`, usually inside an `Arc`, holds the data and its lock. The
wrapper fixes the granularity of locking in the type. In oof, only the storage is declared shared, and how finely it
is locked is chosen where it is used.

Only the root is declared `sync`. Inside a read lock on it, any place within can be locked further
([Hierarchical locks](#hierarchical-locks), *preview*), so several tasks write different parts at the same time:

```oof
struct Stats(u64 hits, u64 misses)
struct Player([char] name, Stats stats)
struct World([Player] players)

sync World world = ..

u0 score(&mut sync World w, usize i) {
    lock *w as r {                                  // read lock: the structure stays as it is
        lock r.players[i].stats as mut s {          // write lock on one player's statistics
            s.hits += 1
        }
    }
}
```

```rust
struct Stats { hits: u64, misses: u64 }
struct Player { name: String, stats: Mutex<Stats> }    // a lock in every element
struct World { players: Vec<Player> }

fn score(w: &Arc<RwLock<World>>, i: usize) {
    let r = w.read().unwrap();
    r.players[i].stats.lock().unwrap().hits += 1;
}
```

- **Granularity at the use site.** In Rust, locking per player means changing the type of `Player` (and every
  function that uses it) and paying for a lock in each element, also where it is never shared. In oof, `World` stays
  an ordinary type with an unchanged layout: the inner locks live in a side table of the root, created on demand.
- **The structure is guaranteed.** While the outer read lock is held, no task can add or remove players, so the
  place `r.players[i]` stays valid while different tasks write different players' statistics.
- **A checked lock order.** Inner locks may only be taken on places inside a held one, in tree order, and siblings
  only together in one `lock` block, so the compiler proves that the locks cannot deadlock.

The other advantages already hold today:

- **Nothing to build or unwrap**: no wrapper to construct and no `.lock().unwrap()`; outside of `lock` a shared
  variable cannot be named, so a forgotten lock is a compile error.
- **No reference counting** for locals: tasks are joined before the variables they use go away, so a task uses a
  `sync` local by link, where Rust needs an `Arc` (or `thread::scope`).
- **Reads and writes visible at the call**: `show(&n)` lends `&sync T` (read locks only), `adapt(&mut n)` lends
  `&mut sync T`; every holder of a `&Mutex<T>` may write.
- **Locks the compiler sees**: `lock` is syntax, so the compiler proves deadlock freedom (D45), acquires the locks
  of one block together, erases locks that are never contended and turns one-word accesses into atomic operations
  ([Locks that cost nothing](#locks-that-cost-nothing)).
- **No poisoning**: a panic inside a `lock` block ends the program in a controlled way (with its error trace), so
  no thread ever sees half-updated data and no lock result needs checking.

## Lock blocks

```text
lock_block  = "lock" lock_target { "," lock_target } block ;
lock_target = place "as" [ "mut" ] identifier ;   // see Links and views
```

```oof
lock counter as mut c {
    c += 1
}
lock stats as s {
    io::println(f"{s.hits} hits")
}
lock from as mut a, to as mut b {       // both locks are acquired together
    a.balance -= amount
    b.balance += amount
}
```

`lock x as v` holds a shared (read) view of `x` for the duration of the block, `lock x as mut v` an exclusive (write)
view. Inside the block the place is accessed through the binding, which denotes the locked place itself (`c += 1`,
`s.hits`, `&s` act directly on it).

- On `sync` storage, a lock block acquires the storage's reader-writer lock and **waits** if another thread holds a
  conflicting lock. Locks taken by one block are acquired together, in the [lock order](#nested-locks), so that
  two blocks locking the same places in a different order cannot deadlock each other (see
  [Deadlock freedom](#deadlock-freedom)).
- Acquiring a lock that the *same* thread already holds can never succeed; it is a compile error or, if it cannot be
  detected statically, a panic.
- The targets of one block are **different storage**, unless the block only reads them (see
  [Targets are distinct](#targets-are-distinct)).
- On ordinary storage (not `sync`), a lock block is a [held view](hbc/links-views.md#held-views): conflicts are rejected
  statically or panic, they never wait.

**A link to shared storage locks its target** (*since 0.2.8, preview*, D-2026-12-22b). A target whose type is a link to
`sync` storage (`&sync T`, `&mut sync T`) — a parameter, a variable (also a `mut` one), a field holding such a link —
locks the storage the link points to: `lock l as v` is `lock *l as v`, and both forms are valid. The link variable
itself is never locked: it is local to its task, so a held view of it would exclude nothing. This holds in
multi-locks (`lock a as x, l as mut y`) and for the lock order and the deadlock rules, exactly as for `*l`:

```oof
use std.io
use std.thread

sync u1 stdout_lock = false

u8 main() {
    f := (u32 max, u8 w, &mut sync u1 l) => {
        for i in 0..max {
            lock l as mut _sl { io::println(f"num[{w}][{i}]") }  // locks `stdout_lock`: whole lines
        }
    }
    f1 := thread::spawn f(1000, 1, &mut stdout_lock)
    f2 := thread::spawn f(1000, 2, &mut stdout_lock)
    f1->join()
    f2->join()
    0
}
```

A write lock (`as mut`) needs a writable link: through `&sync u1 l` it is an error (*cannot lock this place for
writing: it is reached through the read-only `&sync u1`*) that labels the parameter and offers the fix
`&mut sync u1 l`.

A lock acquisition on `sync` storage may wait (code `K`); since the program writes it, the report lists it only with
`--report=all` (*since 0.0.7*, see [The instrumentation report](hbc/report.md#explicit-operations)).

**Links do not leave the block.** A link or slice taken through the binding of a lock block on `sync` storage
(read or write lock) lives only as long as the block: after it, other threads may write the storage, so a later use
of the link would race with them. This holds for links derived further (fields, elements, slices, links returned by
methods given the binding, links of an inner `lock` block or match arm on a place behind the binding) and wherever
the link is put: a variable declared outside the block, a field, a growable array, an optional or a struct value
that outlives the block, the result of the function, storage a parameter gives access to, a function that may keep
its argument, or a task. Each of these is a compile error, checked statically in every mode: a runtime check could
not catch it, since an access check on shared storage passes while *any* thread holds a read lock. Values copied
out of the block are fine (*Preview*, fixes an unsound case):

```oof
struct Totals([i64] v, i64 n)

u0 peek(&sync Totals w) {
    mut &i64 keep = &0
    lock *w as r {
        keep = &r.n                 // error: a link into the storage locked as `r` outlives its `lock` block
    }
    io::println(f"{*keep}")         //        (`keep` is used here, after the lock is released)
}

u0 peek_fixed(&sync Totals w) {
    mut i64 keep = 0
    lock *w as r { keep = r.n }     // copy the value out
    io::println(f"{keep}")
}
```

Links read *from* shared storage (the `&sync` / `&mut sync` links it may hold) are values like any other and may
leave the block: using them needs a lock of their own. The analysis tracks links through the transfer functions of
the lifetime analysis; where it cannot tell whether a link came from the binding, it assumes so and rejects.

**Values that move in are unlinked.** *Preview, fixes an unsound case.* The same race would arise the other way
round: a link taken *before* a value moves into `sync` storage would still reach the value afterwards, without the
lock. So a value that owns heap storage (a growable array, an owner, a struct with such fields) may move into `sync`
storage only while no link points into what it owns. The rule covers every way in: an assignment or `push` through
the binding of a `lock` block (also `replace` and `swap`), a function that is lent the binding for writing and given
the value, the first value of a `sync` variable, and the value of a new object behind a `*sync` owner. Values that
own no heap storage are copied or moved as bytes; no link can follow them.

```oof
struct Data([i64] items)
sync Data shared = Data(new [i64])

u0 publish() {
    mut [i64] y = [1, 2, 3]
    l := &y[0]
    lock shared as mut d { d.items = y }   // error: moving `y` into the `sync` storage locked as `d`,
    io::println(f"{*l}")                   //        but `l` may still link into it and is used afterwards
}

u0 publish_fixed() {
    mut [i64] y = [1, 2, 3]
    first := y[0]                          // copy the value; a link that is not used again has ended
    lock shared as mut d { d.items = y }
    io::println(f"{first}")
}
```

The compiler proves the rule with the lifetime analysis: a value built where it is moved, or whose links have all
ended, needs nothing. A link variable that still points into the value and is used later is a compile error, as
above. Where the analysis cannot tell — the value is a parameter and the callers may still link into it, or links
into it may be stored in other objects — an isolation check `T` stays: it reads the link counts of the storage the
value owns when the value moves, panics if one is not zero, and is listed in the
[report](hbc/report.md) like every check. A function that is lent locked storage for writing — it is given a
mutable link into it, or a value that holds such a link (`put(&mut holder, y)` with a `holder` built from
`&mut d.items`) — gets its value arguments (and the targets of its other `&mut` arguments, out of which it could
move values) checked at the call;
if it could move in a value that the caller cannot check — one it reaches through links stored in its arguments —
the call is a compile error.

The storage of two `lock` blocks counts as different storage here, since the blocks release it at different times.
A value that moves from the storage of an outer block into that of a block inside it (`lock a as mut x { lock b as
mut y { swap(&mut x.items, &mut y.items) } }`) is checked like a value from outside: a link of the outer block
into it would still be used after the inner block has given up its lock. The bindings of one block (`lock a as mut
x, b as mut y { ... }`) hold their storage together, so values move between them freely.

**No checks for the lock.** *Preview.* Because of these rules, every access to `sync` storage holds its lock, and the
compiler inserts no runtime check for it, also not with `--hbc=full`; the runtime does not record which thread
holds a lock either. (The compiler's concurrent test programs run under ThreadSanitizer instead, see [Testing the
compiler](../../compiler-reference/book/testing.html).) Such storage can only be reached through the binding of a `lock` block on
it (a `sync` place or an `&sync` link offers nothing else), and every link derived from the binding ends in the block,
in the thread that holds the lock. So an access through such a link — in the block itself, or in a function it
calls, which cannot keep the link — runs while the lock is held, whoever else calls that function. A read lock only
gives `&` links, which cannot write, and the binding of a [frame](#hierarchical-locks) only names inner places. A
method can therefore be shared between plain values and locked ones at no cost:

```oof
struct Cfg(u64 limit)
impl Cfg { u64 .limit() { this.limit } }     // no check, although a caller calls it in a `lock` block
sync Cfg G = Cfg(5)

u8 main() {
    c := Cfg(3)
    mut u64 n = c.limit()
    lock G as g { n += g.limit() }
    if n == 8 { 0 } else { 1 }
}
```

**The locked storage is the block's.** *Preview.* For the same reason, no link into the heap storage of a `sync`
variable exists when its write lock is acquired. A block that holds the variable for writing therefore changes it
like a local of its own: growing an array, overwriting an owner or moving a value out needs no lifetime or
relocation check unless a link of the block itself is in the way
(see [Storage locked for writing](hbc/lifetime.md#storage-locked-for-writing)).

An access that may conflict with another view — a `lock` block on ordinary storage, a match arm that binds in place,
a running task — keeps its check, which looks at those views only: it never reads the lock state of `sync` storage,
so the blocks on storage it may reach can still lose their locks (see [Locks that cost
nothing](#locks-that-cost-nothing)).

### Targets are distinct

*Preview, fixes an unsound case.* A block locks each storage once, however many of its targets name it. If two
targets were the same storage and the block could write it through one of them, their bindings would alias: two
`mut` bindings, or a `mut` and a read-only one, to the same value. The targets of a block must therefore be
different storage, unless both bindings only read (`lock x as a, x as b` is allowed, and so are two `&sync` links
to the same storage locked for reading; a binding whose block takes [inner locks](#hierarchical-locks) through it
counts as writing).

- Naming the same storage twice is a compile error: ``error: `total` is locked twice by this `lock` block, which
  may write it``.
- Targets reached through links may be the same storage only at run time. The compiler proves them distinct
  where it knows what they point to: variables named directly, links to different local variables, a local
  variable and storage of the callers or the heap, storage of different types. Otherwise the block gets an access
  check `A` before it acquires anything: it compares the targets and panics if two of them are the same. The check
  is listed in the report with the pairs it compares.

```oof
u0 transfer(&mut sync Account from, &mut sync Account to, i64 amount) {
    lock *from as mut a, *to as mut b {     // A: `*from` and `*to` must be different accounts
        a.balance -= amount
        b.balance += amount
    }
}

sync Account x = Account(10)
sync Account y = Account(0)
lock x as mut a, y as mut b { .. }          // two variables: nothing to check
transfer(&mut x, &mut y, 3)                 // passes
transfer(&mut x, &mut x, 1)                 // panics: two targets of the `lock` block are the same storage
```

The check runs before the locks are taken, so a failing block holds nothing, and the [lock order](#nested-locks)
is as before: the distinct targets are acquired together in the order of their keys. A function that must accept
the same storage twice compares the links first (or takes one link) and locks once.

## Hierarchical locks

*Preview (D142), planned for 0.1.0.* A `lock` block that holds shared storage for reading can lock places inside it
further, through its binding: these *inner locks* let several tasks write different parts of one shared value at
the same time, while the outer lock keeps its structure — the lengths of its arrays, which object is where — as it
is.

```oof
struct Stats(u64 hits, u64 misses)
struct Player([char] name, Stats stats)
struct World([Player] players)

u0 score(&mut sync World w, usize i) {
    lock *w as r {                                  // the outer lock
        lock r.players[i].stats as mut s {          // an inner write lock on one player's statistics
            s.hits += 1
        }
    }
}

u0 join_game(&mut sync World w, [char] name) {
    lock *w as r {
        lock r.players as mut ps {                  // the array itself: no player is locked meanwhile
            ps.push(Player(name, Stats(0, 0)))
        }
    }
}

u0 score_everyone(&mut sync World w) {
    lock *w as r {
        lock r.players as ps {                      // the array stays as it is ...
            for i in 0..ps.len {
                lock ps[i].stats as mut s { s.hits += 1 }   // ... while the players are written one by one
            }
        }
    }
}
```

Tasks that run `score` for different players hold their inner locks at the same time; `join_game` waits until no
player is locked, and every `score` waits while it pushes. An inner lock on a place conflicts with the inner locks
of other tasks on the same place, on places inside it and on places around it: `lock r.players[0] as mut p` and
`lock r.players[0].stats as s` wait for each other, `lock r.players[0] as mut p` and `lock r.players[1] as mut q` do
not.

The rules:

- **Inside the held place.** An inner lock is taken on a place reached through a binding of the *innermost*
  enclosing `lock` block — by fields, elements, optional payloads and the targets of owners, not through a link to
  other shared storage (that is a lock of its own, see [Nested locks](#nested-locks)). A thread therefore holds at
  most one lock per level of the value, and nests them from the outside in.
- **Siblings together.** Places next to each other are locked in one block, which takes them together:
  `lock r.players[i] as mut a, r.players[j] as mut b { .. }`. They must not overlap (a block that locks `r.v[i]`
  and `r.v[j]` with `i == j` panics), and they are reached through the same growable arrays, owners and optionals:
  they differ only after the last of them.
- **Parts, not the whole.** An inner lock through the binding of a block that holds its place for reading locks a
  part of that place, never the place itself: inside `lock players as ps { .. }`, `lock ps[i] as mut p` is an inner
  lock, `lock ps as mut q` is an error. The read lock keeps the structure of its place as it is for every task that
  holds it at the same time; to change the place as a whole, lock it for writing: `lock players as mut ps`.
- **What the outer block may read.** A read lock whose inner locks write — directly or in blocks nested in them —
  is a *frame*: other tasks write parts of the value while it is held. Its binding (and the binding of every inner
  read lock in it that locks further) is only used to name the places of inner locks, and for the length of the
  growable array it holds itself (`ps.len` above, but not `r.players.len`), which nobody else can change meanwhile:
  the root itself only changes under a write lock of the root (it is never an inner lock, see above), and an array
  inside it only under an inner write lock on it, which waits while an inner lock holds the array. To read anything
  else, lock it: `lock r.epoch as e { .. }`, `lock r.players as ps { n := ps.len }`.
- **Writes need the right to write.** An inner write lock changes its place, so the root must be lent for writing
  (`&mut sync T`, `*mut sync T`, or a `sync` variable): under a `&sync T` every inner lock reads. Nor may a
  read-only owner `*T` on the way to the place freeze it — also not on the way to the place of an enclosing inner
  read lock.
- **Links stay inside.** Links taken through the binding of an inner lock end with its block, like those of every
  `lock` block.
- **Guards inside the block.** What a block reads under its lock stays as it is until the block ends, also while
  it takes inner locks: other tasks cannot resize the array an inner lock holds. A test of an index against the
  length inside the block therefore proves the index of the inner locks in it, and no bounds check remains:

  ```oof
  u0 reward(usize i) {
      lock world as w {
          lock w.players as ps {
              if i < ps.len {                     // the read lock keeps the length fixed ...
                  lock ps[i].stats as mut s {     // ... so `ps[i]` needs no bounds check
                      s.score += 10
                  }
              }
          }
      }
  }
  ```

  A test before the block, or in an earlier `lock` block, does not hold inside it — other tasks may change the
  length in between — and nor does a precondition (the report suggests the test inside the block instead,
  [missing preconditions](hbc/report.md#missing-preconditions)).
- **Write locks need no inner locks.** Under a write lock (`lock world as mut w`) the whole value is the block's;
  inner `lock` blocks on places inside it are [held views](hbc/links-views.md#held-views) as on other storage.
  Likewise, under a read lock whose inner locks all read, nobody writes the value, and its inner locks cost nothing.

The mistakes are compile errors:

```text
error: cannot write `ps[i].stats.hits` here: it is only locked for reading
note: this block locks `r.players` only for reading
hint: lock just the part you change for writing: `lock ps[i].stats as mut s { s.hits += 1 }`
hint: or lock all of `r.players` for writing: `lock r.players as mut ps`

error: `r.players[1]` is not inside the place the innermost `lock` block holds
note: this block holds `r.players[0]` until its end
note: locks inside `sync` storage are nested in tree order: each one inside the place of the innermost
      `lock` block, so that tasks never wait for each other in a cycle
hint: lock the places together in one block: `lock r.players[0] as .., r.players[1] as .. { .. }`

error: `r` cannot be used here: other tasks may write parts of what it locks
hint: lock what is read here in an inner block: `lock r.epoch as v { .. }`

error: cannot lock all of `ps` inside the block that holds it for reading
note: this block holds `players` for reading: other tasks hold it at the same time
hint: lock all of `players` for writing: `lock players as mut ps`

error: `r.v[0].hits` overlaps `r.v[0]`, which the block locks as well
error: a `lock` block cannot lock places inside `sync` storage together with other storage
error: the places of this `lock` block are found through different storage (`r.players[0].scores`)
```

**Deadlock freedom.** Tasks that use inner locks cannot deadlock: a thread that waits for an inner lock holds only
locks around the place it waits for, every thread that holds a lock on a place itself never waits, and the place a
waiting thread asks for lies deeper in the value than the place of every thread it waits for — so no thread can
wait for itself through others. A block's inner locks come right after its root in the [lock order](#nested-locks).
The argument is mechanised for the side table (`oof-cc-research`, hierarchical locks).

**Cost.** The inner locks live in a *side table* of the root, created on demand: the layout of `World` does not
change, and a value that is never locked inside costs nothing. An inner `lock` block takes one table operation for
each growable array, owner or optional it reads on the way (an *intention mark*: it keeps others from changing what
the block reads until it ends) and one for its targets, and one to release them. Like every lock, they are written
by the program and listed only with `--report=all` (D141).

## Deadlock freedom

Safe oof code cannot deadlock. This follows from two rules:

> **A thread never waits for a task while it holds a lock, and it acquires locks only in the lock order.**

Waiting for a task means joining or cancelling a future. Consequently, inside a `lock` block on `sync` storage

- no future may be joined or cancelled; a `context` started inside the block must therefore be joined after it, so
  its future must not capture links to variables local to the block;
- further locks on `sync` storage may be acquired only if they come *after* every lock held in the
  [lock order](#nested-locks) (*preview, D142*; before, no nested lock was allowed at all) — in particular, the same
  storage cannot be locked again;
- no function may be called that may do what the block itself may not.

```oof
sync Account from = ..
sync Account to = ..

lock from as mut a {
    lock to as mut b { .. }        // ok if no code nests them the other way round (see Nested locks)
}
lock from as mut a, to as mut b {  // always ok: both locks are acquired together, in the lock order
    a.balance -= amount
    b.balance += amount
}
```

### Code that must not wait

The rules above keep a thread from waiting *while it holds a lock*. Some code must not wait at all: an interrupt
handler, a callback of a real-time loop. `@nowait` (*since 0.0.13 (preview)*, D170) on a function states that
neither it nor anything it calls blocks: no `lock` block that still acquires a lock after the analysis (blocks that
are erased or atomic do not wait, see [Locks that cost nothing](#locks-that-cost-nothing)), no join or cancel, no
task start and no blocking system call. The compiler checks it through the call chain; see
[Capabilities](items/capabilities.md).

```oof
sync i64 ticks = 0

@nowait
u0 tick() { lock ticks as mut t { t += 1 } }   // one access to a one-word global: atomic, never waits
```

### Nested locks

*Preview (D142, D183).* Locks on shared-mutable storage are acquired in one global **lock order**. Two threads that
both acquire their locks in this order can never wait for each other in a cycle: the thread that holds the greatest
lock among them can always proceed. The order is fixed without annotations:

1. **`sync` globals named in `lock` blocks** come first. The compiler infers their order from the program: when a
   `lock` block on `b` runs while a block on `a` may be held — directly inside it, or in a function called there —
   then `a` comes before `b`. Globals that are never nested keep their declaration order.
2. **All other shared-mutable storage** — `sync` locals and objects behind `*mut sync` owners — comes after every global,
   ordered by its address, which the program does not control.

A `lock` block with several targets acquires them together in the lock order, so it never conflicts with the order.
Nestings that contradict each other form a **cycle**, which is a compile error naming every nesting on it:

```oof
sync i64 a = 1
sync i64 b = 2
u0 forward() { lock a as x { lock b as mut y { y += x } } }
u0 backward() { lock b as y { lock a as mut x { x += y } } }
```

```text
error: potential deadlock: `a` and `b` are locked in opposite orders
note: this `lock` block holds the lock of `a` until its end
note: `b` is locked here, while `a` is held
note: this `lock` block holds the lock of `b` until its end
note: `a` is locked here, while `b` is held
note: two threads that each hold one lock and wait for the lock the other one holds would wait forever, so locks
      are always taken in one order. For `sync` globals, the compiler checks that the whole program nests their
      `lock` blocks in the same order. For other `sync` storage (locals, objects reached through links) it cannot
      know which value a block locks (`from` and `to` may be swapped in another call), so such locks must be taken
      together in one `lock` block, which acquires them in a fixed order
hint: nest the `lock` blocks of these globals in the same order everywhere, or take the locks together in one block
      (`lock a as x, b as y { .. }`), which acquires them in the lock order
```

Locking a global while it is already held is the shortest cycle (`potential deadlock: `a` is locked while it is already held`):
the thread would wait for itself. Every nested acquisition gets a **lock-order check** `D`, which is

- **erased** where the analysis proves the order: the outer locks are named globals that come before the inner ones
  (or the inner one is other storage, which comes after every global), here or in every caller;
- a **compile error** where it is out of order on every path: a global locked while other storage is held (the global
  comes first), or two `sync` locals or `*mut sync` objects nested (their order is that of their addresses, so the nesting
  would deadlock by chance) — take such locks together in one block instead;
- **kept** where the order depends on data: a lock reached through a link (`lock *to as mut t`) may be any linked
  global or other storage, and a function may be called under different locks. The check compares the keys at run
  time and panics if the lock comes before a held one: a reported, reproducible failure instead of a rare deadlock.

```oof
sync i64 first = 1
sync i64 second = 2
u0 move_into(&sync i64 from, &mut sync i64 to) {
    lock *from as f {
        lock *to as mut t { t += f }   // D: the order depends on the links
    }
}
move_into(&first, &mut second)         // ok: `first` comes before `second`
move_into(&second, &mut first)         // panics in the check D: out of order
```

A call made inside a `lock` block on `sync` storage to a function that **may join** a task, or that may lock storage
that comes before a held lock, is a compile error as well (*since 0.0.6*, Q43). A function may do so if it does on
*some* path, or calls a function that may — directly or through a destructor that a destruction in it runs. The error
shows the chain of calls:

```text
error: potential deadlock: `outer` may lock `total`, but it is called while a lock that comes later in the lock order
       is held
note: this `lock` block holds a lock on `sync` storage that is not a global until its end
note: `outer` is called here
note: `outer` calls `maybe` here, which may lock `total`
note: `maybe` locks `total` here
hint: lock the global first: put this `lock` block around the other one, or take both locks together in one block
      (`lock a as x, b as y { .. }`), which acquires them in the lock order
```

A wait or lock directly preceded by `assume unlocked` (see [Assumptions](hbc/assume.md)) does not count: the program
states there that no caller holds a lock, and the assumption is checked at run time. Calls through function pointers
are not followed (neither for the errors nor for the inferred order); the checks in the functions whose address is
taken stay where the callers may hold locks. Like every other runtime check, `D` turns a potential deadlock into a
reported, reproducible failure at the point of the mistake, instead of a hang.

```oof
sync i64 total = 0
u0 add_one() { lock total as mut t { t += 1 } }
u0 apply(fn u0 () f) { f() }

sync i64 other = 0                      // a local `sync` variable, after every global in the lock order
lock other as mut o {
    add_one()              // error: `add_one` may lock `total`, which comes before `other`
    apply(add_one)         // the lock in `add_one` keeps its check `D`, which panics here
}
```

Joins must not form a cycle either: two tasks that each join the other's future would wait forever without
holding any lock. Futures therefore stay on the *spawn tree*: neither `sync` storage nor global variables may hold a
future (a compile error, also for futures inside the values or objects stored there). A future is held only by
local variables, parameters, results and the objects they own, so it moves only along calls, returns and captures,
from the code that started its task towards that code's own callers and tasks.

```oof
sync [Future[i64]] waiting = new [Future[i64]]   // error: `sync` storage cannot hold futures
@tls mut ?Future[i64] pending = none        // error: a global variable cannot hold futures
```

Because futures stay on the spawn tree, joins form a tree. A thread that holds locks never waits, so it always runs
until it releases them; every waiting thread therefore waits for a thread that makes progress, and the graph of
waiting threads can never contain a cycle.

The compiler checks the rules statically. Every join and cancel gets a deadlock check `D`, which is

- a compile error if a lock is held at the join on every path;
- erased if no lock can be held there and the function is never called while a lock may be held (directly, through
  other functions, or — for functions whose address is taken — through a function pointer);
- kept otherwise: it panics if the thread is about to wait while holding a lock.

Locks get the lock-order checks of [Nested locks](#nested-locks).

The guarantee assumes that lock blocks terminate; an infinite loop inside a lock block blocks all threads that wait
for the lock, as it would without locks.

## Global variables

A mutable global variable must be either thread-local (`@tls`, each thread has its own copy) or `sync`. No global
variable may hold a future (see [Deadlock freedom](#deadlock-freedom)). Globals may be initialized at run time
(*since 0.0.6*): the shared ones before `main`, destroyed after `main` returns; the `@tls` ones on every thread —
also the thread of each task — when it starts, destroyed when it ends. The initializer of a `@tls` global cannot
start a task. See [Global variables](items/globals.md#run-time-initializers).

## Locks that cost nothing

*Preview (D186), not in a released version yet.*

A `lock` block on `sync` storage is written by the program, but what it costs is decided by the compiler, per block
and per target:

- **No lock.** A target is *contended* if another `lock` block that may run at the same time on another thread locks
  storage that may be the same, and one of the two locks it for writing. A target that is not contended is not
  acquired at all: no other thread can be inside a conflicting block, so the acquisition would never wait and
  nothing would ever wait for it. Tasks are structured, so "may run at the same time" is a static question: a
  task runs from its start to the join of its future (and the thread of every task runs the initializers of
  the `@tls` globals when it starts). Storage that is set up before the first task starts,
  used by one task at a time, read by several tasks at once (read locks never conflict), or used after the
  joins needs no lock in those phases.
- **One atomic access.** A `sync` global of one machine word (an integer or `u1`) whose contended blocks all consist
  of one access needs no lock either: a read block that only computes on local variables works on a copy loaded
  once; a write block that assigns the variable once, computing the new value from the old one, constants and local
  variables (`c += 1`, `c = x`, `c = (c + t) % 1000`, `old := c` then `c = old * 2`), is a compare-and-swap loop
  around that computation. Such a block never waits. The option `--no-atomic-locks` keeps the locks of these blocks
  (an escape hatch for one version). Overflow and division checks fail exactly where they would under the lock;
  only, since a failing computation may be tried by several threads at once, a panic in it may be reported by more
  than one thread (the standard error output can differ from a run with locks, the standard output and the exit
  status do not).
- **A lock.** Every other target acquires the reader-writer lock.

```oof
sync i64 total = 0

u8 main() {
    for i in 0..1000 { lock total as mut t { t += i as i64 } }   // no task yet: no lock
    w := thread::spawn {
        for i in 0..1000 { lock total as mut t { t += 1 } }      // `main` waits in the join: no lock
    }
    w->join()
    lock total as t { io::println(f"{t}") }                       // the task has finished: no lock
    0
}
```

A task is live from its start until its future is joined or cancelled in the function that starts it (directly,
through an array of futures, or by a callee that joins its parameter). A task whose future leaves that
function — returned, stored, moved into another task — may run at any time, and every block it can reach keeps
its locks.

The block itself stays what it is for the language: the deadlock rule (D45) and the access rules are decided on
the blocks as written, whether or not they acquire something. A block whose locks are erased still counts as a held
lock for a deadlock check that remains in the program (as a counter only, it acquires nothing). Access checks and
view registrations never read the lock state, so they keep no lock.

With `--report=all` the summary says how the blocks are lowered, and every block that still acquires a lock names
a block it contends with:

```text
locks: 5 `lock` blocks: 4 never contended (no lock), 0 atomic, 1 acquire a lock
```

Since a program without tasks has no contended block at all, `sync` with `lock` blocks is the recommended form of
mutable global state: in single-threaded code it costs as much as a plain variable, and once tasks use it the
compiler adds exactly the locks they need.

## Atomic bookkeeping

Link counts and view states are updated with atomic operations only on storage that several threads may use at the
same time. The compiler decides this statically, per type: the *shared types* are the types of the variables
tasks use by link and of shared-mutable storage, together with every type stored in them (fields, payloads,
elements, the targets of owners and links). A storage root of a shared type is reached only through places and links
whose types are shared too, so every thread uses atomic operations on it; all other roots are used by one thread at a
time — values moved into a task change threads only when the task starts and is joined, which orders the
accesses — and keep plain (non-atomic) bookkeeping.

The owner of a shared-mutable object may destroy or move it while other threads hold counted links to it, and it
does not lock the object for that. Three rules keep this free of data races (*preview*):

- a lifetime check `L` on shared storage reads the count of the object itself first, with acquire order, and only then
  the fields that lead to the objects and array storage it owns: once the count is zero, no other thread can reach
  the object any more, and a release (release order) of each link made every access through it visible;
- the place in the ownership forest (the ownership parent or root label) of a root is read and written atomically:
  another thread reads it under the lock (e.g. when an array in the object grows) while the owner moves the object;
- a link that ends at its last use, where its value is copied into another place (an argument, say), is released
  only after the copy is counted. Releasing it first left the target uncounted for a moment, and a lifetime check on
  another thread could find the count zero and destroy the object the copy still links to.

## Implementation

The v1 implementation (compiler and runtime `oofrt`):

- **Threads.** A task of `thread::spawn` runs on a thread of its own (`pthread_create` when it starts,
  `pthread_join` when its future is joined or cancelled). An executor keeps its threads and one FIFO queue (a mutex
  and a futex word); a joiner that claims a queued pool task starts a thread for it. Whatever thread runs a task, it
  runs with the task's id (views, lock owners) and with fresh thread-local globals (the `@tls` hooks run per task).
  The block is compiled into a function of its own (named `f::task#n` in the report) whose parameters are the
  variables it uses.
- **Locks.** The reader-writer lock of shared-mutable storage is the access state in the metadata of its storage
  root ([Runtime checks](hbc/runtime-checks.md#where-the-metadata-lives)): `sync T` is laid out like `T`. A `lock`
  block locks all its `sync` targets in the lock order — by level (the inferred position of a global;
  all other storage has the greatest level), then by address; a root named twice (allowed for read-only targets,
  see [Targets are distinct](#targets-are-distinct)) is locked once. Each thread keeps
  the greatest key it holds per `lock` block it is in (a small stack in thread-local storage, at most 64 nested
  blocks); the check `D` of a nested lock compares the new key with it. A lock through a link finds the level of
  its root by comparing it with the globals the program links (only those). Locks that cost nothing (see below)
  keep their place in the order while a check `D` remains, so that a program fails the same checks whether or not
  its locks were erased. *Preview (D183):* the lock is fair — threads that wait get it in the order in which they arrived (a writer,
  or a run of readers), so a writer gets in while readers keep arriving and no thread starves as long as `lock`
  blocks end. A thread spins briefly and then sleeps on the system's wait/wake primitive (`oofport_wait`) until
  the last holder hands the lock over; waiting threads need no memory besides their own stack frame.
- **Tasks as calls.** For the analyses of the enclosing function, starting a task is like calling a function
  that keeps the links it is given until its future is joined (*since 0.0.7*, D149): the future holds them like a
  link variable while it is moved between variables, into arrays of futures and to functions that join it, and
  they end at the join. A variable used by link therefore needs no lifetime check where it is destroyed after the
  join, and the view of the task needs no registration at run time unless an access that may conflict with it
  can run between the start and the join (one that definitely conflicts is a compile error). The owner's example
  has no runtime operation left:

  ```oof
  mut p := Point(23, 56)
  future := thread::spawn { p.x += 1 }
  future->join()
  p.x += 1                  // 0 checks: the view and the link of the task ended at the join
  ```

  The value of a joined task may contain links derived from those it was given, so the result of the join is
  treated like the result of a call. Where the analysis cannot follow the future, its links and views are kept at
  run time as before.
- **Shared storage** is a local variable, a global or a heap object (`*mut sync T`); `sync` struct fields are not
  supported yet.
- **Inner locks** (*preview*, D142). A read lock whose inner locks write takes the reader-writer lock as a *frame*:
  frames share it with each other, not with readers. The side table of a root is the set of its entries in a
  striped table of the runtime: an entry is the byte range of a place with its depth in the value (the number of
  fields, elements and dereferences from the root) and its mode — an intention mark (read or write) or a lock
  (read or write). A block takes the marks one by one, each before it reads the place, then all its targets
  together, and waits (on the system's wait primitive) until nothing of another thread conflicts.
- **Cancellation** is only observed through `thread::cancelled()`; a cancelled task does not stop at waits. A
  task reads the flag of its own future and of the tasks that join it, one after the other (each of them
  waits in its join, so the chain is alive).
- **Panics** inside a task abort the whole program.
- **`this`** is a link, so a task inside a method cannot use `this` (use a local variable first).

## Open points

- Unstructured (detached) tasks that may outlive their scope, restricted to isolated and `sync` captures.
- The behaviour of panics inside tasks (currently: the whole program aborts).
- `sync` struct fields: a lock per field (a nested storage root) or per object.
- Fair inner locks: the side table of [hierarchical locks](#hierarchical-locks) does not queue waiting threads, so a
  thread can starve while others keep locking the same parts (it cannot deadlock).
