# Concurrency

A program can run several pieces of code at the same time: it *spawns* a **task**, which runs on another thread, goes
on with its own work, and later *joins* the task to take its result. This program adds up two arrays at the same
time:

```oof
use std.io
use std.thread

i64 sum_of([]i64 numbers) {
    mut total := 0i64
    for n in numbers { total += n }
    total
}

u8 main() {
    [i64] left = [1, 2, 3, 4]
    [i64] right = [10, 20, 30]

    // runs on a thread of its own ...
    Future[i64] left_sum = thread::spawn { sum_of(left) }
    right_sum := sum_of(right)               // ... while this thread adds up `right`

    // waits for the task and takes its result
    io::println(f"{left_sum->join() + right_sum}")
    0
}
```

```text
70
```

## Goal

Two mistakes make concurrent programs hard to get right, and safe oof code can make neither of them:

- A **data race**: two threads use the same storage at the same time, at least one of them writes it, and nothing
  puts the two accesses in an order.
- A **deadlock**: threads wait for each other in a circle, so that none of them ever goes on.

The compiler rules them out where it can. Where it cannot tell, the program checks at run time and
[panics](errors.md#panics) at the place of the mistake. Every such check is listed in the
[instrumentation report](hbc/report.md), as the checks for memory safety are.

Three constructs work together:

- **Tasks** (`thread::spawn { .. }`) run code at the same time as the code that starts them. A task that uses
  variables of a function ends before these variables do.
- **Shared variables** (`sync`) are the only storage that several threads may write.
- **Lock blocks** (`lock x as v { .. }`) are the only way to a shared variable: inside the block, no other thread can
  get in the way.

## Spawning threads

```ebnf
spawn_expr = "thread" "::" "spawn" spawn_body          (* a thread of its own *)
           | expr "." "spawn" spawn_body                (* a task of the executor `expr` *)
           ;
spawn_body = block | call ;
```

`thread::spawn { .. }` starts a thread that runs the block, and goes on at once with the code that follows. Its value
is a `Future[T]`, where `T` is the type of the block: a handle for the value that the task will have computed when it
ends. The module `std.thread` must be imported.

`thread::spawn f(a, b)` runs a call on the new thread:

```oof
use std.io
use std.thread

u0 count_to(u32 n, []char name) {
    for i in 1..=n { io::println(f"{name}: {i}") }
}

u8 main() {
    f := thread::spawn count_to(2, "task")
    f->join()
    count_to(1, "main")
    0
}
```

```text
task: 1
task: 2
main: 1
```

The callee and the arguments are evaluated before the task starts, by the thread that spawns it:
`thread::spawn parse(read(path))` reads the file first and then parses it on the new thread. An argument that names
storage — a variable, a link to a variable such as `&x` or `&mut a.b`, or a slice of one such as `v[..]` — is used by
the task as if it were written in a block.

If the call or the last expression of the block can fail (see [Error handling](errors.md)), the task's value is a
stored [result](types/results.md), and the error is handled after the join:

```oof
# use std.io
# use std.thread
enum ParseErr(NotANumber)

i64 parse([]char text) !ParseErr {
    if text.len == 0 { oof::NotANumber }
    text.len as i64
}

# u8 main() {
f := thread::spawn parse("12")            // a `Future[Result[i64, ParseErr]]`
n := f->join() catch 0
#     io::println(f"{n}")
#     0
# }
```

`spawn` is a keyword only in this position: after `thread::` or a `.`, when a block or a call follows on the same
line. Elsewhere it is an ordinary name, so `cmd.spawn()` calls a method. A `spawn { .. }` that does not say where the
task runs is an error.

### Futures

A future must be used up: on every path, the program either joins it or cancels it. `Future` is a *linear* type (see
[Destructors](ownership/lifecycle.md#destructors)), so forgetting one is a compile error.

| Call | Effect |
|---|---|
| `f->join()` | waits for the task and gives its value |
| `f->cancel()` | asks the task to stop, waits until it has ended and discards its value |

Both consume the future, hence the arrow: `f->join()` is a [move call](expr/calls.md#move-calls), short for
`Future::join(f)`.

```oof,error
# use std.thread
# u8 main() {
f := thread::spawn { 6 * 7 }          // error: `f` is neither joined nor cancelled
#     0
# }
```

Many futures are collected in a growable array. A `for` loop over the array takes the futures out one by one:

```oof
# use std.io
# use std.thread
i64 work(i64 k) { k * k }

# u8 main() {
mut workers := new [Future[i64]]
for k in 0i64..8 { workers.push(thread::spawn work(k)) }

mut total := 0i64
for w in workers { total += w->join() }   // joins every future; `workers` is used up
#     io::println(f"{total}")
#     0
# }
```

The compiler must see that no future is left in the array when it is destroyed. It does after such a loop, and after
`while some(w) = workers.pop() { .. }`; see
[Arrays of linear elements](ownership/lifecycle.md#arrays-of-linear-elements).

### Cancellation

`cancel` does not stop a task from outside. It sets a flag, and the task ends when it looks at the flag and decides
to: `thread::cancelled()` is `true` in a task that has been cancelled.

```oof
use std.thread

u8 main() {
    f := thread::spawn {
        mut rounds := 0u64
        while !thread::cancelled() { rounds +%= 1 }
        rounds
    }
    // returns after the loop has ended; the value of `rounds` is dropped
    f->cancel()
    0
}
```

- Outside of tasks, `thread::cancelled()` is `false`.
- A task that is cancelled while it joins another task passes the cancellation on to that task, and from there to the
  tasks that one joins. The join still waits.
- A cancelled task that waits for a [lock](#lock-blocks) takes it and runs its block as usual.
- A task of an [executor](#executors) that is cancelled before it has started still runs, and sees
  `thread::cancelled()` at once.

A task that never asks `thread::cancelled()` does all of its work, and cancelling it takes as long as joining it. The
compiler warns about such a `cancel` when it knows the task and everything the task calls:

```oof,warning
use std.thread

sync u64 counter = 0

u0 work() {
    // never asks `thread::cancelled()`
    for _ in 0..1000 { lock counter as mut c { c += 1 } }
}

u8 main() {
    workers := for _ in 0..4 { thread::spawn work() }
    for w in workers { w->cancel() }    // warning: this waits like a `join`
    0
}
```

*Why a task cannot be stopped from outside:* a thread stopped at an arbitrary instruction may be inside a lock block.
The lock would never be released, a value might be half written, and the destructors of the task's values would not
run. So a task stops only at a place it chooses, where everything is in order.

### Structured tasks

A task may use the variables of the function that starts it, without copying them. Such a task must end before the
variables do. Therefore its future cannot leave the scope that owns the variables: it is joined or cancelled there.

```oof,error
use std.thread

Future[usize] start() {
    [i64] data = [3, 1, 4]
    // error: the task uses `data`, which ends with this function
    thread::spawn { data.len }
}

u8 main() {
    f := start()
    if f->join() == 3 { 0 } else { 1 }
}
```

The scope may leave the join to a function that it passes the future to. This works if the function certainly joins
it, that is, if all it does with the future is to join or cancel it, or to pass it on to a function for which the same
holds:

```oof
# use std.io
# use std.thread
struct Page([char] title, i32 visits)

u0 finish(Future[u0] f) { f->join() }

# u8 main() {
mut page := Page("home", 23)
f := thread::spawn { page.visits += 1 }
finish(f)                             // joins the task ...
page.visits += 1                      // ... so `page` can be used again
#     io::println(f"{page.visits}")
#     0
# }
```

The futures of such tasks may also be collected in an array, if the array is a local variable that only receives
futures and is then consumed by a `for` loop that joins or cancels them. A
[collecting `for` loop](expr/control-flow.md#collecting-loops) builds such an array directly:

```oof
# use std.io
# use std.thread
# u8 main() {
[i64] data = [3, 1, 4, 1, 5, 9, 2, 6]
workers := for i in 0..8 {
    if i % 2 == 0 { thread::spawn { data[i] * 2 } }   // four tasks that read `data`
}
mut total := 0i64
for w in workers { total += w->join() }
io::println(f"{total}")
#     0
# }
```

```text
28
```

A task that uses no variable of its surroundings by link does not depend on their scope: one that only uses copies of
values, values [moved into it](#isolation) and `sync` globals. Its future may be returned, stored and moved freely. A
task that is given a link to a `sync` variable counts as using that variable by link.

### Executors

Starting a thread takes time, and thousands of threads slow a machine down. An *executor* keeps a fixed number of
threads and gives them the tasks spawned on it: `executor.spawn { .. }` instead of `thread::spawn { .. }`. The module
`std.thread` has two:

- `thread::Pool(n)` is a pool of `n` threads, which take the tasks from one queue in the order they were
  spawned.
- `thread::Serial()` is one thread that runs its tasks one after another. It is for work that must not
  run at the same time, or output that must stay in order.

```oof
use std.io
use std.thread

i64 sum_chunk([]i64 data, usize k) {
    mut total := 0i64
    for x in data[k * 4 .. k * 4 + 4] { total += x }
    total
}

u8 main() {
    data := for i in 0i64..64 { i }
    tp := thread::Pool(4)
    parts := for k in 0usize..16 { tp.spawn sum_chunk(data, k) }
    mut total := 0i64
    for p in parts { total += p->join() }
    io::println(f"{total}")
    0
}
```

```text
2016
```

Dropping an executor at the end of its scope does not wait: its threads finish the tasks in the queue and then end.
The number of threads must not be 0: `Pool(usize threads: threads > 0)` has a [precondition](conditions.md).

**Tasks of a pool may join each other.** A join of a pool task that has not started yet takes the task out of the
queue and runs it on a thread of its own. So a task never waits for a free thread of its own pool, not even in a pool
of one thread.

**Tasks of a serial executor must not wait.** A task that waited for a later task of the same executor would wait
forever. So joining or cancelling a future in a task of a `Serial` is a compile error, or a panic where the compiler
cannot see it (the [deadlock check](#deadlock-freedom) `D`). Spawning tasks there is fine. The rule also holds for the
destructors of `@tls` variables, which run on the thread of the task when it ends.

### What a task may use

A task may use the variables of the function that starts it. What it does with a variable decides what the rest of the
function may do with that variable until the task is joined:

| The task | Example | Until the join, the rest of the function |
|---|---|---|
| uses a copy type without links | `x + 1` | may do anything: the task has its own copy |
| reads another variable, or links to a variable with `&x` | `v.len`, `for e in &v` | may read the variable, but not write it |
| writes a variable, or links to it with `&mut x` | `v.push(1)` | may not use the variable |
| moves a variable | `mut mine := v` | cannot use it: the variable is moved-out |
| locks a `sync` variable | `lock x as mut v { .. }` | may lock it as well |

An access that breaks these rules is a compile error where the compiler sees that it happens while the task runs:

```oof,error
# use std.io
# use std.thread
struct Account([char] owner, i64 balance)

# u8 main() {
mut acc := Account("Ada", 5)
f := thread::spawn { acc.balance * 2 }   // reads `acc` until the join
acc.balance = 7                          // error: a running task reads `acc`
r := f->join()
acc.balance = 7                          // fine: the task has ended
#     io::println(f"{r} {acc.balance}")
#     0
# }
```

Where it cannot tell, for example because the access goes through a link that may point elsewhere, the access is
checked at run time (an *access check* `A`, see [Runtime checks](hbc/runtime-checks.md)) and panics.

Some details:

- **Copies.** A task gets its copy of a variable of a [copy type](types/index.md#copy-types-and-move-types) when it
  starts. Writing the copy would be lost outside, so it is an error:

  ```oof,error
  # use std.thread
  # u8 main() {
  mut count := 0
  // error: writes inside the task would not be seen outside
  f := thread::spawn { count += 1 }
  f->join()
  #     0
  # }
  ```

  To change the value inside the task only, copy it there (`mut c := count`). To share it, declare it
  [`sync`](#shared-variables). A task uses a copy type by link only where it says so (`&x`, `&mut x`, `for v in &x`).
- **Whole variables.** The task holds the variable together with everything it owns: the elements of an array, the
  objects behind owners. The language calls this a [held view](hbc/links-views.md#held-views).
- **Values with `&mut` links in them** always count as written, even if the task only reads them: through such a link,
  the rest of the function could write what the task reads.
- **Link variables.** A task cannot use a link variable of its surroundings, or a value that contains links, unless
  the links point to `sync` storage: such a link may reach storage that no rule above protects. Use the variable the
  link points to.
- **`this`** is a link too, so a task in a method cannot use it. Copy what the task needs into a local variable first.

#### Views of tasks

The task itself needs no checks for the variable it holds, also not in functions it passes a link to:

```oof,static
use std.thread

u0 fill(&mut [u8] v) { for x in 0u8..20 { v.push(x) } }

u8 main() {
    mut v := new [u8]
    f := thread::spawn fill(&mut v)
    f->join()
    if v.len == 20 { 0 } else { 1 }
}
```

A function keeps its access checks only if some call may pass it a link to storage that another running task holds,
if it is called through a function pointer that the compiler cannot follow, or if the link it uses comes out of a
stored value. Which accesses are checked is described under
[Links and views](hbc/links-views.md#which-accesses-are-checked).

Passing a link to a variable that a running task holds is a compile error like the direct access, if the called
function uses it in a way that conflicts:

```oof,error
use std.thread

u0 adapt(&mut u64 x) { for i in 0u64..20 { *x += i } }

u8 main() {
    mut n := 300u64
    l := &mut n
    f := thread::spawn adapt(&mut n)
    adapt(l)                  // error: `l` links to `n`, which the running task uses
    f->join()
    0
}
```

### Isolation

A value that moves into a task must be *isolated*: no link from outside may point into the value or into anything it
owns, and it may not contain a link to storage outside of itself. Otherwise two threads could reach the same storage.
Links between the parts of the value are fine, and so are links to `sync` storage and to immutable globals. The same
holds for the objects owned by a variable that a task uses by link.

```oof,panic
# use std.io
# use std.thread
struct Node(i64 value)

# u8 main() {
node := new Node(1)
outside := &node.value
f := thread::spawn {                    // panics: `outside` still points into `node`
    mine := node
    mine.value + 1
}
io::println(f"{f->join()} {*outside}")
#     0
# }
```

Most programs need no check for this. The compiler proves a value isolated if

- its type contains no links and it owns nothing that any link in the program could point to, or
- it was created in the function, only functions that keep links to its parts inside the value have worked on it, and
  no other variable links into it.

Otherwise the program checks the value when the task starts (the *isolation check* `T`): it visits everything the
value owns, compares the links it finds with the number of links that exist, and panics if one comes from outside.
Tasks that only read the same variable do not disturb each other: the links that other running readers hold are not
counted.

## Shared variables

Storage that several threads write is declared `sync`. A `sync` variable has a lock, and it is read and written only
in [`lock` blocks](#lock-blocks):

```oof
use std.io
use std.thread

sync i64 counter = 0

u0 count() {
    for _ in 0..1000 { lock counter as mut c { c += 1 } }
}

u8 main() {
    a := thread::spawn count()
    b := thread::spawn count()
    a->join()
    b->join()
    lock counter as c { io::println(f"{c}") }
    0
}
```

```text
2000
```

Globals and local variables can be `sync`, and so can heap objects, through the owner types below. A `sync` variable
is always writable, so there is no `mut sync`. Data that never changes after the tasks start needs no `sync`: tasks
read it at the same time without locks.

`sync` is also part of the types of links and owners. There, `mut` says whether the storage may be written through
them:

| Type | Gives | Created by |
|---|---|---|
| `&sync T` | read locks: `lock l as v` | `&x` of a `sync` variable |
| `&mut sync T` | read and write locks: `lock l as mut v` | `&mut x` of a `sync` variable |
| `*sync T` | read locks on the object it owns | `new` where a `*sync T` is expected |
| `*mut sync T` | read and write locks on the object it owns | `new` where a `*mut sync T` is expected |

So a call shows whether the called function may change shared storage. A `&mut sync T` converts to a `&sync T`, but not
the other way round:

```oof
use std.io
use std.thread

u0 adapt(&mut sync usize x) { for i in 0usize..20 { lock x as mut v { v += i } } }
u0 show(&sync usize x) { lock x as v { io::println(f"{v}") } }

u8 main() {
    sync usize n = 300
    f1 := thread::spawn adapt(&mut n)          // lends `n` for writing
    f2 := thread::spawn adapt(&mut n)
    f1->join()
    f2->join()
    show(&n)                                    // lends `n` for reading
    0
}
```

```text
680
```

A shared variable can only be used in a `lock` block, and a plain link `&T` to it does not exist:

```oof,error
# use std.io
sync i64 counter = 0

# u8 main() {
io::println(f"{counter}")       // error: `counter` is used outside of a `lock` block
#     0
# }
```

The lock protects the storage of the variable and everything it owns: fields, elements, payloads, and the objects behind
its owners. So `*x`, `x.f` and `x[0]` cannot be used, linked to or locked outside of a block either:

```oof,error
struct Config(u32 limit)
sync *mut Config config = new Config(10)

# u8 main() {
c := &*config                   // error: `config` is used outside of a `lock` block
#     0
# }
```

Outside of its blocks, only the variable as a whole can be named, as the target of a `lock` or in a link that lends it
(`&config`, a `&sync *mut Config`). The owner in a variable that is not `sync` itself belongs to its function, so
`&*o` and `lock *o as v` are fine for a local `*sync T o`: they name the whole shared object.

Two limits:

- Shared storage may hold values, owners and links to other `sync` storage, but no plain links: any thread could
  follow such a link to storage that no lock protects.
- A field of a struct cannot be declared `sync`; the variable that holds the struct can.

Read locks do not exclude each other: any number of threads may read at the same time. A write lock excludes all
others. The lock is fair: waiting threads get it in the order in which they came, so nobody waits forever as long as
the lock blocks end. Locks on parts of a value are not fair yet: if several tasks lock parts all the time, a task that
wants the whole place may wait for a long time.

### Why `sync` is a modifier, not a wrapper type

This section compares `sync` with Rust and can be skipped.

Rust shares mutable data through library types: `Mutex<T>` or `RwLock<T>`, often inside an `Arc`, hold the data
together with its lock. So the type fixes how finely the data is locked. In oof, only the variable is declared
shared, and each use decides how much of it to lock. Here, a shared world holds players, and tasks change the
statistics of different players at the same time:

```oof
struct Stats(u64 hits, u64 misses)
struct Player([char] name, Stats stats)
struct World([Player] players)

u0 score(&mut sync World w, usize i) {
    lock w as frame f {              // a frame: the list of players stays as it is
        lock f.players[i].stats as mut s {   // write lock on one player's statistics
            s.hits += 1
        }
    }
}
```

```rust
struct Stats { hits: u64, misses: u64 }
struct Player { name: String, stats: Mutex<Stats> }    // a lock in every element
struct World { players: Vec<Player> }

fn score(w: &RwLock<World>, i: usize) {
    let r = w.read().unwrap();
    r.players[i].stats.lock().unwrap().hits += 1;
}
```

- **How finely to lock is decided where the data is used.** In Rust, locking per player changes the type `Player` and
  all code that uses it, and every player carries a lock, also where it is never shared. In oof, `World` is an
  ordinary type ([Locks inside a value](#hierarchical-locks) explains the inner lock).
- **No forgotten locks and nothing to unwrap.** Outside of a `lock` block, a shared variable cannot be used at all.
- **No reference counting for local variables.** Tasks end before the variables they use, so a link is enough where
  Rust needs an `Arc` or `thread::scope`.
- **A call shows what may be written.** `show(&n)` lends `n` for reading only; whoever has a `&Mutex<T>` may write.
- **The compiler knows the locks.** It proves that they cannot deadlock, and removes those that nobody ever waits
  for ([Locks that cost nothing](#locks-that-cost-nothing)).
- **No poisoning.** A panic ends the whole program, so no thread ever sees data that a panic left half-changed.

## Lock blocks

```ebnf
lock_block  = "lock" lock_target { "," lock_target } block ;
lock_target = place "as" [ "mut" | "frame" ] identifier ;
```

`lock x as v { .. }` takes a read lock on `x` for the time of the block, `lock x as mut v { .. }` a write lock. In the
block, `v` is another name for the locked storage, not a copy and not a link: `v += 1` changes `x`.

```oof
# use std.io
struct Account(i64 balance)

sync Account savings = Account(100)
sync Account wallet = Account(5)

# u8 main() {
lock savings as mut from, wallet as mut to {      // both locks are taken together
    from.balance -= 20
    to.balance += 20
}
lock wallet as w { io::println(f"{w.balance}") }
#     0
# }
```

```text
25
```

- If another thread holds a conflicting lock, the block waits until that thread leaves its block.
- The lock is released when the block ends, after the values declared in it have been destroyed: their destructors still
  run under the lock. This is the same however the block is left, also by `return`, `break`, `continue` or an error.
- A block that needs several locks takes them together. Two blocks that name the same places in a different order
  cannot block each other (see [Deadlock freedom](#deadlock-freedom)).
- A thread that locks what it has already locked would wait for itself. This is a compile error or a panic.
- `lock` also works on variables that are not `sync`. There it never waits; it states that nothing else uses the
  storage during the block (see [Held views](hbc/links-views.md#held-views)).

**Links to shared storage.** If the target is a link to `sync` storage, the block locks the storage it points to, not
the link: `lock l as v` and `lock *l as v` mean the same. The block keeps this storage locked until it ends, also if
the program assigns another link to `l` in the block. A write lock needs a `&mut sync` link:

```oof,error
u0 reset(&sync i64 l) {
    lock l as mut v { v = 0 }          // error: `l` gives read locks only
}
```

```text
error: cannot lock this place for writing: it is reached through the read-only `&sync i64`
```

### Links end with the block

A link taken in a lock block to the locked storage may not be used after the block, because then other threads may
write the storage. The compiler rejects every way to carry such a link out of the block: in a variable, a field, an
array, a result or a task. Copy the value out instead:

```oof,error
use std.io

struct Totals(i64 n)

u0 peek(&sync Totals w) {
    mut i64 fallback = 0
    mut &i64 keep = &fallback
    lock w as r {
        keep = &r.n                 // error: this link outlives the `lock` block
    }
    io::println(f"{*keep}")
}

u0 peek_fixed(&sync Totals w) {
    mut i64 keep = 0
    lock w as r { keep = r.n }      // copies the value out
    io::println(f"{keep}")
}
```

This is a compile error in every case and never a runtime check. Where the compiler cannot tell where a link comes
from, it assumes that it points into the locked storage. Links to other `sync` storage that are read from the locked
storage may leave the block, since using them needs a lock of their own.

### Values that move in are unlinked

The same mistake is possible the other way round: a link to a value that then moves into shared storage would still
reach the value, without its lock. So a value that owns heap storage may move into `sync` storage only while no link
points into it:

```oof,error
use std.io

struct Data([i64] items)
sync Data shared = Data(new [i64])

u0 publish() {
    mut [i64] y = [1, 2, 3]
    first := &y[0]
    // error: `first` still links into `y` and is used below
    lock shared as mut d { d.items = y }
    io::println(f"{*first}")
}

u0 publish_fixed() {
    mut [i64] y = [1, 2, 3]
    first := y[0]                          // copies the value
    lock shared as mut d { d.items = y }
    io::println(f"{first}")
}
```

The rule holds for every way into shared storage: assigning, `push`, `replace` and `swap` in a `lock` block,
functions that do so, and the first value of a `sync` variable or object. A link that is not used again does not
count.

Where the compiler cannot tell whether a link exists, for example because the value is a parameter, the isolation
check `T` stays: it panics if a link into the value exists when the value moves. If a function could move in a value
that its caller cannot check, the call is a compile error.

Two nested blocks release their locks at different times, so a value that moves from the storage of the outer block to
that of the inner one follows the same rule. The targets of one block are released together, and values move freely
between them.

### Targets are distinct

If two targets of a block were the same storage and one of them were written, the block would have two names for one
value. So the targets must be different storage, unless the block only reads them.

- Locking the same variable twice is a compile error.
- Targets that are reached through links may turn out to be the same storage only when the program runs. If the
  compiler cannot prove them different, the block compares them before it takes any lock, and panics if two are the
  same (an access check `A`).

```oof,panic
struct Account(i64 balance)

u0 transfer(&mut sync Account from, &mut sync Account to, i64 amount) {
    // checks that `from` and `to` are different accounts
    lock from as mut a, to as mut b {
        a.balance -= amount
        b.balance += amount
    }
}

u8 main() {
    sync Account x = Account(10)
    sync Account y = Account(0)
    transfer(&mut x, &mut y, 3)             // fine
    transfer(&mut x, &mut x, 1)             // panics: both targets are `x`
    0
}
```

### No checks under a lock

Shared storage can only be reached in a `lock` block, and links into it end with the block. So every access happens
under the lock, and the compiler adds no access check for it. This also holds in functions that the block calls: a
method can be used for plain values and for locked ones, at no cost.

```oof,static
struct Config(u64 limit)
impl Config { u64 .limit() { this.limit } }

sync Config shared = Config(5)

u8 main() {
    own := Config(3)
    mut n := own.limit()
    lock shared as g { if g.limit() > n { n = g.limit() } }
    if n == 5 { 0 } else { 1 }
}
```

A block that holds a variable for writing may also change its structure freely, like that of a local variable: grow
its arrays, overwrite its owners, move values out. The compiler checks only links that the block itself has taken; see
[Storage locked for writing](hbc/lifetime.md#storage-locked-for-writing).

## Locks inside a value {#hierarchical-locks}

A large shared value with a single lock lets one thread write at a time. *Inner locks* allow more. A block
locks the whole value as a *frame*, `lock w as frame f { .. }`, and then locks the parts it needs. The frame keeps only
the structure of the value as it is — how long its arrays are, which object is where — while tasks change different
parts at the same time.

| Header | What stays unchanged in the block | At the same time, other tasks may hold |
|---|---|---|
| `lock x as v` | everything in `x` | read locks on `x` |
| `lock x as frame f` | the structure of `x` | frames of `x` with locks on other parts |
| `lock x as mut v` | nothing: the block may change everything | nothing |

```oof
use std.io
use std.thread

struct Stats(u64 hits, u64 misses)
struct Player([char] name, Stats stats)
struct World([Player] players)

u0 score(&mut sync World w, usize i) {
    lock w as frame f {                             // the frame
        // an inner write lock on one player's statistics
        lock f.players[i].stats as mut s {
            s.hits += 1
        }
    }
}

u0 join_game(&mut sync World w, [char] name) {
    lock w as frame f {
        // the array itself: no player is locked meanwhile
        lock f.players as mut ps {
            ps.push(Player(name, Stats(0, 0)))
        }
    }
}

u0 score_everyone(&mut sync World w) {
    lock w as frame f {
        lock f.players as frame ps {                // the array stays as it is ...
            for i in 0..ps.len {
                // ... while the players are written one by one
                lock ps[i].stats as mut s { s.hits += 1 }
            }
        }
    }
}

u8 main() {
    sync World world = World(new [Player])
    join_game(&mut world, "Ada")
    join_game(&mut world, "Alan")
    f := thread::spawn score(&mut world, 0)
    // may run at the same time: another player
    g := thread::spawn score(&mut world, 1)
    f->join()
    g->join()
    score_everyone(&mut world)
    lock world as r { io::println(f"{r.players[1].stats.hits}") }
    0
}
```

```text
2
```

Two inner locks conflict if one of the places contains the other. `f.players[0]` and `f.players[0].stats` conflict,
`f.players[0]` and `f.players[1]` do not. `join_game` therefore waits until no player is locked, and every `score`
waits while a player joins.

The rules:

- **From the outside in.** An inner lock is taken on a place inside the one that the innermost surrounding block
  holds: a field, an element, the payload of an optional, the object behind an owner.
- **Neighbours together.** Two parts next to each other are locked in one block:
  `lock f.players[i] as mut a, f.players[j] as mut b { .. }`. They must not overlap; with `i == j` the block panics.
  They must be reached through the same arrays, owners and optionals.
- **The last one can be locked further.** Of the places that a block locks together, only the last one can be a frame with
  inner locks, because the thread keeps the others while it waits: fields count in the order of their declaration,
  elements by their index. See [below](#inner-order).
- **Writes need frames.** A read lock keeps everything in its place unchanged, so no part can be locked for writing in
  it. All blocks around an inner write lock are frames, as in `score_everyone`.
- **Parts, not the whole.** In a block that holds `players` as a frame, its parts can be locked, but not `players` as a
  whole: other threads use it at the same time. Lock it with `as mut` from the start instead.
- **Read what you have locked.** Other threads may write parts of a frame. So its name can only be used to name the parts
  to lock, and for the length of the array it holds. Everything else is read in an inner lock:
  `lock f.epoch as e { .. }`.
- **Writing needs the right to write.** Under a `&sync T`, inner locks only read. Neither can they write behind an
  owner `*T`, which freezes its target.
- **Under a write lock, inner locks are not needed:** the whole value belongs to the block. Neither are they under a
  read lock, where the whole value can be read.

`frame` is not a keyword: variables and fields may have this name.

An index test in the block that holds the array also proves the index of the inner lock, because nobody can change the
length meanwhile. No bounds check remains:

```oof
struct Stats(u64 score)
struct Player(Stats stats)
struct World([Player] players)
sync World world = World(new [Player])

u0 reward(usize i) {
    lock world as frame f {
        lock f.players as frame ps {
            if i < ps.len {
                lock ps[i].stats as mut s { s.score += 10 }
            }
        }
    }
}
```

A test before the block, or in an earlier block, does not help: another thread may change the length in between.

Mistakes are compile errors:

```oof,error
struct Stats(u64 hits)
struct Player(Stats stats)
struct World([Player] players, u64 epoch)

u0 no_inner_lock(&mut sync World w) {
    lock w as r {
        r.players[0].stats.hits += 1              // error: only locked for reading
    }
}

u0 no_frame(&mut sync World w) {
    lock w as r {
        lock r.players[0].stats as mut s {        // error: `r` is a read lock, not a frame
            s.hits += 1
        }
    }
}

u0 one_after_the_other(&mut sync World w) {
    lock w as frame f {
        lock f.players[0] as mut a {
            lock f.players[1] as mut b {          // error: not inside `f.players[0]`
                a.stats.hits += b.stats.hits
            }
        }
    }
}

u0 reads_the_frame(&mut sync World w) {
    lock w as frame f {
        lock f.players[0].stats as mut s {
            s.hits += f.epoch             // error: other threads may write `f.epoch`
        }
    }
}
```

```text
error: cannot write `r.players[0].stats.hits` here: it is only locked for reading
error: cannot lock `r.players[0].stats` for writing inside a read lock
error: `f.players[1]` is not inside the place the innermost `lock` block holds
error: `f` cannot be used here: other tasks may write parts of what it locks
```

#### Which target can be locked further {#inner-order}

A block that holds two places and waits for a part of one of them could meet a task that does it the other way round:

```oof,error
struct Stats(u64 hits, u64 misses)
struct Team(Stats today, Stats total)
struct World(Team red, Team blue)

u0 forward(&mut sync World w) {
    lock w as frame f {
        lock f.red as mut a, f.blue as frame b {
            // fine: `blue` is declared after `red`
            lock b.total as mut t { t.hits += a.today.hits }
        }
    }
}

u0 backward(&mut sync World w) {
    lock w as frame f {
        lock f.red as frame a, f.blue as mut b {
            lock a.total as mut t { t.hits += b.today.hits }     // error: `f.blue` is held
        }
    }
}
```

```text
error: potential deadlock: `a.total` is locked while `f.blue` is held, which comes later in the lock order
hint: lock only the part, together with the others, and leave out the inner block:
      `lock f.red.total as mut t, f.blue as mut b`
hint: lock `f.red` for writing, then its parts need no lock of their own: `lock f.red as mut a, f.blue as mut b`
```

`forward` would hold `red` and wait for a part of `blue`, `backward` would hold `blue` and wait for a part of `red`. Both ways
out hold everything from the start. A target that is locked with `as mut` or for reading can always be locked further:
no other task can write in it, so the block never waits inside of it.

For two elements, `lock v[i] as mut a, v[j] as frame b { lock b.stats as .. }` is right if `i < j`. The compiler proves that where
it can, for example after `if i < j`, and keeps a [deadlock check](#deadlock-freedom) `D` otherwise. The indices of a block are
evaluated from left to right, before it takes its locks. If one of them does more than read variables and compute with numbers,
for example a call, it could change a `mut` variable that another index uses. The compiler then doesn't take two uses of that
variable for the same element: `lock v[next(&mut i)].f as mut a, v[i].g as frame b { .. }` keeps the check if `b` is locked further. If a block locks several
`sync` variables, the [lock order](#nested-locks) of the program decides.

**What it costs.** Inner locks are kept in a table beside the value, so the layout of the types does not change, and
values that are never locked inside cost nothing. An inner lock block takes one step in this table for each array,
owner and optional on the way to its target, and one for the targets.

## Deadlock freedom

Safe oof code cannot deadlock. This follows from two rules:

> **A thread never waits for a task while it holds a lock, and it takes locks only in the lock order.**

So there are things that a `lock` block on `sync` storage may not do, neither directly nor in a function that it
calls:

- join or cancel a future,
- take a lock that does not come later in the [lock order](#nested-locks) than the ones already held. The simplest way
  to take several locks is to name them in one block, which is always allowed. [Locks inside a value](#inner-order) are part
  of the order: a place comes before its parts, and its parts have the order in which they are declared.

```oof,error
use std.thread

sync i64 total = 0

u8 main() {
    f := thread::spawn { lock total as mut t { t += 1 } }
    lock total as mut t {
        f->join()              // error: the task may need the lock that is held here
    }
    0
}
```

Where the compiler cannot decide whether a lock is held when a thread is about to wait, it keeps a check. This
*deadlock check* `D` panics instead of letting the threads wait forever. It is listed in the
[report](hbc/report.md).

### Code that must not wait

Some code must not wait at all, not even for a short time: an interrupt handler, or a callback that fills an audio
buffer. The annotation `@nowait` makes the compiler prove that a function never waits, including everything it calls:
no lock that may have to be waited for, no join, no start of a task, no system call that blocks. See
[Capabilities](items/capabilities.md).

```oof
sync i64 ticks = 0

@nowait
// becomes one atomic addition, so it never waits
u0 tick() { lock ticks as mut t { t +%= 1 } }
```

(Why this lock does not wait is explained in [Locks that cost nothing](#locks-that-cost-nothing).)

### Nested locks

If one thread holds `a` and waits for `b`, while another one holds `b` and waits for `a`, both wait forever. This
cannot happen if all threads take their locks in the same order. oof has one such **lock order** for the whole
program, and nobody has to write it down:

1. **Global `sync` variables** come first. The compiler reads their order off the program: if a block that locks `b`
   runs inside a block that holds `a`, then `a` comes before `b`. The same follows if one block locks both of them, and a
   part of `b` is locked inside of it.
2. **All other `sync` storage** — local variables and heap objects — comes after every global, in the order of its
   addresses. A program cannot know this order, so such locks are taken together in one block. A `@tls sync` variable
   belongs here as soon as the program takes a link to it: every task has its own, and through the link one task can lock
   the variable of another.

If the program nests two globals both ways, there is no order, and the compiler rejects it:

```oof,error
sync i64 a = 1
sync i64 b = 2
// error: `a` before `b` ...
u0 forward() { lock a as x { lock b as mut y { y += x } } }
// ... but here `b` before `a`
u0 backward() { lock b as y { lock a as mut x { x += y } } }
```

```text
error: potential deadlock: `a` and `b` are locked in opposite orders
hint: nest the `lock` blocks of these globals in the same order everywhere, or take the locks together in one block
      (`lock a as x, b as y { .. }`), which acquires them in the lock order
```

For every nested lock, the compiler proves that it respects the order, reports an error if it certainly does not (two
nested `sync` local variables, or a global inside a block that holds a local one), or keeps a deadlock check `D`. The
check is needed where links decide what is locked:

```oof,panic
sync i64 first = 1
sync i64 second = 2

u0 add_to(&sync i64 from, &mut sync i64 to) {
    lock from as f {
        lock to as mut t { t += f }     // checked: the order depends on the links
    }
}

u8 main() {
    add_to(&first, &mut second)         // fine: `first` was declared before `second`
    add_to(&second, &mut first)         // panics: out of order
    0
}
```

(Globals that the program never nests by name are ordered as they are declared.)

### Waiting in called functions

The compiler follows calls. Calling a function that *may* wait, or that may take a lock that comes too early, is an
error in a lock block, even if the function does it only on some paths. The error shows the chain of calls:

```oof,error
sync i64 total = 0
u0 add_one() { lock total as mut t { t += 1 } }

u8 main() {
    sync i64 other = 0
    lock other as mut o {
        add_one()      // error: locks the global `total`, which comes before `other`
        o += 1
    }
    0
}
```

Calls through function pointers are followed as far as the compiler knows which functions the pointer can hold.
Elsewhere, the check `D` in the called function finds the mistake at run time. If you know that no caller holds a lock
where a function waits, you can state it with `assume unlocked` in front of the lock or join
([Assumptions](hbc/assume.md)); the program checks the statement instead of the compiler reporting an error.

### Joins cannot form a circle

Two tasks that join each other would wait forever without any lock. That is why a future can only be held by local
variables, parameters, results and the values they own. A `sync` variable or a global cannot hold one:

```oof,error
// error: `sync` storage cannot hold futures
sync [Future[i64]] waiting = new [Future[i64]]
```

So a future only moves from the code that started the task to its callers and to tasks they start. Joins then form a
tree, and in a tree nobody waits for himself.

The guarantee assumes that lock blocks end. A block with an endless loop makes all threads that need its lock wait, in
oof as in every other language.

## Global variables

A mutable global variable is either `sync` or thread-local (`@tls`), in which case every thread has a variable of its
own. The initial value of a `@tls` variable is computed when a thread, or a task, starts, and the variable is
destroyed when it ends. See [Global variables](items/globals.md).

```oof
use std.io
use std.thread

@tls mut i64 mine = 1

u8 main() {
    mine = 5
    f := thread::spawn { mine }           // the task has its own `mine`
    io::println(f"{f->join()} {mine}")
    0
}
```

```text
1 5
```

## Locks that cost nothing

A `lock` block says what has to be protected; the compiler decides what is needed for it.

- **No lock.** If no other thread can be in a conflicting block at the same time, the block takes no lock. This is
  the case before the first task starts, after all have been joined, while only one task uses the variable, and while
  all tasks only read it.
- **One atomic operation.** If the variable is a global of one machine word (an integer or a `u1`) and every block
  that may conflict just reads it once or gives it one new value (`c += 1`, `c = c * 3 % 1000`), the block becomes an
  atomic operation. It never waits.
- **A lock.** In all other cases the block takes the lock.

```oof
use std.io
use std.thread

sync i64 total = 0

u8 main() {
    for i in 0i64..1000 { lock total as mut t { t += i } }    // no task yet: no lock
    w := thread::spawn {
        // `main` is waiting: no lock
        for _ in 0..1000 { lock total as mut t { t += 1 } }
    }
    w->join()
    lock total as t { io::println(f"{t}") }            // the task has ended: no lock
    0
}
```

```text
500500
```

So a program without tasks pays nothing for `sync` variables, and `sync` is the recommended form of mutable global
state in all programs. This does not change what the program means: the rules above apply to the blocks as they are
written.

The compiler follows a task from its start to its join in the same function. If the future leaves the function, the
task may run at any later time, and all blocks it can reach keep their locks. The same holds for a future in a variable
that the function links to mutably, as in `swap(&mut f, &mut g)`: another future may be in the variable afterwards, so
`f->join()` does not show which task has ended.

`oofc --report=all` shows in its summary what became of the blocks:

```console
locks: 5 `lock` blocks: 4 never contended (no lock), 0 atomic, 1 acquire a lock
```

The option `--no-atomic-locks` keeps the locks that would become atomic operations.

## Atomic bookkeeping

This section is about costs and can be skipped.

For its [runtime checks](hbc/runtime-checks.md), a program counts links and records views. Counters that several
threads may change need atomic operations, which are slower. The compiler uses them only for storage of types that
tasks share: the types of variables that tasks use by link, of `sync` storage, and of everything stored in them. All
other storage belongs to one thread at a time and has plain counters.

## Panics in tasks {#implementation}

A panic in a task ends the whole program, like a panic anywhere else: other tasks are not joined, and no destructors
run.
