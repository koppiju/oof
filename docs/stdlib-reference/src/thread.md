# std.thread

Threads (*preview, planned for 0.1.0*, D232): spawning a thread, the executors `Serial` and `Pool`, and cooperative
cancellation. Spawning itself is a form of the language, described in the
[language reference](../../language-reference/book/concurrency.html#spawning-threads); this module provides the
executors and makes `thread::spawn` available.

```oof
use std.thread                            // thread::spawn, thread::serial(), thread::pool(n), thread::cancelled()
use std.thread::{ Serial, Pool }
```

```oof
use std.io
use std.thread

i64 sum([]i64 v) {
    mut s := 0i64
    for x in v { s += x }
    s
}

u8 main() {
    left := [1i64, 2, 3]
    right := [4i64, 5, 6]
    f := thread::spawn sum(left[..])       // a thread of its own; the call form evaluates its arguments here
    tp := thread::pool(2)
    g := tp.spawn { sum(right[..]) }       // a task of the pool
    io::println(f"{f->join() + g->join()}")
    0
}
```

```text
21
```

Every spawn gives a linear `Future[T]` ([built-in types](builtin-types.md)): `f->join()` waits for the task and
returns its value, `f->cancel()` asks it to stop, waits for it and discards the value.

## `Serial`

```oof
pub struct Serial(#mut u8 handle)
pub Serial serial()
```

An executor that runs the tasks spawned on it (`ts.spawn { .. }`) one after another, in the order they were spawned,
on one thread of its own: for work that must not run at the same time, such as the use of a resource that is not
thread-safe, or output that must stay in order. A task of a serial executor must not wait for another task (no
`join` or `cancel` inside it): it holds the executor like a lock (D45), and the task it waited for might be queued
behind it. The compiler rejects such waits where it sees them and checks the others at run time (a `D` check).
Dropping the executor (implicitly, at the end of its scope) never blocks: its thread finishes the queued tasks and
ends.

## `Pool`

```oof
pub struct Pool(#mut u8 handle)
pub Pool pool(usize threads)
```

A pool of `threads` threads that share one queue of tasks (`tp.spawn { .. }`), taken in the order they were spawned.
`thread::pool(0)` panics. A join of a task that has not started yet does not wait for a free thread of the pool: the
joiner claims the task, which then starts at once on a thread of its own. So tasks may spawn and join tasks of the
same pool without starving it. Dropping the pool never blocks: its threads finish the queued tasks and end.

Executors may be stored in immutable globals and used by link inside spawned code; spawning only reads them.

## Functions

| Function | Description |
|---|---|
| `pub Serial serial()` | A new serial executor (see above). |
| `pub Pool pool(usize threads)` | A new pool of `threads` threads; panics for 0. |
| `pub u1 cancelled()` | Whether the running task has been cancelled (`f->cancel()`), or is joined by a task that has been. Always `false` outside of spawned tasks. |
