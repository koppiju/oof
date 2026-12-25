# std.thread

Doing several things at the same time. `thread::spawn` runs a block of code or a call as a *task* on a thread of its own.
`Pool` runs many tasks on a fixed number of threads, and `Serial` runs tasks one after another in the background.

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
    f := thread::spawn sum(left[..])
    g := thread::spawn sum(right[..])
    io::println(f->join() + g->join())
    0
}
```

```text
21
```

Spawning is a form of the language, not a function: `thread::spawn { .. }` for a block, `thread::spawn f(x)` for a call.
The result is a [`Future[T]`](builtin-types.md#futures-futuret), which stands for the value the task will return.
`f->join()` waits for it. The language reference explains
[spawning](../../language-reference/book/concurrency.html#spawning-threads), and which values tasks may share.

## Running tasks on a pool

### `pool` {#pool}

```oof,item
pub Pool pool(usize threads)
```

A new pool with the given number of threads. Panics if `threads` is 0.

```oof
use std.io
use std.thread

u64 square(u64 n) { n * n }

u8 main() {
    workers := thread::pool(2)
    mut results := new [Future[u64]]
    for i in 1..=4 { results.push(workers.spawn square(i)) }

    mut total := 0u64
    for f in results { total += f->join() }
    io::println(total)
    0
}
```

```text
30
```

### `Pool` {#Pool}

```oof,item
pub struct Pool
```

Threads that share one queue of tasks. `p.spawn { .. }` and `p.spawn f(x)` put a task into the queue; a free thread takes
the oldest one. A task may spawn tasks on the same pool and join them: a task that is joined before a thread has taken it
runs at once on a thread of its own.

### `Pool::drop` {#pool-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Runs where the pool goes out of scope. It does not wait: the threads finish the tasks in the queue and then end.

## Running tasks one after another

### `serial` {#serial}

```oof,item
pub Serial serial()
```

A new serial executor.

```oof
use std.io
use std.thread

u8 main() {
    log := thread::serial()
    first := log.spawn { io::println("one") }
    second := log.spawn { io::println("two") }
    first->join()
    second->join()
    0
}
```

```text
one
two
```

### `Serial` {#Serial}

```oof,item
pub struct Serial
```

One thread that runs the tasks spawned on it in the order in which they were spawned. Use it for work that must not
happen at the same time, such as writing to a log.

A task of a serial executor must not `join` or `cancel` another task, because that task could be waiting behind it in the
same queue. The compiler rejects this where it can see it and otherwise adds a check that panics.

### `Serial::drop` {#serial-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Runs where the executor goes out of scope. It does not wait: the thread finishes the tasks in the queue and then ends.

## Stopping a task

### `cancelled` {#cancelled}

```oof,item
pub u1 cancelled()
```

Whether someone called `f->cancel()` for the running task, or for a task that is waiting for it. A task is never
interrupted from outside; a long-running one calls this function from time to time and returns early. Outside of a task,
the result is always `false`.

```oof
use std.io
use std.thread
use std.time::{ Duration }

u8 main() {
    f := thread::spawn {
        while !thread::cancelled() { Duration::from_millis(1).sleep() }
        io::println("stopped")
    }
    f->cancel()     // asks the task to stop and waits until it has
    0
}
```

```text
stopped
```
