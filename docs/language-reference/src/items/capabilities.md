# Capabilities: `@nowait`, `@nopanic`, `@noalloc`

*Since 0.0.13 (preview), D170.*

Some code must not do certain things at all: an interrupt handler must not block, a real-time loop must not
allocate, a function that runs while a system is shutting down must not panic. A *capability attribute* on a
function states such a promise, and the compiler checks it:

| Attribute | The function, and everything it may call, never ... |
|---|---|
| `@nowait` | blocks: no `lock` block that another thread may hold, no join or cancel of a task, no task start, no blocking system call (sleeping, reading the console or a file, waiting on an address or for a process) |
| `@nopanic` | panics: no runtime check that may fail, no integer operation whose overflow (or division by zero, or out-of-range shift) is not excluded, no `!!` or `oof e!!`, no allocation that panics when memory is exhausted (the fallible growth `try_push`, `try_reserve`, `try_append` reports it as an error instead, *since 0.0.12, preview*) |
| `@noalloc` | allocates heap memory: no `new`, no growth of a growable array (`push`), no task start (its task), no formatted output (its text buffer), no destruction of a recursive structure (the runtime's work list may grow) |

```oof
@nowait @nopanic @noalloc
u32 mix(u32 h, u32 x) { (h ^ x) *% 16777619 }

// the promises hold through the call chain: `hash3` only calls `mix`
@nowait @nopanic @noalloc
u32 hash3(u32 a, u32 b, u32 c) { mix(mix(mix(2166136261, a), b), c) }
```

The attributes are written on functions, methods, constructors and destructors, and on the functions of an
`extern` block. Unlike [static mode](../hbc/static-mode.md), which constrains only the code written in the static
region, capabilities are **transitive**: a function that calls an allocating function allocates. The compiler
follows every call (also the destructors that destructions run, and the targets of calls through function pointers
that it resolved), so no annotation is needed on the functions in between.

## What breaks a capability

A *site* is something a function does itself that a capability forbids. The compiler reads the sites from the
program after [hybrid borrow checking](../hbc/index.md), so only what remains counts:

- A `lock` block waits only if it still acquires a lock. A block that no other thread can contend for is erased,
  and a block that is one access to a one-word global becomes an atomic access ([Locks that cost
  nothing](../concurrency.md#locks-that-cost-nothing)); neither waits.
- A runtime check panics only if the analysis kept it. The error names the check as the
  [report](../hbc/report.md) does, with the reason why it could not be proven.
- An [`unreachable`](../expr/control-flow.md#unreachable) panics only if the compiler could not prove that it is
  never reached (its check `N` remains); a proven one is no site (*since 0.0.12, preview*).
- `a + b` panics only if the range analysis could not exclude an overflow; wrapping (`+%`) and saturating (`+|`)
  arithmetic never panic.

A call of a function with a body is not a site: its sites count for the caller. A call of a function that declares
the capability is not followed: that function is checked where it is declared, so every broken promise is reported
once, at the declaration it breaks. A call of an `extern` function is a site for every capability the function
does not declare: what foreign code does is promised, not checked (`@nowait @nopanic @noalloc i32 abs(i32 x)`).

A broken promise is a compile error at the function. It labels the attribute, the sites in the function itself and,
for every call that leads to a site, the chain of calls down to it:

```text
error: `on_event` is declared `@nowait`, but it may wait
  9 │ @nowait                      ── `@nowait` is declared here
 10 │ u0 on_event(i64 x) { handle(x) }
    │                      ───────── `on_event` calls `handle` here, which may wait
  7 │ u0 handle(i64 x) { record(x) }
    │                    ───────── `handle` calls `record` here, which may wait
  5 │ u0 record(i64 x) { lock log as mut l { l.push(x) } }
    │                    ───────────────── in `record`: acquires a lock that another thread may hold
```

The terminal shows at most six sites and six called functions per error and counts the others ("1 more site of
`f` is not shown here"); `--report=panics` (below) lists them all.

The help of the error says how to remove what it labels (*preview*): every kind of site has its own remedy, and the
help lists the remedies of the labelled sites and calls, each once, in order, with removing the attribute as the last
option. When some sites are not labelled, it points to the report for them:

```text
error: `record` is declared `@nopanic`, but it may panic
  5 │     log.push(x)
    │     ─────────── may grow a growable array (`push`); an allocation panics when memory is exhausted
    help: write `log.try_push(x)` instead: it fails with `HeapErr::OutOfMemory` (`std.mem`) instead of panicking
          when no memory is left; handle the error with `catch` or forward it with `!`; or remove `@nopanic`
```

An integer overflow is answered with bounds on the operands of its operator, its wrapping and saturating forms and
the `checked_` method of `std.num`; a division with a test of the divisor; `!!` with `catch` or `!`; a runtime check
with the advice of its [report](../hbc/report.md) entry; a call of a library function that has a `try_` form with
that form; `new`, a `lock` block or a join with moving it out of the function; a foreign function with declaring the
capability in its `extern` block.

*Preview.* In an editor, the error is split so that every location that breaks the promise is marked where it is:
each site in the function gets an error of its own at its exact span, and each call of a function that breaks the
capability gets one at the call, naming the callee and with the chain of calls down to a site as related locations.
Every one of them points at the attribute as related information. As a problem list shows them:

```text
main.oof:4:5: error: this may panic, but `ratio` is declared `@nopanic`: a division by zero (or an overflow) is not excluded
main.oof:4:5: error: this may panic, but `next` is declared `@nopanic`: calls `add`, which may panic
```

An integer operation or slice whose check remains carries the explanation of its runtime-check note (what is
checked, why it is not proven, how to remove it) and its quick fix, instead of the note; the other sites and the
calls carry their own remedy. The function name itself is not marked again in the editor.

A generic function is checked for each instance the program uses, like static mode. The check runs on the optimized
program; with `--hbc=full` (every check and every lock kept on purpose) it is not enforced.

## Function types

A function type carries capabilities as qualifiers, written before `fn`: `@nowait fn u0 (u8)`,
`@nowait @noalloc unsafe fn u0 (#u8)`. A call through such a pointer relies on them, so

- a function converts to a function type with capabilities only if it declares them; a function type converts to
  one with fewer capabilities, never to one with more (`@nowait fn u0 (u8)` to `fn u0 (u8)`);
- a lambda converted to a function type with capabilities declares them, and its body is checked like a function's;
- a function that declares a capability may call through a pointer only if the pointer's type has the capability
  too, a compile error otherwise (a `context` block runs on its own thread and is exempt).

```oof
@nowait
u0 dispatch(@nowait fn u0 (u32) handler, u32 event) { handler(event) }

@nowait
u0 on_tick(u32 t) { }

dispatch(on_tick, 1)                  // ok: `on_tick` declares `@nowait`
dispatch((t) => on_tick(t + 1), 2)    // ok: the lambda declares `@nowait` and keeps it
```

Capability attributes right before `fn` always qualify the function type: `@nowait fn u0 (u8) handler = f` declares
a global of type `@nowait fn u0 (u8)`. A function that returns a function type and declares a capability writes the
return type in parentheses: `@nowait (fn u0 ()) pick()`.

## Reports

`--report=waits`, `--report=panics` and `--report=allocs` list the sites of the whole program that break the
capability, one line each, with the function and the reason:

```text
main.oof:3:18: in `note`: acquires a lock that another thread may hold (a contended `lock` block)
main.oof:7:19: in `main`: waits for a task to end (`Future::join`)
2 sites may wait
```

*Preview.* An integer operation that may panic only because a fact about a parameter is missing comes with that
fact as a precondition (D242, [missing preconditions](../hbc/report.md#missing-preconditions)), in the list and in
the `@nopanic` error (there also as a quick fix):

```text
main.oof:1:23: in `f`: a division by zero (or an overflow) is not excluded
  Why: nothing in `f` excludes 0 for the parameter `d`: `a / d` panics when `d` is 0.
  How to remove it: add the precondition `d != 0` to the parameter `d` of `f` (`u32 d: d != 0`); the callers then show it where they call `f`. Or, if callers may pass `d == 0`, return an optional (`?u32`): test `d != 0` and return `none` otherwise.
```

*Since 0.0.9-preview* the integer operations of the program that may panic are also listed by the default
instrumentation report, as [arithmetic checks](../hbc/report.md#arithmetic-checks) (`V`, `Z`) with the same advice,
so `--report=panics` is needed only for the other kinds of panics and for the sites inside the library.

## The library

liboof declares the capabilities its functions keep, so that code with capabilities can call them: the integer
helpers of `std.num` and `std.bits`, the float helpers of `std.math` and every operation of
[`std.atomic`](../stdlib/index.md) are `@nowait @nopanic @noalloc`; `sal.time::monotonic_ns`, `wall_ns`,
`sal.process::pid` and `sal.sync::wake_one`/`wake_all` as well; `sal.time::sleep_ns`, `sal.sync::wait` and
`sal.thread::yield_now` are `@nopanic @noalloc` but may wait. Of `sal.net`, the functions that only create,
configure, inspect or close sockets are `@nowait @nopanic @noalloc`; accepting, connecting, the transfers, `poll`
and `resolve` may wait. The SAL interface declares them, so every port keeps
them. Every `try_` function of `std` is `@nopanic` (*since 0.0.12, preview*, D-2026-12-12d): it reports every
failure as an error, memory exhaustion included (`HeapErr::OutOfMemory`), so `@nopanic` code may read input
(`io::try_readln`), files, sockets and the environment, and print with `io::try_println` (which reports write
errors; printing itself never panics, see [`std.io`](../../../stdlib-reference/book/io.html#printing)):

```oof
use std.io

@nopanic
u8 main() {
    n := 42
    io::try_println(f"n = {n}") catch { return 1 }
    0
}
```

The plain forms (`io::readln`, ...) still panic. The growth
methods `try_push`, `try_reserve` and `try_append` are not `@nopanic` themselves, as their relocation check (no link
into the elements) depends on the caller; a `@nopanic` caller whose checks are proven may call them. The compiler
checks the declarations of the library like those of the program.

## Interrupt handlers

`@nowait` is the entry condition of interrupt handlers (D185, planned): a handler interrupts arbitrary code, possibly
code that holds a lock the handler would wait for. Interrupt handlers will also need `@noalloc` unless the allocator
is interrupt-safe.

## Limits

- Freeing memory (destroying an owner) is not an allocation.
- Allocating is not waiting: the allocator's internal locks are held briefly and never while waiting for anything.
- Stack overflow is not a panic site; [`--static=stack`](../hbc/stack.md#requiring-a-proven-stack) proves stack bounds. A function that is
  part of a recursion whose depth is not proven bounded checks the stack and counts as a panic site.
- With the ownership representation `descent` (`--ownership-repr=descent`) an ownership check may use the runtime's
  work list, which may grow on the heap; `@noalloc` does not see this.
