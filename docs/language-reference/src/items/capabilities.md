# Capabilities: `@nowait`, `@nopanic`, `@noalloc`, `@pure`, `@halts`

*Since 0.0.13 (preview), D170.*

Some code must not do certain things at all: an interrupt handler must not block, a real-time loop must not
allocate, a function that runs while a system is shutting down must not panic. A *capability attribute* on a
function states such a promise, and the compiler checks it:

| Attribute | The function, and everything it may call, never ... |
|---|---|
| `@nowait` | blocks: no `lock` block that another thread may hold, no join or cancel of a task, no task start, no blocking system call (sleeping, reading the console or a file, waiting on an address or for a process) |
| `@nopanic` | panics: no runtime check that may fail (also no [check of an unproven precondition](../conditions.md#checked-preconditions), *since 0.2.10, preview*), no integer operation whose overflow (or division by zero, or out-of-range shift) is not excluded, no `!!` or `oof e!!`, no allocation that panics when memory is exhausted (the fallible growth `try_push`, `try_reserve`, `try_append` reports it as an error instead, *since 0.0.12, preview*) |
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

(This section is about `@nowait`, `@nopanic` and `@noalloc`; `@pure` has rules of its own, see
[Pure functions](#pure-functions-pure).)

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

## Pure functions: `@pure`

*Since 0.2.1 (preview), D213.* `@pure` promises that a function has **no side effects**: calling it changes nothing
the caller can see, and its result depends only on its arguments (and on constant globals). Conditions and `assume`
may call pure functions, and the compiler reasons about such a call as a value of its arguments (see
[Calls of pure functions](../conditions.md#calls-of-pure-functions)).

```oof
@pure
u1 is_sorted([]u32 xs) {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] { return false }
    }
    true
}
```

A `@pure` function

- takes **no mutable link**: no `&mut T` or `[]mut T` parameter, no value that holds one (a struct with a `&mut`
  field), no `mut` receiver. It takes values, shared links and slices, and returns what it computes;
- reads **only constant globals**: no `mut`, `@tls` or `sync` global, and no global whose value holds an owner, a
  link, a raw pointer or a growable array (the memory it reaches may change: `*mut B P = new B(1)` cannot be read);
- does **no I/O**, never **waits** (no join, no task start), takes **no lock**, and does not ask whether its task is
  cancelled or ask the memory predicates (their answers can change while the arguments stay the same);
- calls **only functions without side effects**: what a callee does counts for the caller (see below), also the
  destructors that destructions run. A foreign function counts as pure only if its declaration in the `extern` block
  says `@pure` (a promise the compiler cannot check). A call through a function pointer needs a `@pure` function type
  (`@pure fn u1 (u32)`); a lambda converted to such a type is checked like a `@pure` function;
- uses **no raw pointers**: it does not dereference one, take a raw address or turn a value into a raw pointer.
  `unsafe` blocks are allowed otherwise (to call unsafe `@pure` functions).

It **may allocate and panic**; add `@noalloc` or `@nopanic` to exclude those. It may change its own variables and the
values moved into it (`v.push(x)` on its own growable array).

Like the other capabilities, `@pure` is **transitive** (*since 0.2.1, preview*): the compiler follows every call of
a function with a body, also the destructors that destructions run, and the side effects of the callee count for
the caller. The helpers in between need no attribute: a `@pure` function may call `u1 is_digit(char c)` if nothing
`is_digit` does or calls has a side effect. A callee that declares `@pure` is checked at its own declaration and
not followed. Functions that call each other (a recursion) are pure if none of them has a side effect.

A helper without the attribute may also take a mutable link: it then changes only what its caller passes, and a
pure caller can only pass links to its own variables and to the values moved into it (`bump(&mut count)` on a local
`count`). Only the functions that *declare* `@pure` must take no mutable link.

The check runs in every mode (conditions rely on it) and on every instance of a generic function. A broken promise
is one error at the function that labels the attribute, its own side effects and, for each call that leads to one,
the chain of calls down to it:

```text
error: `total` is declared `@pure`, but it has side effects
  3 │ u0 log(usize n) { io::println(f"{n}") }
    │                   ─────────────────── in `log`: writes text (I/O)
  4 │ @pure                   ── `@pure` is declared here
  5 │ u32 total([]u32 xs) {
  6 │     log(xs.len)
    │     ─────────── `total` calls `log` here, which has side effects
hint: move the side effect out of `log` (the labels lead to it) or out of `total`, or remove `@pure`
```

**Trait members.** A trait member may be declared `@pure`; then every implementation is `@pure` without an attribute
of its own and is checked like one (the error names the trait member). The members of `Eq` and `Ord` are `@pure`,
so `==`, `<` and the searches of the library stay pure for every element type. *Breaking:* an implementation of
`Eq` or `Ord` must not have side effects.

**Function types** carry `@pure` like the other capabilities (see below).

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

### Test runs of preconditions

*Since 0.2.2, preview* (D212). A panic site the compiler cannot exclude is not always reachable: a precondition may
rule out the inputs that reach it, or it may be too weak. Where preconditions bound the integer parameters of a pure
function, `--report=panics` also *runs* the function for inputs the preconditions admit, and shows an input that
panics although it meets them, under the site where it panics:

```oof
u64 fib(u64 n: n <= 100) {
    if n < 2 { return n }
    mut u64 a = 0
    mut u64 b = 1
    for _ in 1..n {
        next := a + b
        a = b
        b = next
    }
    b
}
```

```text
main.oof:6:17: in `fib`: an integer overflow is not excluded
  test run: `fib(94)` panics here (integer overflow), although it meets the precondition `n <= 100` (main.oof:1:16); the inputs 0..=93 pass
  hint: `n <= 93` would exclude it: of the 101 inputs the precondition admits, exactly those above 93 panic (a test run, not a proof)
```

The input is a *witness*: the precondition is too weak, and every caller the compiler checked against it may still
reach the panic. The lines are the result of a test, not of a proof: they are never an error or a warning and never
fail a build, and when no input panics the report adds nothing, since not finding a witness proves nothing.

- **Which functions.** The program's own functions (not liboof's, not instances of generic functions) whose
  parameters are all integers (at most four), with at least one precondition that compares parameters, sums,
  differences, products and quotients of them and constants, that may panic themselves or through what they call,
  and that are [pure](#pure-functions-pure), declared or inferred: neither they nor anything they call does I/O,
  waits, locks, starts a task or reads a global whose value may change. So a run affects nothing outside the
  process it runs in, and its result depends on its input alone. The globals are initialized before the runs; if
  the initializer of a global is not pure, nothing runs.
- **Which inputs.** The interval of each parameter is its type's range, narrowed by the comparisons with constants
  in the preconditions. With at most 1024 combinations every one runs, in ascending order. Otherwise at most 256
  run: first the boundary values (both bounds, the values next to them, and -1, 0 and 1 where they lie inside),
  then a sequence drawn from a fixed seed, in which small and large distances from the bounds are equally likely.
  Only inputs that meet the preconditions run. The inputs and their order are the same on every build.
- **The witness.** The smallest input that panicked. For a function of one parameter whose inputs were sampled,
  the compiler then bisects between the witness and the largest smaller input that passed, one run per step, until
  an input that passes lies next to one that panics: that one is the witness, the smallest failing input *found*
  (`big(294967296)` for `u32 big(u32 n: n >= 7) { n + 4000000000 }`), not proven the smallest, since not every
  input ran.
- **The hint.** For a function of one parameter, if every input the precondition admits ran and the inputs that
  panic are exactly the largest ones (or the smallest), the hint names the bound that excludes exactly them
  (`n <= 93`, `n >= 3`). Otherwise it names the witness only.
- **How.** The compiler builds the program once more, with a `main` that sets it up (globals) and runs the inputs
  one after another in a child process; when one panics, a new child continues with the next input. That costs a
  second C compilation, only when the report is requested and a function qualifies.
- **Time.** All runs of a build share a budget of 500 ms, split evenly among the functions (the environment
  variable `OOFC_PROBE_MS` sets it in milliseconds; `0` turns the runs off); one run is stopped after 100 ms. A run
  that is stopped is neither a pass nor a witness, and the inputs that did not run within the budget are not
  reported. A slow machine may therefore find less than a fast one, never something else.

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

## Termination: `@halts` and `@diverges`

*Since 0.2.8, preview (D-2026-12-13b).*

Every function is expected to **halt**: each call returns, raises its error, panics or exits the program after
finitely many steps. The compiler tries to prove that for every function, without annotations, and says where it
cannot.

| Declaration | Meaning | Inside the function | Calling it from `@halts` code |
|---|---|---|---|
| (nothing) | expected to halt | what is not proven is an *advice*: an information note in the editor and an entry of `--report=termination` | an error unless it is proven |
| `@halts` | must be proven to halt | every loop, recursion and call that is not proven is an **error** | allowed |
| `@halts(input)` | must be proven to halt *once its inputs arrive* | as `@halts`, but a wait for input (a read of the console, a pipe or a socket) is allowed | an error |
| `@diverges` | *may* run forever (it may also return) | no advice | an error |
| return type `never` | *never returns*: it ends the program, or runs forever | no advice if it is not proven to halt | allowed if it is proven to halt (it panics or exits), otherwise an error |

`@diverges` and `never` say different things. `@diverges` means "may not halt": the call may take forever, but if
it comes back it has an ordinary result (`@diverges u32 collatz_steps(u64 n)`). `never` means "never returns":
control does not come back (`never serve(..)`, `never exit(u8 code)`), whether the function ends the program or
runs forever. A function cannot be both `@halts` and `@diverges`.

```oof
@halts
u32 count(&Tree t) {                        // proven: both calls get what `t` owns
    mut n := 1 as u32
    if some(l) = &t.left { n += count(l) }
    if some(r) = &t.right { n += count(r) }
    n
}

@diverges
u32 collatz_steps(u64 start) { .. }         // nobody knows

never serve(&mut Server s) { loop { s.accept_one() } }
```

`@halts` is a capability like the others: function types carry it (`@halts fn u0 (u8)`), a function converts to
such a type only if it declares `@halts`, and a `@halts` function calls through pointers only of such types.
Together with `@nopanic` it says that every call returns normally. Unlike the other capabilities, `@halts` is not
broken by single operations: it needs a proof that every loop and every recursion ends.

**Trait members.** A trait member declared `@halts` promises it for every implementation: each implementation is
`@halts` without an attribute of its own and must be proven like a function declared `@halts` (the error names the
member), and declaring one `@diverges` or `@halts(input)` is an error: the member promises that every call ends in
any case. A call through a bound, `x.size()` on `T: Size`, relies on
the promise: in a generic `@halts` function it is proven, and an implementation that is not proven is an error at
the implementation, not at every generic caller. Without `@halts` on the member, each instance of the generic function
(`total[A]`) is checked through the body of the implementation it calls, as a call by name. `@halts(input)` on a
trait member is not passed on to the implementations (yet).

```oof
trait Size {
    @halts u32 .size()                      // every implementation must halt
}

@halts
u32 total[T: Size](&T x) { x.size() }      // proven: the call relies on `Size::size`
```

A function that calls a `@diverges` function, or a `never` function that runs forever, gets an advice at the call
until it says `@diverges` (or has the type `never`) itself: running forever does not spread silently. A function
that only calls a function that is not proven gets no advice of its own; the advice is where the proof fails. A
`@diverges` on a function that is proven to halt gets an advice too ("remove `@diverges`"). The advice is given for
the functions of the program itself, not for those of its dependencies and of the library.

### Waiting for input

A read of the console, a pipe or a socket returns once its input arrives, which no compiler can know; so does a wait
for another process or thread (the end of a child process, `poll`, opening a FIFO, which waits for a writer,
connecting to a Unix socket whose listener's queue is full). The
library functions that wait like this are declared `@halts(input)`: "halts once its inputs arrive". Writes are taken
to return, although a write to a full pipe waits for the process that reads it. A function that declares
nothing may call them without an advice (a program that reads its input is not suspicious), and so may a
`@halts(input)` function. A `@halts` function may not: the error points to `@halts(input)`.

```oof
@halts(input)
usize read_header(&mut Reader r, []mut u8 buf) {   // proven: it only waits for `r`
    r.read(buf[..8])
}
```

**Loops that input ends** (*since 0.2.8, preview*). A loop that reads until its input says otherwise waits for input
as well: a loop that is not proven otherwise, one of whose exits tests what a call that waits for input returns —
the value itself, a side of a comparison, or the optional or result it matches, also after copies and `!`. The call
may wait itself (a function declared `@halts(input)`) or through the functions it calls, if waiting is all that
keeps them from being proven:

```oof
@halts(input)
u32 count_lines() {                                 // proven once its inputs arrive
    mut line := new [char]
    mut n := 0u32
    while io::stdin().read_line(&mut line) { n +|= 1 }
    n
}
```

Such a loop ends once its inputs arrive, which is the assumption `@halts(input)` makes of the waits themselves
(here: that the input ends, or brings the value the loop waits for). A loop that a read merely happens in, whose
exits test something else, is proven or not by its own measure. *Before 0.2.8* a function declared `@halts(input)`
was checked only in programs that declared some function `@halts`; it is now checked in every program.

`@halts(input)` is not a capability of function types: a `@halts fn` pointer never holds a function that waits for
input. `halts = "all"` treats waits for input like `@halts(input)`. In the editor, hover over a function that halts
only once its inputs arrive says why: the call of a `@halts(input)` function it makes, or the call of a function
that waits for input.

### What is proven

A function is proven to halt if all of its loops and recursions are proven and everything it calls is proven
(destructors it runs and tasks it starts included; a task runs the initializers and destructors of its `@tls`
globals, and `main` those of all globals).

| Rule | Proves |
|---|---|
| counting | a loop whose condition compares a counter with a bound: the counter moves towards the bound in every round, the bound does not change. `for` over ranges, arrays, slices and growable arrays that the loop does not resize, `while i < n` |
| measures from the range analysis | counters whose step is not a constant but known to be at least 1 (`i += n.max(1)`), halving and shifting towards 0 (`while x != 0 { x /= 2 }`), doubling (also saturating, `slots = slots +| slots` from a positive start, *since 0.2.8*), `i != n` where `i <= n` is known, `i + 1 < n`; one counting comparison of an `&&` condition is enough |
| draining | `while some(x) = work.pop() { .. }` and `while k < work.len { work.pop() }` without a `push` to `work` |
| a proven depth | a recursion whose depth the [stack analysis](../hbc/stack.md#recursion-with-a-proven-depth) bounds: a parameter that decreases to a bound (`fuel - 1` with `fuel <= 50`), or a cursor measure over fields (`s.toks.len - s.at` in a recursive descent parser), also in a cycle of several functions and also when only the input bounds it |
| decreasing parameter | `f(n - 1)` on an unsigned parameter, without a bound |
| descent along owners | a recursion that calls itself only on what its parameter *owns* (`&t.left`, an element of an owned array, the variant of an enum), and a loop that moves a cursor to what the current object owns (`cur = n.next` over owners). Sound because the heap is an [ownership forest](../hbc/ownership-forest.md): no object owns itself. The structure must not grow before the recursive call: storing an owner into it is allowed only where no recursive call follows, in a function with one recursive call per activation (walk down, then insert) |

| a declared measure | a `while` or `loop` with `decreases e`, a function that calls itself with `decreases e` (see [Measures](#measures-decreases)), *since 0.2.8* |

Not proven (yet): loops that end when a call says so (reading input, iterators), walks along links (`parent`,
`prev`, rings), counters and bounds kept in fields, saturating steps under an inclusive bound (`while i <= n { i +|= 1 }` stalls at the maximum), calls through function pointers
whose type does not say `@halts`. Two more calls are not proven: a call through a `@halts` pointer in a function
that a function used as a value reaches (the pointer may hold that function, and the calls form a cycle), and a
`join` of a future that the function received from outside (the task behind it was started elsewhere). A call of a
foreign function is not proven either if a function may come back through it: if the program converts anything to a
raw pointer or passes a function or a raw pointer to a foreign function (such as a comparison handed to `qsort`),
every function used as a value may be called by foreign code, and a foreign call is not proven if such a function
reaches the caller. Programs without such `unsafe` code are not affected.

Waiting for a `lock` ends once the other holders of the storage leave their critical sections. Nothing blocks inside
a critical section (deadlock freedom), so a wait is proven if every function that may hold the same storage is proven
to halt; locks of global variables are told apart, every other `sync` storage counts as one.

What the proofs take for granted: foreign functions return unless they are declared `@diverges` or wait for input
(`@halts(input)`). With `--no-cycle-checks` nothing is proven by descent along owners, neither recursions nor loops
that walk a structure, since the ownership forest may then have cycles.

### Measures: `decreases`

*Since 0.2.8, preview.*

Where the compiler does not find a measure itself, the program can write one: an unsigned integer that every
iteration of a loop, or every recursive call of a function, makes smaller. It cannot fall below 0, so the loop (the
chain of recursive calls) ends. The measure follows the head of a `while` or `loop` (after its invariant) or the
signature of a function (after its postcondition):

```oof
u32 search([]u32 xs, u32 key) {
    mut lo := 0usize
    mut hi := xs.len
    while lo < hi decreases hi - lo {
        mid := lo + (hi - lo) / 2
        if xs[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    lo as u32
}

u64 digits(u64 n) decreases n {
    if n < 10 { return 1 }
    digits(n / 10) + 1
}
```

- A loop's measure reads the variables visible before the loop (also their fields and `.len`), a function's its
  parameters, with literals and `+`, `-`, `*`, `/`, `%`. It must be an unsigned integer; it cannot call functions,
  read globals or read through links (the program computes it, see below). `decreases` is not a keyword: it is a
  measure only in these two places.
- **The check.** The values a loop's measure reads are taken at the head of the loop, before its condition; every
  iteration that goes on (the end of the body, `continue`) compares the measure now with the measure then. Before
  every call of itself (by name), a function compares the measure of the arguments with that of its parameters.
- The compiler proves the check where the facts it knows show it (`i += 1` under `i < n` for `n - i`, `n / 2`
  under `n >= 2` for `n`, both of the examples above: it decides the check on each path into the end of the
  iteration, see [relations across branches](../conditions.md#relations-across-branches-and-loops)); then nothing of
  the measure remains in the program. Otherwise the check `M` stays and
  runs: it is reported like the checks of hybrid borrow checking (`--report`, an advice in the editor), and if the
  measure did not decrease the program panics ("the measure did not decrease (from 7 to 7)"). Either way the loop
  or the recursion ends, so it counts as proven, also for `@halts`. `--strict` and `--static` reject an unproven
  measure.
- The measure is computed with ordinary checked arithmetic, so it must be defined where it is computed: `n - i` in
  `while i < n decreases n - i { i += 2 }` overflows at the end of the iteration that steps past `n`, and the
  program panics there. Keep the measure defined at the end of every iteration (`i += 2` with `while i + 1 < n`).
- A measure is not checked on a `for` loop (these are proven by counting), across a cycle of several functions, or
  for calls through function pointers. So a function that also calls itself through a pointer (`p := f; p(n + 1)`)
  is not proven by its measure, even where the compiler knows that the pointer holds the function itself: the
  error names that call.

### Errors

A `@halts` function that is not proven is one error, which lists every place where the proof fails, with why and
how to prove it, and the chain of calls down to each such place in the functions it calls:

```text
error: `checksum` is declared `@halts`, but it is not proven to halt
  note: `@halts` is declared here
  note: `checksum` calls `search` here, which is not proven to halt
  note: in `search`: this loop is not proven to end: its condition compares values that do not count
  note: hint: count with a local variable (`i += 1`) against a value that the loop does not change ..
```

### The setting and the report

`halts` in `poof.toml` (`--halts=..`): `"advice"` (the default), `"all"` (what is not proven is an error in every
function of the package that is not declared `@diverges` or endless by its type; each of its foreign functions
must say `@halts` or `@diverges`), `"off"` (no advice). Functions declared `@halts` are checked in every mode.

`--report=termination` prints the advice on the program, and with `--diagnostics=plain` one entry per place of the
whole program (the library included) where a proof fails, then the counts:

```text
main.oof:4:5: in `steps`: this loop is not proven to end: its condition compares values that do not count
  Why: a loop is proven if one side of its condition moves towards the other in every round ..
  How to prove it: count with a local variable (`i += 1`) against a value that the loop does not change ..
main.oof:8:11: in `main`: calls `steps`, which is not proven to halt
termination: 0 of 2 functions proven to halt (foreign functions are taken to return unless declared `@diverges`)
  program: 0 of 2 proven, 2 not proven, 0 of type `never`, 0 declared `@diverges`
  loops: 0 of 1 proven
  recursions: 0 of 0 proven (0 by a bounded measure, 0 by a cursor measure, 0 by a decreasing parameter, ..)
  not proven: 1 x loop with a comparison that does not count
```

`--report=termination-json` prints the same as JSON, like `--report=json`: `functions` (each with its `item` path,
`location`, `group`, `status` — `proven`, `not_proven`, `never` or `diverges` — whether it halts once its inputs
arrive, its declaration and the `@halts` trait member it implements), `sites` (each with a stable snake-case `kind`
such as `loop_no_counter` or `mutual_recursion`, the callee, and `what`, `why` and `how` as in the text), `calls`
(the functions that are not proven only because of a call) and the counts as `summary`.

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
