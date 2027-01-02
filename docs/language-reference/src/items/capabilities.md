# Capabilities: `@nowait`, `@nopanic`, `@noalloc`, `@pure`, `@halts`

Some code must not do certain things. A loop that fills the buffer of a sound card must not wait for a lock. A function
that shuts down a machine must not panic half-way. A *capability* is such a promise, written as an attribute of a
function, and the compiler checks it:

```oof
use std.io

@nowait @nopanic @noalloc
u32 mix(u32 h, u32 x) { (h ^ x) *% 16777619 }

@nowait @nopanic @noalloc
u32 hash3(u32 a, u32 b, u32 c) { mix(mix(mix(2166136261, a), b), c) }

u8 main() {
    io::println(f"{hash3(1, 2, 3) == hash3(1, 2, 3)}")
    0
}
```

```text
true
```

If somebody later adds a `push` or a lock to `mix`, the program no longer compiles.

| Attribute | The function, and everything it calls, never .. |
|---|---|
| `@nowait` | waits: for a lock that another thread may hold, for a task, for input or output, or by sleeping. Starting a task counts as well |
| `@nopanic` | [panics](../errors.md#panics): no runtime check that can fail, no possible overflow or division by zero, no `!!`, no allocation that panics when memory is exhausted |
| `@noalloc` | allocates memory on the heap: no `new`, no growing array, no task, no text put together at run time |
| `@pure` | has side effects ([Pure functions](#pure-functions-pure)) |
| `@halts` | runs forever ([Termination](#termination)) |

The attributes can be written on all functions, on methods, constructors and destructors, and on the functions of an
`extern` block.

A capability covers everything that the function calls, directly or not. The compiler follows the calls, so the functions
in between need no attribute.

## What breaks a capability

This section is about `@nowait`, `@nopanic` and `@noalloc`. The other two have rules of their own below.

```oof,error
use std.thread

sync [u32] log = []

u0 record(u32 x) { lock log as mut l { l.push(x) } }

@nowait
u0 on_event(u32 x) { record(x) }             // error: `record` may wait for the lock

@nopanic
pub u32 next(u32 x) { x + 1 }                    // error: `x + 1` may overflow

@nopanic
pub u32 next_or_max(u32 x) { x +| 1 }            // fine: stops at the largest number

u8 main() {
    task := thread::spawn { record(1) }          // another thread uses the lock
    on_event(2)
    task->join()
    0
}
```

The error lists the places that break the promise and the calls that lead to them:

```console
Error: `on_event` is declared `@nowait`, but it may wait
   ╭─[ main.oof:8:4 ]
 5 │ u0 record(u32 x) { lock log as mut l { l.push(x) } }
   │                    ────────┬────────
   │                            ╰── in `record`: acquires a lock that another thread may hold
 7 │ @nowait
   │ ───┬───
   │    ╰── `@nowait` is declared here
 8 │ u0 on_event(u32 x) { record(x) }
   │                      ────┬────
   │                          ╰── `on_event` calls `record` here, which may wait
```

What counts is what the compiler cannot exclude:

- A runtime check counts for `@nopanic` only if the compiler cannot prove that it succeeds. The
  [report](../hbc/report.md) explains why it could not.
- `a + b` counts only if the compiler cannot exclude an overflow. `+%` (wrapping) and `+|` (saturating) never panic.
- A `lock` block counts for `@nowait` only if another thread may hold the lock, and if it was not turned into a single
  atomic access ([Locks that cost nothing](../concurrency.md#locks-that-cost-nothing)).
- A call of a function that has the capability itself never counts. That function is checked at its own declaration.
- A foreign function counts, unless its declaration has the attribute. This is a promise that the compiler cannot
  check:

  ```oof
  extern "C" {
      @nowait @nopanic @noalloc i32 abs(i32 x)
  }

  @nowait @nopanic @noalloc
  pub i32 distance(i32 a, i32 b) { unsafe abs(a -% b) }
  ```

The hints of the error say how to remove each place, for example with `try_push` instead of `push`, `catch` instead of
`!!`, or by moving an allocation out of the function.

A generic function is checked for each type that it is used with.

**What does not count:**

- Freeing memory is not an allocation. Allocating memory is not waiting.
- A [stack overflow](../hbc/stack.md) counts for `@nopanic` only in recursive functions whose depth the compiler
  cannot limit.

## Pure functions: `@pure`

A `@pure` function has **no side effects**: calling it changes nothing that the caller can see, and the result depends
only on the arguments. [Conditions](../conditions.md#calls-of-pure-functions) and `assume` can call pure functions.

```oof,error
use std.io

@pure
pub u1 is_sorted([]u32 xs) {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] { return false }
    }
    true
}

u0 note(usize n) { io::println(f"{n} numbers") }

@pure
pub u32 total([]u32 xs) {                        // error: `note` writes text
    note(xs.len)
    mut sum := 0u32
    for x in xs { sum += x }
    sum
}
```

A `@pure` function

- has no parameter that gives write access: no `&mut T`, no `&mut sync T`, no `[]mut T`, no struct that holds
  one, and no `mut.` before its name,
- reads only global variables that never change and that own no memory and hold no links,
- does no input or output, does not lock, wait or start tasks,
- does not see whether an allocation failed: `try_push`, `try_reserve` and `try_append` are not allowed, because their
  result depends on how much memory is left. `push`, which ends the program then, is allowed,
- uses no raw pointers,
- calls only functions without side effects. These need no attribute, since the compiler follows the calls. A foreign
  function must be declared `@pure`.

It **may** allocate and panic, and it may change its own variables and the values that were moved into it. A helper
without the attribute may even take a mutable link, if the pure function passes it a link to one of its own variables:

```oof
u0 bump(&mut u32 n) { *n +|= 1 }

@pure
pub u32 count_zeros([]u32 xs) {
    mut count := 0u32
    for x in xs { if x == 0 { bump(&mut count) } }
    count
}
```

**In traits.** If a function of a trait is declared `@pure`, all its implementations must be pure. They need no attribute
of their own. The functions of `Eq` and `Ord` are declared so, so `==` and `<` never have side effects.

## Function types

A [function type](../types/functions.md) can require capabilities. They are written before `fn`:

```oof,error
@nowait
u0 dispatch(@nowait fn u0 (u32) handler, u32 event) { handler(event) }

@nowait
u0 on_tick(u32 t) { discard t }

u0 on_key(u32 t) { discard t }

u8 main() {
    dispatch(on_tick, 1)                // fine
    dispatch((t) => on_tick(t), 2)      // fine: the lambda is checked
    dispatch(on_key, 3)                 // error: `on_key` does not declare `@nowait`
    0
}
```

- A function converts to such a type only if it declares the capabilities.
- A function type converts to one with fewer capabilities, never to one with more.
- A function with a capability can only call function values whose type has it too.
- For `@pure`, the type is `@pure fn u1 (u32)`; for `@halts`, `@halts fn u0 (u8)`.

At the start of a declaration, an attribute before `fn` belongs to the type: `@nowait fn u0 (u8) handler = f` declares a
global variable. For a function that returns a function, put the return type in parentheses:
`@nowait (fn u0 ()) pick() { .. }`.

## Reports

The compiler can list all places of a program, including the library, that break a capability: with `--report=waits`,
`--report=panics` or `--report=allocs`. For this program

```oof,no_run
pub u32 ratio(u32 a, u32 d) { a / d }

u8 main() { 0 }
```

`oofc check main.oof --report=panics` prints:

```console
main.oof:1:31: in `ratio`: a division by zero (or an overflow) is not excluded
  Why: nothing in `ratio` excludes 0 for the parameter `d`: `a / d` panics when `d` is 0.
  How to remove it: add the precondition `d != 0` to the parameter `d` of `ratio` (`u32 d: d != 0`); ..
1 site may panic
```

Where the operation is part of a condition, the help starts with a test in front of it. `&&` evaluates its right side
only if its left side is true, so the operation then runs only with operands for which it cannot panic:

```oof
@nopanic
pub u1 is_free([]u8 seats, usize n) {
    // `n * n` alone may overflow; 4294967295 is the largest `n` for which it fits in 64 bits
    if n <= 4294967295 && n * n <= seats.len { return true }
    false
}

u8 main() { 0 }
```

Integer operations of your own code that may panic are also part of the normal report
([Arithmetic checks](../hbc/report.md#arithmetic-checks)).

### Test runs of preconditions

A precondition may be meant to exclude a panic, but not be strong enough. `--report=panics` tests this: it runs the
function with inputs that the precondition allows. In this example, `fib(94)` is too large for a `u64`:

```oof
pub u64 fib(u64 n: n <= 100) {
    if n < 2 { return n }
    mut a := 0u64
    mut b := 1u64
    for _ in 1..n {
        next := a + b
        a = b
        b = next
    }
    b
}
```

```console
main.oof:6:17: in `fib`: an integer overflow is not excluded
  test run: `fib(94)` panics here (integer overflow), although it meets the precondition `n <= 100` (main.oof:1:20);
  the inputs 0..=93 pass
  hint: `n <= 93` would exclude it: of the 101 inputs the precondition admits, exactly those above 93 panic
  (a test run, not a proof)
```

This is only a help. It is never an error, and if no input panics, the report says nothing, because that proves nothing.

- **Which functions are run:** functions of the program that are not generic, have one to four parameters, all of
  integer types, and at least one precondition on them, and that are pure, whether declared so or not.
- **Which inputs:** all of them if there are at most 1024. Otherwise at most 256: the limits of the allowed range, the
  values next to them, -1, 0 and 1, and a selection of others that is the same in every build. For one parameter, the
  compiler then searches for the smallest input that panics.
- **How long:** 500 ms for all functions together. The environment variable `OOFC_PROBE_MS` changes this, and 0 turns the
  runs off. A single run ends after 100 ms.

## The library

The functions of the [standard library](../stdlib/index.md) declare the capabilities that they have:

- The functions of `std.math`, `std.num`, `std.bits` and `std.atomic` that only compute are
  `@nowait @nopanic @noalloc`.
- The functions whose name starts with `try_` report every failure as an error, including exhausted memory. They are
  `@nopanic`, except for `try_push`, `try_reserve` and `try_append`, which can move the elements of an array and may
  need a [runtime check](../hbc/address-stability.md) that nobody holds a link to them.

A program that never panics can so still print:

```oof
use std.io

@nopanic
u8 main() {
    n := 42
    io::try_println(f"n = {n}") catch { return 1 }
    0
}
```

```text
n = 42
```

<a id="termination"></a>

## Termination: `@halts` and `@diverges` {#termination-halts-and-diverges}

A function *halts* if every call of it ends after a finite number of steps: it returns, fails, panics or ends the
program. The compiler tries to prove this for every function. Declarations say what is expected:

| Declaration | Meaning | If the compiler finds no proof | May be called from a `@halts` function |
|---|---|---|---|
| none | should halt | a note in the editor and in `--report=termination` | if it is proven |
| `@halts` | must halt | an error | yes |
| `@halts(input)` | must halt once its input has arrived | an error | no |
| `@diverges` | may run forever, or return | nothing | no |
| return type `never` | never returns | nothing | if it is proven to end the program |

```oof,error
struct Tree(u32 value, ?*Tree left, ?*Tree right)

@halts
pub u32 count(&Tree t) {                         // proven: a tree is finite
    mut n := 1u32
    if some(l) = &t.left { n += count(l) }
    if some(r) = &t.right { n += count(r) }
    n
}

@halts
pub u32 collatz_steps(u64 start) {    // error: nobody knows whether this always ends
    mut n := start
    mut steps := 0u32
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 }
        steps += 1
    }
    steps
}
```

With `@diverges` instead of `@halts`, `collatz_steps` is accepted: it says openly that the function may run forever.
A function that calls it gets a note until it says `@diverges` as well.

A panic counts as an end. A function that is `@halts` and `@nopanic` always returns.

**In traits.** If a function of a trait is declared `@halts`, every implementation must be proven to halt, and generic
code can rely on it:

```oof
trait Size {
    @halts u32 .size()
}

@halts
pub u32 total[T: Size](&T a, &T b) { a.size() +| b.size() }
```

### Waiting for input

A function that reads from the console or the network ends only when the input arrives, which no compiler can know. Such
functions are declared `@halts(input)`. So are functions that wait for another process.

```oof
use std.io

@halts(input)
u32 count_lines() {
    mut line := new [char]
    mut n := 0u32
    while io::stdin().read_line(&mut line) { n +|= 1 }
    n
}

u8 main() {
    io::println(f"{count_lines()} lines")
    0
}
```

```text
2 lines
```

A loop that goes on until its input says otherwise, like this one, counts as waiting for input.

- Functions without a declaration may call `@halts(input)` functions, and get no note for it. `@halts` functions may not.
- Writing output is assumed to end.
- There are no function types with `@halts(input)`.

### What is proven

A function halts if all its loops and recursions end and all functions that it calls halt. The compiler finds a proof for
these loops:

| Loop | Example |
|---|---|
| goes through a range or an array | `for x in xs` |
| counts towards a limit that does not change | `while i < n { i += 1 }` |
| also ends for another reason | `while i < text.len && text[i] != ' ' { i += 1 }` |
| moves two numbers towards each other | `while lo < hi { lo += 1; hi -= 1 }` |
| compares a value that is never smaller than its counter, or a limit that never exceeds a fixed one | `while d * d <= n { d += 1 }`, `while d <= n / d { d += 1 }` |
| makes a number smaller or larger by division, shifting or doubling | `while x != 0 { x /= 2 }` |
| empties an array and adds nothing to it | `while some(x) = work.pop() { .. }` |
| follows owners | `cur = n.next`, where `next` is an owner |

and for these recursions:

| Recursion | Example |
|---|---|
| makes an unsigned parameter smaller | `f(n - 1)` |
| continues with something that its parameter owns | `count(&t.left)` |
| has a [depth that the compiler can limit](../hbc/stack.md#recursion-with-a-proven-depth) | a parser that moves forward in its input |

Following owners always ends, since no object owns itself ([The ownership forest](../hbc/ownership-forest.md)). Following
links may not end, because links can form a circle.

Without a proof remain, for example, loops that walk along links, loops whose counter is a field, and calls of function
values whose type does not say `@halts`. Often a measure helps, as described in the next section.

The proofs assume that foreign functions return, unless they are declared `@diverges` or `@halts(input)`. A `lock` block
is proven to get its lock if all functions that may hold the lock halt. This relies on every waiting task getting its turn, which
is so for locks on whole variables. [Locks on parts of a value](../concurrency.md#hierarchical-locks) are not fair yet: a
task can wait for one without end while other tasks lock parts all the time.

### Measures: `decreases`

If the compiler finds no proof, you can name a *measure*: an unsigned integer that becomes smaller in every round of a
loop, or in every recursive call. It cannot fall below 0, so the loop or the recursion must end:

```oof
use std.io

@halts
// the first position with a value of at least `key`
usize search([]u32 xs, u32 key) {
    mut lo := 0usize
    mut hi := xs.len
    while lo < hi decreases hi - lo {
        mid := lo + (hi - lo) / 2
        if xs[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    lo
}

@halts
u64 digits(u64 n) decreases n {
    if n < 10 { return 1 }
    digits(n / 10) + 1
}

u8 main() {
    io::println(f"{search([2, 5, 9], 5)} {digits(1204)}")
    0
}
```

```text
1 4
```

- `decreases` follows the condition of a `while` loop, the word `loop`, or the parameters and the result conditions of a
  function. It is not possible for `for` loops, which count anyway.
- The measure is computed from numbers and local variables, their fields and their `.len`. For a function, it is computed
  from the parameters.
- The compiler proves that the measure becomes smaller. If it cannot, the program checks it at run time and panics with
  "the measure did not decrease". The [report](../hbc/report.md) lists this check. In both cases the loop counts as
  proven.
- The measure must not overflow, not even at the end of the last round. `while i < n decreases n - i { i += 2 }` panics
  if `i` steps past `n`; write `while i + 1 < n`.
- A measure covers calls of the function by its name, not through a function value.

### Errors

The error for a `@halts` function lists every place where the proof fails, in the function and in those that it calls,
and says how to prove it:

```console
error: `checksum` is declared `@halts`, but it is not proven to halt
note: `@halts` is declared here
note: `checksum` calls `search` here, which is not proven to halt
note: in `search`: this loop is not proven to end: its condition compares values that do not count
hint: count with a local variable (`i += 1`) against a value that the loop does not change, ..
```

### The setting and the report

The setting `halts` in `poof.toml`, or the option `--halts=`, says what happens with functions that declare nothing:

| Value | Meaning |
|---|---|
| `advice` | a note if a function is not proven to halt (the default) |
| `all` | an error, unless the function says `@diverges` or returns `never`. Foreign functions must say `@halts` or `@diverges` |
| `off` | nothing |

`--report=termination` lists all functions of the program and the library without a proof, with the reasons, and
`--report=termination-json` does the same as JSON for tools
([Options](../../../compiler-reference/book/options.html)).

## Interrupt handlers

An interrupt handler runs in the middle of other code, on the same thread. If that code holds a lock and the handler
waits for it, both stand still forever. So functions that are called by an interrupt should be declared `@nowait`, and
`@noalloc` as well if the allocator cannot be interrupted.
