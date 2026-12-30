# The instrumentation report

The report tells you what your program still does at run time for its safety: every check, why the compiler could not
prove it, and how to get rid of it. If the report is empty, the compiler has proven everything.

```console
oofc check editor.oof --report      # prints the report, builds nothing
poof check                          # the same for a project
```

`poof run` and `poof build` print only a summary and the checks that are new since the last build
([Runtime checks after a build](../../../poof-reference/book/commands.html#runtime-checks-after-a-build)).

Here is a small editor in which a shape is deleted while it may be selected:

```oof,report
struct Shape(u32 id)
struct Editor([*Shape] shapes, ?&Shape selected)

u0 delete_last(&mut Editor e) {
    if some(s) = e.shapes.pop() { discard s }        // is `s` still selected?
}

u0 select(&mut Editor e, usize i: i < e.shapes.len) {
    e.selected = &*e.shapes[i]
}

u8 main() {
    mut e := Editor(new [*Shape], none)
    e.shapes.push(new Shape(1))
    if e.shapes.len > 0 { select(&mut e, 0) }
    e.selected = none
    delete_last(&mut e)
    0
}
```

```text
delete_last (main.oof:4)
L0001  check (invariant) lifetime        main.oof:5:45
destroying a temporary value at the end of the scope, and the compiler cannot prove that no link still points into it
What is checked: before the value is destroyed, the program checks at run time that no link still points into it; if one does, it stops with a panic instead of leaving a dangling link.
Why it can't be proven: the field `Editor.selected` can hold links into a `Shape`, and the compiler does not track which object a link points to once it is stored in another object or passed on.
Needs: l0001 in `select` main.oof:9:18   counts the link stored in `e.selected` so that the check in line 5 can see it
```

You read it from top to bottom: the function, the check, the line. Then what is checked, why the compiler needs the check,
and (left out here) how to remove it. The last line names an operation that only this check needs: counting the links
that `select` stores.

The report is **complete**. Every operation that the compiler inserts for memory safety is in it or in its last line. A
more precise compiler may prove more, but it never leaves out a check that is there.

## Entries

| Part | Example | Meaning |
|---|---|---|
| identifier | `L0001` | the letter of the [check](runtime-checks.md#checks) and a number |
| kind | `check` | see below |
| category | `lifetime` | the kind of check in words |
| location | `main.oof:5:45` | the operation that is checked |

The kinds are:

| Kind | Meaning |
|---|---|
| `check` | an operation that may panic |
| `check (invariant)` | a check that depends on the data of the program ([below](#invariants-and-gaps)) |
| `check (assumed)` | the check of an [`assume`](assume.md) statement; only with `--report=all` |
| `test` | a [memory predicate](assume.md#memory-predicates) outside of `assume`, for example `if unlinked(x)`; it never panics |
| `bookkeeping` | an operation that keeps data for a check |
| `unsafe` | a piece of [unsafe code](../unsafe.md), which nobody checks |
| `blocking` | an operation that may wait for another thread; only with `--report=all` |

Numbers start at 1 in every function, for each letter. So changes in other functions do not change them. A function
together with an identifier (`delete_last`, `L0001`) names one check, also in a panic message.

## Checks and their bookkeeping

Bookkeeping exists only for checks. So the report shows it below the check that needs it, also if it is in another
function or file. If several checks need the same operation, it appears below each of them. When the last of these checks
is gone, the bookkeeping is gone, too.

The text of a check has these parts:

- **What is checked**, and what happens if the check fails.
- **Why it can't be proven:** each reason, and what the compiler does not know.
- **Why the old value may not be `none`:** if an optional is overwritten. An optional that is `none` needs no check.
- **How to remove it:** changes after which the check may disappear.

## Generic code

A generic function is compiled once for each type it is used with ([Generics](../types/generics.md#monomorphization)).
The report lists each version on its own, because a check may be needed for one type and not for another. The name shows
the types:

| Item | Name in the report |
|---|---|
| generic function | `max[i32]`, `array::max[Version]` (from the module `std.array`) |
| function of a generic type | `Stack[*Item]::push`, `Pair[u8, u1]::left` |
| function of a trait with a body | `cmp::Version::lt` (from the module of the trait) |
| function that the compiler generates | `*Tree::clone` |

## Checks inside the library

A check inside a function of the library is there because your program calls the function. So the report lists it at your
call. It names the library function, the place in the library, and every call of your code that leads to it:

```oof,report
use std.collections::{ Map }

pub u0 copy_entry(&mut Map[u32, u32] m, u32 from, u32 to) {
    if some(value) = m.get(&from) {
        discard m.insert(to, *value)
    }
}
```

```text
R0001  check           relocation      main.oof:5:17
`push` onto `this.entries` may relocate its buffer, and the compiler cannot prove that no link or slice points into its elements
When it fails: only if a link from `m.get(&from)` is still in use when `m.insert(to, *value)` makes the array grow. Otherwise it passes, at the cost of testing a counter: code that does not keep such a link across the call is fine as written.
How to remove it: call `m.get_copy(&from)` instead of `m.get(&from)`: it returns a copy of the value instead of a link into the elements. The check disappears once your code takes no links into them.
Inside: `collections::Map[u32, u32]::insert` at <std.collections>:82:9
Called at: main.oof:5:17 `m.insert(to, *value)`
```

## Unsafe contexts

Every `unsafe` block or call is an entry with the letter `U`. It does nothing at run time. It marks a place where the
programmer is responsible for memory safety ([Unsafe code](../unsafe.md)). If a program has no checks and no such entries,
the compiler alone has proven its memory safety.

If the code calls foreign functions declared [`@noescape`](../items/extern.md#noescape) and passes them pointers, the
entry names what the compiler assumes: that C does not keep these pointers, nor pass them on as numbers.

## Arithmetic checks

Integer operations [panic](../types/primitive.md) if their result does not fit, or on a division by zero. The report
lists each of them that the compiler cannot prove to be fine:

| Letter | Operations | Fails if |
|---|---|---|
| `V` | `+`, `-`, `*`, `-x`, `<<`, `>>` | the result does not fit the type, or the shift is as wide as the type or wider |
| `Z` | `/`, `%` | the divisor is 0, or the smallest value of a signed type is divided by -1 |

```oof,report
pub u32 average(u32 points, u32 rounds) { points / rounds }
```

```text
Z0001  check           arithmetic      main.oof:1:43
`points / rounds` divides by a value that may be 0, and the compiler cannot prove that it is not
How to remove it: add the precondition `rounds != 0` to the parameter `rounds` of `average` (`u32 rounds: rounds != 0`); the callers then show it where they call `average`. Or, if callers may pass `rounds == 0`, return an optional (`?u32`): test `rounds != 0` and return `none` otherwise.
```

- Operations that cannot panic have no entry: `+%`, `+|`, methods like `try_add`, and every operation whose values the
  compiler knows to be small enough, for example from a test before it or a [precondition](../conditions.md).
- A sum has no entry if the number of the elements times the largest one fits the type. The length and the elements of an
  array literal are known, also in the functions that it is passed to, if all their calls pass such arrays:
  `[1, 2, 3].sum()`. For other arrays, test the length and add in a wider type:

  ```oof,static
  u64 total([]u32 xs) {
      if xs.len > 1_000_000 { return 0 }
      mut u64 sum = 0
      for x in xs { sum += x as u64 }      // at most 1_000_000 times the largest `u32`
      sum
  }
  ```

  The variable may be changed only by additions and subtractions, and the loop needs a counter that every round moves in
  the same direction, as `for` loops have.
- An operation inside the library is listed at the call in your program that leads to it, like the
  [other checks](#checks-inside-the-library) there: `(0..=n).len()` counts one more than `n`, which may not fit.
- If a function has several, only the first is explained. `--report=all` explains all of them.
- `--no-arith-report` (`arith-report = false` in `poof.toml`) leaves them out.
- [`--static=arith`](static-mode.md#categories) makes them errors. So does `--strict=arith`, which still allows the checks
  that the program writes with `assume`.

`--report=panics` lists everything that can make a function panic, and
[tries out inputs](../items/capabilities.md#test-runs-of-preconditions) that do.

## Deliberate leaks

`ignore(p)` gives up an [owning raw pointer](../types/indirection.md#owning-raw-pointers) without freeing its memory. It
is written in the source, so the report does not list it.

## Explicit operations

The report leaves out what the program asks for in its source: the locks and views of a `lock` block, the views of a
`match` arm, and the check of an `assume`. `--report=all` (or `report = "all"` in `poof.toml`) lists and counts them,
too. If such an operation needs bookkeeping, the last line says so:
`0 bookkeeping operations (+2 for explicit operations, see --report=all)`.

A check that such an operation causes somewhere *else* is listed as usual, for example an access check (`A`) in a
function that may run while a value is locked.

## Reasons

The sentences under *Why it can't be proven* are about one of these causes:

| Cause | Meaning |
|---|---|
| unknown callee | a call through a function pointer or of an `extern` function, whose effects are not known |
| unknown caller | such a call may run the destruction while a function further up still holds a link into the value |
| stored link | a link is stored in an object, so it does not end with a scope |
| path join | something holds on some paths to this point, but not on all |
| loop | something holds in the first iteration, but perhaps not in later ones |
| dynamic index | the element depends on a value that is computed at run time |
| parameter | it depends on what the callers pass |
| held view | the function itself holds a view (`lock`, a `match` arm, a task) that may conflict |
| heap target | links may point into an object that the compiler [does not follow](lifetime.md#links-into-owned-storage) |
| threads | another thread may use the storage |
| destructor | nothing links into the value before its destruction, but a destructor that runs first may leave a link into it |
| maybe some | an optional is destroyed or overwritten and may not be `none` |
| removal | an object was removed from a structure that stays ([below](#invariants-and-gaps)) |

The reports of access checks name what holds the view, because each case has a different solution: use the name that the
`lock` block binds, copy what you need out of a `match` arm, or join the task first.

## Invariants and gaps

Most checks remain because the compiler does not see why the program is right. A small rewrite often removes them.

Some checks are different. They depend on the data: whether a deleted shape is still selected, or whether another unit
still targets the one that has died. No compiler can read this from the code around the check. The report calls such a
check **check (invariant)**. It is a lifetime check on an object that was removed from a structure, while the structure
stays and other objects may link to the removed one. In C, a mistake here leaves a dangling pointer. In oof, the program
panics.

Such a check is worth keeping. Or handle the case yourself, so that the check never fails:

```oof
struct Shape(u32 id)
struct Editor([*Shape] shapes, ?&Shape selected)

u0 delete_last(&mut Editor e) {
    if some(s) = e.shapes.pop() {
        if !unlinked(s) { e.selected = none }        // it was selected
        discard s
    }
}

u8 main() {
    mut e := Editor(new [new Shape(1) as *Shape], none)
    if e.shapes.len > 0 { e.selected = &*e.shapes[0] }
    delete_last(&mut e)
    if e.selected == none { 0 } else { 1 }
}
```

A check that also has another reason, or that belongs to the removal of a whole group of objects, is listed as a normal
`check`. [Static mode](static-mode.md) rejects both kinds.

## Object invariants

The compiler finds rules that hold for all objects of a type, for example "the next node's `prev` leads back to this node"
([Object invariants](runtime-checks.md#object-invariants)). If such a rule would remove a lifetime check, but does not
hold, the report names the rule and the assignment that breaks it, with its location:

```text
Why it can't be proven: the fields `Node.prev` and `List.tail` can hold links into a `Node`; the slot would be known
to be empty if this held everywhere: the target of List.tail has Node.next == none which rests on: the target of
List.tail is owned by its holder (it does not: the target of the link may not be owned by the object that holds it
at a return of steal_tail; the write at list.oof:102:35 in `steal_tail` breaks it), ...
```

Here, `steal_tail` moves a node from one list to another. Fixing it removes this check, and all others that need the
rule. If you know for another reason that the field is `none`, an [`assume`](assume.md) says so.

If no such rule would be enough, the report says at which point the proof ends.

A function that stores a pointer where the compiler does not follow it can't use these rules, and breaks those it might
change. The report names that statement in both cases:

```text
... the invariants of the data structures are not used in `give`, because it stores a pointer where the compiler does not
follow it, at shop.oof:19:5 in `give`
... (it does not: a pointer is stored where the compiler does not follow it in main; the write at shop.oof:28:10 in `main`
breaks it)
```

If you move the statement to a function of its own that does not touch the structure, the rules hold for the rest.

## Lifetime checks of live link variables

If a link in a local variable makes a lifetime check fail, and the variable is used afterwards, the program is rejected
instead ([How long a link lives](lifetime.md#how-long-a-link-lives)). So this is never an entry. Lifetime checks in the
report are about links that are stored somewhere, or about links of callers.

## Refuted checks

If the compiler sees that a check fails *every time* it runs, the program does not compile. An example is a value that is
destroyed while a stored link certainly points to it, or a `lock` inside a `lock` that waits for itself.

- This holds even if a particular run never reaches the check, like for every compile error.
- It does not hold for code that can never run, for example the `catch` part for a function that never fails. There the
  check stays.
- A `push` moves the elements only when the array is full. So a `push` that a stored link forbids is checked at run
  time. If a link *variable* into the elements is used afterwards on every path, it is an error
  ([Relocation checks](runtime-checks.md#relocation-checks)).

With `--hbc=full`, all of this is left to the checks.

## Output

| Option | Output |
|---|---|
| `--report` | source excerpts (see [below](#output-on-the-terminal)) |
| `--report --diagnostics=plain` | plain text, as in the examples on this page |
| `--report=all` | with the [explicit operations](#explicit-operations) |
| `--report=json` | JSON for tools |
| `--report-file=<path>` | writes the report to a file |

`--hbc=full` turns off all proofs. The program then runs every check, and the report lists every operation. The
identifiers are the same as without the option, so they do not change when the compiler learns to prove more.

There are reports about other questions, too: `--report=waits`, `--report=panics` and `--report=allocs`
([capabilities](../items/capabilities.md#reports)), and `--report=termination`
([termination](../items/capabilities.md#termination-halts-and-diverges)).

### JSON

The object has the fields `items` (one per function, each with its `item`, `location` and `entries`) and `summary`, and
the following ones if they are not empty:

| Field | Content |
|---|---|
| `subsumed` | [subsumed checks](#subsumed-checks) |
| `solver_proven` | what [the solver](#proven-by-the-solver) proved |
| `locks` | every `lock` block on `sync` storage, and [what it costs](../concurrency.md#locks-that-cost-nothing): `lowering` is `"none"`, `"atomic"` or `"lock"`, for the block and for each of its `targets` |
| `stack` | the [stack bounds](stack.md#bounds), only from `oofc build`: `entries` (each with `entry`, `bytes`, `checked` and `unbounded`), `reserve` and `external` |

An entry has these fields:

| Field | Content |
|---|---|
| `id`, `kind`, `category`, `location` | as in the text |
| `operation`, `message` | what happens; the headline |
| `explanation` | the sentences of the text report |
| `checks`, `reasons`, `unproven`, `hints` | the same as short phrases |
| `fixes` | changes to the source, each with `title`, `location` and `insert`, and `replaced` (a number of bytes) if it replaces text |
| `observed_by` | for bookkeeping: the checks that need it |
| `inside`, `called_at`, `links_from` | for checks [inside the library](#checks-inside-the-library) |

The `summary` counts `checks`, `assumed`, `invariant`, `bookkeeping`, `explicit_bookkeeping`, `unsafe`, `blocking`,
`tests`, `functions`, `stack_checks` and `subsumed`, the operations that were `instrumented` and `eliminated`, and the
checks `by_category`.

## Hints for bounds checks

For a bounds check (`B`), the report often says exactly which fact is missing.

### Missing preconditions

A function may rely on something that only its callers know. The compiler then suggests a
[precondition](../conditions.md#preconditions):

```oof,report
struct Player([char] name, u32 score)

pub &Player best([]Player players) {
    mut usize top = 0
    for i in 1..players.len {
        if players[i].score > players[top].score { top = i }
    }
    &players[top]
}
```

```text
B0003  check           bounds          main.oof:8:6
Why it can't be proven: `top` is smaller than `players.len` on every path except when `players` is empty: then `top` is 0.
How to remove it: add the precondition `players.len > 0` to the parameter `players` of `best` (`[]Player players: players.len > 0`); the callers then show it where they call `best`. Or, if callers may pass an empty `players`, return an optional (`?&Player`): test `players.len > 0` and return `none` otherwise.
```

Editors offer the precondition as a quick fix. The compiler suggests one only if it has tried it: with this precondition,
the check is gone. The question then moves to the callers. If the compiler cannot prove the precondition at a call, that
call [checks it](../conditions.md#checked-preconditions).

| The index is | Suggested precondition |
|---|---|
| a parameter | `i < a.len`; `i < N` for an array `[T; N]` |
| below a parameter (`for i in 0..n`) | `n <= a.len` |
| `row * n + col`, with `row` and `col` below `n` | `n * n <= grid.len` |
| a constant, or below the length on every path but one | `a.len > k` |

[Arithmetic checks](#arithmetic-checks) get such hints as well: `d != 0` for a divisor, `b <= a` for an unsigned
`a - b`, or the largest bound for which a sum cannot overflow.

**Shared storage.** For an array in [`sync` storage](../concurrency.md#shared-variables), a precondition does not help:
other tasks may change the length before the function gets the lock. Test the index inside the `lock` block instead. While
the block runs, the length stays the same:

```oof,static
sync [u32] scores = new [0u32, 0]

u0 reward(usize i) {
    lock scores as mut s {
        if i < s.len { s[i] +|= 10 }
    }
}

u8 main() {
    reward(1)
    0
}
```

### Other hints

| What the compiler sees | Advice |
|---|---|
| the index is below a variable that is not the length (`for i in 0..n { a[i] }`) | use `for i in 0..a.len`, or test `n <= a.len` first |
| the same index expression was checked before (`a[x as usize]` twice) | store the index in a variable |
| the index comes from memory, a call or a remainder | test it, or use [`get`](../../../stdlib-reference/book/array.html), which returns `none` instead of panicking |
| a loop over the array calls a function that may change its length | move the call out of the loop, or take a slice before the loop: the length of a slice never changes |

In all other cases the advice is to write `for x in a` or `for i in 0..a.len`.

## Subsumed checks

If an earlier check already guarantees that a later one passes, the later one is
[left out](runtime-checks.md#subsumed-checks). The plain text report lists it with the check that covers it:

```text
erased by subsumption
  A0006  erased          step            particle.oof:3:2: subsumed by the check A0003 at particle.oof:2:28
```

## Proven by the solver

For some conditions, the compiler asks an external prover, z3 ([The solver](../conditions.md#the-solver)). They cost
nothing at run time either. The report lists them separately, because their proof depends on another program:

```oof,report
u32 area(u32 w, u32 h: w <= 1000 && h <= 1000 && w * h <= 10000) { w * h }

pub u32 square(u32 a: a <= 100) { area(a, a) }
```

```text
proven by the solver (z3)
0 checks, 0 bookkeeping operations, 0 unsafe contexts, in 0 functions; 1 of 1 runtime operations eliminated statically; 1 condition proven by the solver
```

With `--solver=none` nothing is proven this way.

## Summary

The last line of the report counts what is left:

```text
2 checks (1 relocation, 1 stack), 0 bookkeeping operations, 0 unsafe contexts, in 1 function; 44 of 46 runtime operations eliminated statically
```

- The checks are counted by category. After a semicolon follows how many of them are invariants or assumed.
- "44 of 46" says how many operations the compiler has proven unnecessary. The rest, here 2, are the checks, bookkeeping
  operations and tests that remain. Arithmetic checks are not part of these two numbers.
- With `--hbc=full`, the line ends with `[full instrumentation]`.
- If the program uses parts of the [runtime that is written in oof](../stdlib/index.md#the-runtime-in-oof), their
  number and their `unsafe` blocks are counted at the end.

The compiler prints this line after every build and check, with `hbc:` in front.

## Output on the terminal

By default, errors, warnings and the report are shown with the source code. The operations that a check needs are marked
in the same picture:

```text
Advice: runtime check L0001 in `delete_last`: destroying a temporary value at the end of the scope, and the compiler
        cannot prove that no link still points into it
   ╭─[ editor.oof:5:45 ]
   │
 5 │     if some(s) = e.shapes.pop() { discard s }
   │                                             ┬
   │                                             ╰── lifetime check (invariant)
   │
   ├─[ editor.oof:9:18 ]
   │
 9 │     e.selected = &*e.shapes[i]
   │                  ──────┬──────
   │                        ╰──────── counts the link stored in `e.selected` so that the check in line 5 can see it
   │
   │ Note 1: What is checked: ...
───╯
```

| Option | Effect |
|---|---|
| `--diagnostics=pretty` | with source code (the default) |
| `--diagnostics=plain` | one line per location, `file:line:col: error: message`, followed by notes; easy to read for scripts |
| `--color=auto` | colours on a terminal, unless the environment variable `NO_COLOR` is set (the default) |
| `--color=always`, `--color=never` | always or never colours |

Editors show the same messages through the [language server](../../../compiler-reference/book/editors.html), with one note
per check.
