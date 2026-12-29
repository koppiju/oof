# Static mode

The compiler removes every runtime check it can prove unnecessary and keeps the others. By default it keeps them
silently: the program compiles, and the [report](report.md) lists what remains. Two stricter modes turn remaining
checks into compile errors, so that a program cannot gain a check unnoticed:

- **Strict mode** (`@strict`) is for code in which every runtime check must be *visible*. The compiler inserts none.
  Where a proof is missing, the program states the condition with [`assume`](assume.md), and that statement is the
  check.
- **Static mode** (`@static`) is for code in which no check may *run*. Everything must be proven at compile time,
  and `assume` is an error, too.

```oof
use std.io

@strict(bounds)
u32 checked([]u32 xs, usize i) {
    assume i < xs.len       // the check: panics if `i` is out of range
    xs[i]                   // proven by the line above, so there is no check here
}

@static(bounds)
u32 proven([]u32 xs, usize i: i < xs.len) {
    xs[i]                  // proven by the precondition, which the callers guarantee
}

u8 main() {
    io::println(f"{checked(&[4u32, 5, 6], 2)} {proven(&[4u32, 5, 6], 1)}")
    0
}
```

```text
6 5
```

Without arguments, as in `@strict` and `@static`, a mode covers every kind of check. Arguments name the
[categories](#categories) that it covers instead, here `bounds`; the checks of the other categories stay allowed:

| Mode | Checks of the compiler | Checks written with `assume` |
|---|---|---|
| default | allowed, reported | allowed, reported |
| `@strict`, `--strict` | errors | allowed, reported |
| `@strict(bounds)`, `--strict=bounds` | bounds checks are errors, others are allowed | allowed, reported |
| `@static`, `--static` | errors | errors |
| `@static(bounds)`, `--static=bounds` | bounds checks are errors, others are allowed | errors |

A mode is declared on a function, on an `impl` block for all of its methods, or for a whole module: `@!strict` or
`@!static(memory)` as the first item. A flag of the compiler declares it for the whole program: `--strict`,
`--static`, `--strict=bounds,arith`.

## Strict mode

In strict code, every runtime check is written in the source. Search for `assume` to find them all, as you search for
`unsafe` to find unsafe code. Without the `assume`, the function does not compile:

```oof,error
@strict(bounds)
u32 at([]u32 xs, usize i) {
    xs[i]                   // error: this would need a bounds check
}
```

```text
error: strict mode forbids the runtime bounds check B0001 in `at`: index into `xs`
hint: check it at run time where the program knows it holds: insert `assume i < xs.len`
```

The error says why the proof failed and offers both ways out: prove the condition, with a precondition or a test, or
check it at run time. Editors offer the precondition and the `assume` as quick fixes.

`--strict` and `--static` rely on what the declarations of [`extern` functions](../items/extern.md#noescape) promise:
they do not find a false `@noescape`.

`@strict(memory)` does the same for the checks of memory safety. Their conditions are
[memory predicates](assume.md#memory-predicates), such as `unlocked` (this thread holds no lock) or `unlinked(x)`
(nothing links to `x`). In the following program, `add_one` may be called by code that already holds another lock, so
taking the lock of `total` could lead to a [deadlock](../concurrency.md#deadlock-freedom):

```oof
sync i64 total = 0

@strict(memory)
u0 add_one() {
    assume unlocked             // allowed: the check is written in the source
    lock total as mut t { t += 1 }
}

u0 apply(fn u0 () f) { f() }

u8 main() {
    sync i64 other = 0
    busy := false
    if busy { lock other as mut o { o += 1; apply(add_one) } }
    apply(add_one)
    0
}
```

## Static mode of a function

In static mode the conditions must be proven. A precondition moves this duty to the callers, and the compiler proves
it at each call, as in `proven` above. An `assume` in its place is an error, because it would run:

```oof,error
@static(bounds)
u32 at([]u32 xs, usize i) {
    assume i < xs.len       // error: static mode allows no check at run time
    xs[i]
}
```

For memory safety, the errors carry the text of the [report entry](report.md#entries), with its reasons and hints:

```oof,error
struct Shape(u32 id)
struct Selection(?&Shape current)

u0 select(&mut Selection sel, &Shape s) { sel.current = some(s) }

@static(memory)
u0 clear(&mut [*mut Shape] shapes) {
    while some(s) = shapes.pop() {
        discard s
    }                           // error: a `Selection` may link to the shape
}

u8 main() {
    mut shapes := new [new Shape(1), new Shape(2)]
    mut sel := Selection(none)
    select(&mut sel, &*shapes[0])
    clear(&mut shapes)
    if some(s) = sel.current { s.id as u8 } else { 0 }
}
```

## Categories

The arguments of `@static` and `@strict` name the categories of checks that the mode covers, and only those:
`@static(bounds)` says nothing about memory safety. Every check has a letter in the [report](report.md), and every
letter belongs to one category:

| Category | Letters | Checks | Written in strict mode as |
|---|---|---|---|
| `memory` | `L`, `R`, `A`, `O`, `T`, `D`, `F` | [memory safety](runtime-checks.md#checks) and freedom from deadlocks | `assume unlinked(x)`, `assume unlocked`, .. |
| `bounds` | `B` | the bounds checks of indexing and of slices `xs[lo..hi]` | `assume i < xs.len`, `assume lo <= hi && hi <= xs.len` |
| `arith` | `V`, `Z` | the [arithmetic checks](report.md#arithmetic-checks): operations that may overflow or divide by zero | `assume d != 0`, `assume b <= a`, .. |
| `stack` | `P` | the [stack checks](stack.md#requiring-a-proven-stack) of recursions without a proven depth | nothing: the depth must be proven |
| `contract` | `C`, `M`, `N` | what the program claims and the compiler cannot prove: a [precondition](../conditions.md#checked-preconditions) at a call (`C`), a [measure](../items/capabilities.md#measures-decreases) (`M`), an [`unreachable`](../expr/control-flow.md#unreachable) (`N`) | a precondition: its condition, `assume b != 0` before the call; the others: nothing, they must be proven |
| `all` | all of these | all categories, also those that are added later; the same as no argument | |

The bounds checks of slices have no letter, because they are not in the report, but `--report=panics` lists them.

The check of an `assume` (`S`) belongs to no category, because the program wrote it. It is an error in every function
that is static, whatever categories the declaration names.

No condition can say how deep a recursion goes. So `stack` means the same in both modes.

In the following program, `share` calls a function with a precondition. `contract` requires the proof, or in strict mode
an `assume` in the place of the check:

```oof
use std.io

u32 ratio(u32 a, u32 b: b != 0) { a / b }

@strict(contract)
u32 share(u32 a, []u32 divisors: divisors.len > 0) {
    d := divisors[0]
    assume d != 0           // without this line: an error, because `d` may be 0
    ratio(a, d)
}

u8 main() {
    io::println(f"{share(8, &[2u32])}")
    0
}
```

```text
4
```

```oof,error
@static(arith)
u32 average(u32 points, u32 rounds) {
    points / rounds             // error: `rounds` may be 0
}
```

Categories combine, as in `@strict(memory, bounds)`. The flags for the whole program take the same names
(`--strict=bounds,arith`; `--static` is the same as `--static=all`), and `poof.toml` has the keys `strict` and `static`
(`strict = ["bounds", "stack"]`, `static = true`). `--static-stack` is short for `--static=stack`. For the whole
program, `stack` also rejects a build whose machine code has no proven stack bound
([The stack](stack.md#requiring-a-proven-stack)).

## Combining declarations

Several declarations may apply to one function: its own, that of its `impl` block, that of its module and the flags.

1. Each category is looked at on its own. The categories add up: one that any of the declarations names is covered.
2. If several declarations name the same category, the strictest one applies to it: static is stricter than strict, and
   strict is stricter than the default.
3. `assume` belongs to no category. It is an error if any of the declarations is static.

So a `@static(memory)` function in a module declared `@!strict(bounds)` is static for memory safety and strict for
bounds checks. It contains no `assume`, because it is static, so it must prove its bounds.

In this module, bounds checks are errors everywhere. `first` is strict and may write its check. `second` is static, so
it must prove the bound:

```oof
@!strict(bounds)
use std.io

u32 first([]u32 xs) {
    assume xs.len > 0
    xs[0]
}

@static(bounds)
u32 second([]u32 xs: xs.len > 1) { xs[1] }

u8 main() {
    xs := [4u32, 5]
    io::println(f"{first(&xs)} {second(&xs)}")
    0
}
```

```text
4 5
```

A declaration cannot relax another one: `@strict` on a function of a module declared `@!static` changes nothing.

## What the modes do not decide

Some mistakes are errors in every mode, also without a declaration: a precondition that is false whenever the call is
reached, and a check in a function that promises [`@nopanic`](../items/capabilities.md).

Two kinds of report entries are never errors:

- *Bookkeeping*. It remains in static code only if a check *outside* of it needs it. Make that code static as well to
  get rid of it.
- *Waiting for a lock* (`K`). It is no check, and code that uses `sync` storage cannot avoid it. The deadlock check
  (`D`) is a check of the category `memory`.

## Which code is static

An entry belongs to the item that contains the operation, as in the report:

- An instantiation of a generic function is static if the generic function is. Each instantiation is checked on its
  own, so a `@static` generic function may be accepted for some type arguments and rejected for others. The error names
  the instantiation (`replace[*Node]`).
- The block of a [task](../concurrency.md#spawning-threads) belongs to its enclosing function and is static with it.
- Checks inside a called function belong to that function, not to the static caller. A program is free of checks once
  every function in it is static, which `--static` requires.
- Functions that the language implements (`*Tree::clone`, `i32::cmp`) are static only under `--static`.

The modes apply to the result of the static analysis. With `--hbc=full`, which keeps every operation, they are not
enforced.

## Capabilities

Static mode constrains only the code written in the static part of the program. The
[capability attributes](../items/capabilities.md) speak about a function *and everything it calls*: `@nopanic` (nothing
can panic, so no runtime check of any kind remains), `@nowait` (nothing waits) and `@noalloc` (nothing allocates memory
on the heap). So `@nopanic` is stronger than `@static` for a single function. Static mode is the tool for whole modules
and programs.

## Working towards static mode

A typical way of developing a program in oof:

1. Write the program without regard to the report.
2. Read the report (`--report`). Start with the checks inside loops, which are the most expensive.
3. Follow the hints: change who owns what, keep linked objects in a common owner, store indices instead of links, or
   give functions preconditions.
4. Mark finished parts, so that a change that would bring a check back is rejected: `@static(memory)` first, and
   `@static` where the bounds, the arithmetic and the stack are proven, too.
