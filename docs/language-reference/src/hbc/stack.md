# The stack

> **Status:** preview *since 0.0.12*. The bounds, the stack checks and `--static=stack` are implemented; the
> limits at the end of this chapter are open, and the details may change.

A program that overflows its stack writes outside of its memory. On a hosted system a guard page turns most
overflows into a crash; on a microcontroller without memory protection the overflow silently overwrites whatever lies
below the stack. The stack is therefore part of memory safety, and it is treated like every other part of it: the
compiler proves what it can, and what it cannot prove is checked at run time and listed in the
[instrumentation report](report.md).

## Bounds

The stack a function needs is the size of its frame plus the largest need of a function it calls. So the need of an
*entry point* — `main`, a [task](../concurrency.md), later an interrupt handler — has a bound that is known when
the program is built, unless the calls form a cycle: a recursion. The compiler computes the bounds after code
generation, from the frame sizes and the calls of the generated code, so they hold for what actually runs: after
inlining, with the runtime and with the functions the compiler generates. It prints them after every build:

```text
stack: proven, main needs at most 32512 bytes, a task at most 32496 bytes (16384 bytes of each bound are the allowance for the C library)
```

`--report=json` lists the bound of every entry point under `stack`.

- The thread of a task gets a stack of the size of its bound (plus what the thread itself needs), not the default
  size of the system.
- A call through a function pointer counts as a call of every function the pointer can hold
  ([the targets](../types/functions.md) the compiler computes for it); a pointer with unknown targets can hold every
  function whose address is taken.
- A function whose frames the compiler does not see (the C library, an `extern` function) counts with a fixed
  allowance of 16 KiB per call. This is the one assumption of the bound on a hosted target.
- Destroying a recursive structure (a list, a tree) takes stack space independent of its size: the glue works
  through a list of pending objects instead of calling itself ([destruction](destruction.md#stack-usage)). The functions that
  run the pending work count as callees of that list, so they are part of the bound.

## Recursion with a proven depth

A recursion needs no check if the compiler knows how deep it goes. That is the case for a function that calls itself
with a parameter `p` such that

- `p` has an unsigned integer type, and the function never assigns to it and takes no `mut` link or raw address of
  it (shared links are fine: `memo.get(&p)` cannot change `p`),
- every recursive call passes `p - c` for a constant `c >= 1`, and
- `p` has a known largest value `n`: by a [precondition](../conditions.md) of the function (`p <= n`, `p < n`) or by
  its type (`u8`, `u16`).

A subtraction that would wrap panics, so every nested activation has a strictly smaller `p`, and at most `n + 1`
activations are nested. The frame of the function then counts `n + 1` times in the bound.

```oof
u32 depth(&Tree t, u32 fuel: fuel <= 64) {
    if fuel == 0 { return 0 }
    mut d := 0 as u32
    if some(l) = &t.left { d = depth(l, fuel - 1) }        // fuel - 1 < fuel
    if some(r) = &t.right {
        e := depth(r, fuel - 1)
        if e > d { d = e }
    }
    d + 1
}
```

The precondition is proven at every call from outside (`depth(root, 64)`), like every precondition. A depth of more
than 65536 does not count as bounded.

A recursion with a proven depth also ends (*since 0.2.8, preview*): the
[termination inference](../items/capabilities.md#termination-halts-and-diverges) counts every recursion of this
section, the ones bounded by the input included, as proven.

### Measures over fields

*Since 0.2.3, preview.* A recursive descent parser does not count down a parameter: its functions pass on a link to a
token stream and consume tokens. The compiler infers such a *cursor* measure: a struct reached through a link
parameter with an unsigned position field `pos` and a sequence field `seq` (a growable array or a slice), measured by
`seq.len - pos`. The recursion of a group of functions that call each other (or of one function) is bounded by it if

- every call within the group passes on the link the caller received, unchanged, at the same parameter of the
  callee (a copy of the link is fine, another stream is not);
- `pos` only grows and `seq.len` never changes while the recursion runs: every write of `pos` through the link is
  `pos += c` (checked, so it cannot wrap), and nothing else writes `pos` or resizes or replaces `seq` — not through
  the link, not in a function the link is passed to, not through another link that may point to the same struct
  (the compiler knows by type what a call may change), not by foreign code. Elements of
  `seq` and other fields may change;
- every cycle of calls within the group contains a *consuming* call: one made after `pos` grew since the caller was
  entered, at a point where `pos <= seq.len` is known — after a test (`if s.at >= s.toks.len { return .. }`), after
  an access `seq[pos]` (which is checked or proven in bounds) followed by `pos += 1`, or after a call of a function
  that keeps it.

Along a chain of nested calls, `pos` is then larger at each consuming call than at the one before and at most
`seq.len`, so a chain makes at most `seq.len - pos` consuming calls, and between two of them every function of the
group is active at most once. A precondition `seq.len <= n` of the functions through which the group is entered
bounds the depth: at most `n + 1` *rounds*, each with one activation of every function of the group, and the frames of
all of them count `n + 1` times in the bound.

```oof
struct Stream(usize at, [Tok] toks)

u32 expr(&mut Stream s: s.toks.len <= 1000) {
    t := term(s)                                     // consumes nothing yet: not a consuming call
    if s.at >= s.toks.len { return t }
    if Tok::Plus = s.toks[s.at] {
        s.at += 1                                    // at <= toks.len: s.at < s.toks.len before
        return t + expr(s)                           // a consuming call
    }
    t
}

u32 term(&mut Stream s: s.toks.len <= 1000) {
    if s.at >= s.toks.len { return 0 }
    if Tok::Num(n) = s.toks[s.at] { s.at += 1
        return n }
    if Tok::Open = s.toks[s.at] { s.at += 1
        return expr(s) }                             // a consuming call: the cycle expr -> term -> expr has one
    0
}
```

Neither function checks the stack: the depth is at most 1001 rounds of `expr` and `term`. Calls through function
pointers, trait objects and closures that the compiler cannot resolve to a function are not followed: a recursion
through them keeps its check.

### Recursion bounded by the input

*Since 0.2.3, preview.* Without the preconditions, the measure still bounds the depth, but by the input: at most
`s.toks.len - s.at + 1` rounds. The functions of the recursion then check nothing; instead, every call that enters
the recursion from outside checks **once** that the stack holds that many rounds — the frames of all the recursion's
functions per round, plus the frame of the caller and what the recursion calls besides itself, plus the reserve. A
parser of a stream of a million tokens checks once whether it fits, before it starts, instead of at every activation.
Recursions that call each other with the same link (a parser's `parse_sub_add` calls `parse_mul_div`, each recursive
on its own) count as one recursion with one check.

```text
main (parser.oof:83)
  P0001  check           stack           parser.oof:84:12
         the call of `parse_sub_add` enters a recursion as deep as `ts.tokens.len - ts.pointer`, which has no bound known when the program is built
         What is checked: before the call, the program checks once that the stack holds the deepest recursion the measure allows: one round of the recursion's functions per element of the sequence after the position, and one more. The functions of the recursion check nothing themselves. If the stack is too small, the program panics instead of overflowing it.
         Why it can't be proven: `parse_sub_add` and `parse_mul_div` pass on a link to a cursor and consume it on every cycle of calls, so the depth is at most `ts.tokens.len - ts.pointer + 1` rounds of the recursion; but nothing bounds the length of the sequence when the program is built.
         How to remove it: bound the sequence by a precondition of `parse_sub_add` (`ts.tokens.len <= 4096`): the depth is then proven and the check disappears; or replace the recursion by a loop with an explicit work list.
```

The bytes per round are computed after code generation, like the reserve. Where the C compiler reports no frame sizes
(see [what the bound covers](#what-the-bound-covers)), a depth says nothing about the stack: every recursion — bounded by a parameter, a
cursor or the input — then keeps the stack checks of its functions, and the report says why ("the frame sizes are
unknown for this C compiler"). A precondition that bounds the sequence, but to more rounds than a proven depth may have,
keeps the check before the call; the report names the bound. A recursion that is entered
otherwise than by calls — `main` itself, a task, a function pointer, a destructor — keeps the stack checks of its
functions.

## Stack checks

Every other cycle of calls (except a [recursion bounded by the input](#recursion-bounded-by-the-input), which is
checked before it is entered) keeps one **stack check** (`P`): the function through which the cycle is entered
compares the stack pointer with the limit of its thread when it is entered, and panics if less than the *reserve*
remains:

```text
panic: runtime check P0001 in down failed: the stack is exhausted
  at walk.oof:8:5
```

The reserve is the largest need of any code that runs between two checks. It has a bound because every cycle
contains a check, and the compiler computes it together with the other bounds. A check costs one comparison with a
thread-local value; a function has at most one such check (`P0001`), and its checks before calls that enter
recursions bounded by the input follow it (`P0002`, ..). Nothing runs before `main` or when a thread starts: the
first stack check of a thread asks the [SAL port](../stdlib/sal.md#the-port-posix) where the thread's stack lies
and sets the limit. The proven bound of `main` is printed but not checked against the stack the system gives the
main thread. The report lists a stack check like every check:

```text
down (walk.oof:8)
  P0001  check           stack           walk.oof:8:5
         `down` calls itself, and the compiler cannot bound how deep the recursion goes
         What is checked: when the function is entered, the program checks at run time that enough stack remains for everything that runs before the next such check. If not, the program panics instead of overflowing the stack.
         Why it can't be proven: the stack a program needs has a bound only if the depth of every recursion has one, and no measure with a known bound gets smaller in every recursive call: neither a parameter nor a cursor over the fields behind a link (`s.toks.len - s.at`).
         How to remove it: bound the depth with a parameter: an unsigned integer with a precondition (`u32 depth: depth <= 64`) that every recursive call passes as `depth - 1`; or by a cursor that the functions pass on by link and consume before every recursive call (`s.at += 1` after testing `s.at < s.toks.len`), with a precondition that bounds the sequence (`s.toks.len <= 4096`); or replace the recursion by a loop with an explicit work list.
```

Destroying a value counts as a call of the destructor of every type it can contain (through owners, growable arrays
and enum variants). A destructor that destroys a value whose destruction runs that destructor again is therefore a
recursion like any other and gets a stack check, which the report shows at the destruction:

```text
`Node::drop` destroys a value whose destruction runs `Node::drop` again, and the compiler cannot bound how deep the recursion goes
```

Stack checks count among the checks of the summary: a program with 0 checks has no stack check either.

## Requiring a proven stack

`--static=stack` (or its short form `--static-stack`) makes every stack check a compile error, and also fails the
build if the generated code of an entry point has no bound for another reason (the message names the cycle, with the
functions of the program by their names and locations). A program built with it runs in a stack whose size was known
when it was built. `@static(stack)` (*since 0.0.12 (preview)*, D-2026-12-17e) does the same for the stack checks of
one item: of a function, the methods of an `impl` block or a module; the bound of the whole program is then not
required. Stack checks are a [category](static-mode.md#categories) of static mode, separate from plain `--static`,
because recursion over data (tree walks, recursive descent parsers) is common in programs that are otherwise fully
static; `--static=all` and `@static(all)` include it.

```text
error: a proven stack bound forbids the runtime stack check P0001 in `even`: `even` calls `odd`, which calls `even` again, and the compiler cannot bound how deep the recursion goes
```

The error labels every call of the cycle.

## What the bound covers

| Covered | How |
|---|---|
| functions of the program, lambdas, tasks | frames and calls of the generated code |
| the runtime and compiler-generated functions | the same; a recursion among them that has no check makes the bound fail ("no bound for main: ..."), never wrong |
| calls through function pointers | target sets |
| the C library, `extern` functions | a fixed allowance per call (an assumption) |

The bounds need a C compiler that reports frame sizes and calls: GCC 10 or later, recognised by the macros it
predefines. With another compiler (clang, also the default `cc` of macOS) the build compiles without that report, no
bound is printed, the threads of tasks keep the default size of the system, and the stack checks still run, with a
default reserve of 64 KiB; recursions with a bounded depth check the stack like any other recursion. `--static=stack` then fails, since nothing can be proven.

*Since 0.2.8, preview:* this concerns builds only. `oofc check`, the language server and the playground build
nothing, and report what a build with the default toolchain (GCC 10 or later) would: a bounded depth leaves out the
stack checks of its recursion, whatever `$CC` is. The summary notes such proofs ("1 stack check left out by the depth
of its recursion, assuming a C compiler that reports frame sizes"), since a build with another C compiler keeps the
checks. The limit of a thread comes from the
[SAL port](../stdlib/sal.md#the-port-posix), which knows the stack of a thread on Linux and macOS; elsewhere the
checks pass and the guard page of the system is the only protection.

## Limits

- Recursion through `extern` code (a C function calling back into the program) is not modelled; an `extern` call
  counts with the allowance only.
- A depth is proven by a parameter only for a function that calls itself directly with `p - c`; mutual recursion
  needs a cursor measure. Measures the range analysis knows (`hi - lo` of two parameters) and recursion over the
  shape of data (a tree walk) keep their check.
