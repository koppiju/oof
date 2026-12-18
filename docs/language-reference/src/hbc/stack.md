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

## Stack checks

Every other cycle of calls keeps one **stack check** (`P`): the function through which the cycle is entered
compares the stack pointer with the limit of its thread when it is entered, and panics if less than the *reserve*
remains:

```text
panic: runtime check P0001 in down failed: the stack is exhausted
  at walk.oof:8:5
```

The reserve is the largest need of any code that runs between two checks. It has a bound because every cycle
contains a check, and the compiler computes it together with the other bounds. A check costs one comparison with a
thread-local value; a function has at most one (`P0001`). Nothing runs before `main` or when a thread starts: the
first stack check of a thread asks the [SAL port](../stdlib/sal.md#the-port-posix) where the thread's stack lies
and sets the limit. The proven bound of `main` is printed but not checked against the stack the system gives the
main thread. The report lists a stack check like every check:

```text
down (walk.oof:8)
  P0001  check           stack           walk.oof:8:5
         `down` calls itself, and the compiler cannot bound how deep the recursion goes
         What is checked: when the function is entered, the program checks at run time that enough stack remains for everything that runs before the next such check. If not, the program panics instead of overflowing the stack.
         Why it can't be proven: the stack a program needs has a bound only if the depth of every recursion has one, and no parameter of the function gets smaller in every recursive call below a known bound.
         How to remove it: bound the depth with a parameter: an unsigned integer with a precondition (`u32 depth: depth <= 64`) that every recursive call passes as `depth - 1`; or replace the recursion by a loop with an explicit work list.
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
default reserve of 64 KiB. `--static=stack` then fails, since nothing can be proven. The limit of a thread comes from the
[SAL port](../stdlib/sal.md#the-port-posix), which knows the stack of a thread on Linux and macOS; elsewhere the
checks pass and the guard page of the system is the only protection.

## Limits

- Recursion through `extern` code (a C function calling back into the program) is not modelled; an `extern` call
  counts with the allowance only.
- A depth is proven only for a function that calls itself directly with `p - c`; mutual recursion, and measures the
  range analysis knows, keep their check.
