# The stack

Every running function keeps its local variables on the stack. The stack has a fixed size. A program that calls too
deeply writes past its end: on a PC it usually crashes, on a small microcontroller it silently overwrites other data.

oof treats this like every other memory error. The compiler computes how much stack a program can need. Where this has
no limit, the program checks the stack while it runs, and the check is listed in the
[instrumentation report](report.md).

```oof,report
struct Tree(u32 value, ?*Tree left, ?*Tree right)

u32 sum(&Tree t) {                          // how deep is the tree?
    mut s := t.value
    if some(l) = &t.left { s +%= sum(l) }
    if some(r) = &t.right { s +%= sum(r) }
    s
}

u8 main() {
    t := Tree(1, some(new Tree(2, none, none)), none)
    if sum(&t) == 3 { 0 } else { 1 }
}
```

```text
P0001  check           stack           main.oof:3:5
`sum` calls itself, and the compiler cannot bound how deep the recursion goes
```

## Bounds

A function needs the stack for its own variables, plus the largest amount that one of the functions it calls needs. So
the need of the whole program is known when it is built, unless functions call themselves (*recursion*). The compiler
prints it after every build:

```text
stack: proven, main needs at most 32512 bytes, a task at most 32496 bytes (16384 bytes of each bound are the allowance for the C library)
```

The numbers come from the finished machine code. With `--report=json`, they are listed under `stack`.

- The thread of a [task](../concurrency.md) gets a stack of the size it needs, not the default size of the system.
- A call through a function pointer counts as a call of every function that the pointer can hold
  ([function pointers](../types/functions.md)). If the compiler does not know them, it counts every function whose
  address is taken.
- The compiler cannot look into C functions. Each call of one counts with a fixed allowance of 16 KiB, or with the size
  that its declaration states ([`@stack_size`](../items/extern.md#stack_size)). This is an assumption, not a proof.
- Destroying a list or a tree needs the same amount of stack for every size ([Destruction](destruction.md#stack-usage)).

## Recursion with a proven depth

A recursion needs no check if the compiler knows how deep it can go. The simplest way is a parameter that counts down:

```oof,static
struct Tree(u32 value, ?*Tree left, ?*Tree right)

u32 depth(&Tree t, u32 fuel: fuel <= 64) {
    if fuel == 0 { return 0 }
    mut u32 d = 0
    if some(l) = &t.left { d = depth(l, fuel - 1) }
    if some(r) = &t.right {
        e := depth(r, fuel - 1)
        if e > d { d = e }
    }
    d +| 1
}

u8 main() {
    t := Tree(1, some(new Tree(2, none, none)), none)
    if depth(&t, 64) == 2 { 0 } else { 1 }
}
```

The compiler accepts a parameter `p` as such a counter if

- `p` has an unsigned integer type, and the function never changes it (links for reading are fine),
- every recursive call passes `p - c` with a constant `c` of at least 1, and
- `p` has a known largest value, from a [precondition](../conditions.md) (`p <= n`, `p < n`) or from its type (`u8`,
  `u16`).

With a largest value of `n`, at most `n + 1` calls are nested. The bound counts the function that many times. More than
65536 nested calls do not count as proven.

A recursion with a proven depth also ends, which the
[termination analysis](../items/capabilities.md#termination-halts-and-diverges) uses.

### Measures over fields

A parser does not count down a parameter. Its functions pass on a link to a list of tokens, and each step moves a
position forward. The compiler recognizes this pattern: a struct with an unsigned position and a growable array or a
slice. The distance from the position to the end gets smaller, so it limits the depth:

```oof
enum Tok(Num(u32), Plus, Open)
struct Stream(usize at, [Tok] toks)

u32 expr(&mut Stream s: s.toks.len <= 1000) {
    t := term(s)                                     // nothing consumed yet
    if s.at >= s.toks.len { return t }
    if Tok::Plus = s.toks[s.at] {
        s.at += 1                                 // consumes a token ...
        return t +% expr(s)                       // ... before it calls itself again
    }
    t
}

u32 term(&mut Stream s: s.toks.len <= 1000) {
    if s.at >= s.toks.len { return 0 }
    if Tok::Num(n) = s.toks[s.at] {
        s.at += 1
        return n
    }
    if Tok::Open = s.toks[s.at] {
        s.at += 1
        return expr(s)                               // consumed a token here, too
    }
    0
}

u8 main() {
    mut s := Stream(0, new [Tok::Num(1), Tok::Plus, Tok::Num(2)])
    if expr(&mut s) == 3 { 0 } else { 1 }
}
```

Neither function checks the stack. The rules for the functions that call each other are:

- Each call passes on the link that the caller received, at the same parameter. A link to another stream does not count.
- The position only grows, by `pos += c`. Nothing else writes it, and nothing resizes or replaces the sequence while the
  recursion runs. The elements and the other fields may change.
- Every circle of calls contains one call that is made after the position has grown. At this point, the compiler must
  know that the position is not past the end: after a test like `if s.at >= s.toks.len { return .. }`, or after an
  access `s.toks[s.at]` followed by `s.at += 1`.

With the precondition `s.toks.len <= n`, the functions are nested at most `n + 1` *rounds* deep. In one round, each
function of the group is active at most once.

A recursion through function pointers or closures that the compiler cannot resolve keeps its check (there are no
trait objects: a call of a trait function in generic code is resolved for each type it is used with).

### Recursion bounded by the input

Without the precondition, the length of the input still limits the depth, but the limit is not known when the program is
built. Then the functions of the recursion check nothing themselves. The program checks **once**, before the first call,
that the stack is large enough for the whole input. A parser of a million tokens finds out before it starts whether it
fits.

```oof,report
struct Digits(usize at, [u8] items)

u32 count(&mut Digits s) {
    if s.at >= s.items.len { return 0 }
    s.at += 1
    1 +% count(s)
}

u8 main() {
    mut s := Digits(0, new [1u8, 2, 3])
    if count(&mut s) == 3 { 0 } else { 1 }
}
```

```text
P0001  check           stack           main.oof:11:8
the call of `count` enters a recursion as deep as `s.items.len - s.at`, which has no bound known when the program is built
```

Functions that call each other with the same link count as one recursion with one check. The check also stays if a
precondition allows more rounds than a proven depth may have. If the recursion is entered in another way than by a call
(it is `main`, a task, a destructor, or called through a function pointer), its functions keep the checks of the next
section.

## Stack checks

Every other recursion has a **stack check** (`P`) in the function through which it is entered. When the function starts,
it compares the remaining stack with a *reserve*, and panics if less is left:

```text
panic: runtime check P0001 in down failed: the stack is exhausted
```

The reserve is the most that any code can need until the next stack check runs. The compiler computes it with the other
bounds. A check costs one comparison.

A destructor can be recursive, too: if it destroys a value whose destruction runs the same destructor again. The report
shows such a check at the destruction.

The bound that is printed for `main` is not compared with the stack that the system gives to the program.
The line only points out a bound of more than 8 MiB, which is what the main thread usually has.

## Requiring a proven stack

With `--static=stack`, or its short form `--static-stack`, every stack check is a compile error. The build also fails if
a bound is missing for another reason. A program that builds this way does not overflow a stack of the printed size, as
long as its C functions keep to their allowance.

`@static(stack)` requires the same of a single function, `impl` block or module. The rest of the program may then keep
its checks. `--strict=stack` and `@strict(stack)` mean the same, since no `assume` can say how deep a recursion goes.

```oof,error
struct Tree(u32 value, ?*Tree left, ?*Tree right)

@static(stack)
u32 sum(&Tree t) {                          // error: the depth is not known
    mut s := t.value
    if some(l) = &t.left { s +%= sum(l) }
    if some(r) = &t.right { s +%= sum(r) }
    s
}
```

Stack checks are a [category](static-mode.md#categories) of their own. `--static` and `@static` without arguments include
them. Recursion over trees and in parsers is common in programs that are otherwise free of checks; such a program names
the other categories: `--static=memory,bounds,arith,contract`.

## What the bound covers

| Covered | How |
|---|---|
| functions of the program, lambdas, tasks | the machine code |
| the runtime, and functions that the compiler generates | the same; a recursion there without a check makes the bound fail, never wrong |
| calls through function pointers | all functions the pointer can hold |
| the C library, `extern` functions | 16 KiB per call, or their `@stack_size` (an assumption) |

`oofc check`, the language server and the playground do not build the program, so they show no numbers.

On Linux, macOS and Windows, the checks know where the stack of a thread ends, from the
[system layer](../stdlib/sal.md#the-port-posix) of the library. On other systems, the checks always pass, and only the
protection of the system itself remains.

## Limits

- If a C function calls back into the program, a recursion through it is not found.
- The countdown of a parameter works only for a function that calls itself directly. Functions that call each other need
  the pattern with a position. The distance of two parameters (`hi - lo`) and a walk through a tree are not recognized,
  so they keep their check.
