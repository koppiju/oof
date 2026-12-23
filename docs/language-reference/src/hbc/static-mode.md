# Static mode

The compiler removes every runtime check it can prove unnecessary, and keeps the others. By default it keeps them
silently: the program compiles, and the [report](report.md) lists what remains. Two stricter modes turn remaining
checks into compile errors, so that a program cannot gain a check unnoticed:

- **Strict mode** (`@strict`) is for code in which every runtime check must be *visible*. The compiler inserts none;
  where a proof is missing, the program states the condition with [`assume`](assume.md), and that statement is the
  check.
- **Static mode** (`@static`) is for code in which no such check may *run*. Everything must be proven at compile time;
  `assume` is an error, too.

Both modes are about memory safety. Checks of other kinds, such as the bounds check of `xs[i]`, are errors only where
the program asks for their [category](#categories): `@strict(bounds)`, `@static(bounds)`.

| mode | what it is for | memory-safety checks the compiler inserts | checks the program writes with `assume` | bounds checks the compiler inserts |
|---|---|---|---|---|
| default | writing a program quickly | allowed, reported | allowed, reported | allowed, reported |
| `@strict`, `--strict` | every memory-safety check is visible in the source | errors | allowed, reported | allowed, reported |
| `@strict(bounds)`, `--strict=bounds` | every bounds check is visible, too | errors | allowed, reported | errors |
| `@static`, `--static` | no memory-safety check runs | errors | errors | allowed, reported |
| `@static(bounds)`, `--static=bounds` | no bounds check runs either | errors | errors | errors |

The other categories, `arith` and `stack`, work like `bounds`: their checks are errors only where the category is
requested.

A mode is declared on a function, on an `impl` block (for all of its methods) or, as the first item of a module, for
the whole module (`@!strict`, `@!static(bounds)`). A flag declares it for the whole program: `--strict`, `--static`,
`--strict=bounds,arith`.

## Strict mode

In strict code every runtime check is written in the source: search for `assume` to find them all, as you search for
`unsafe` to find unsafe code. This program reads an element at an index that only the caller knows. The compiler
cannot prove that the index is in range, so the program says so:

```oof
use std.io

@strict(bounds)
u32 at([]u32 xs, usize i) {
    assume i < xs.len       // the check: panics if `i` is out of range
    xs[i]                   // proven by the line above, no check here
}

u8 main() {
    io::println(f"{at(&[4u32, 5, 6], 2)}")
    0
}
```

Without the `assume`, the function does not compile. The error names the check, says why the proof failed and offers
both ways out: prove the condition (a precondition, or a test with `if`), or check it at run time.

```text
at.oof:5:5: error: strict mode forbids the runtime bounds check B0001 in `at`: index into `xs`
at.oof:3:1: note: strict mode for bounds checks (`bounds`) is declared here
  note: What is checked: ..
  note: Why it can't be proven: `i` is a parameter, and nothing in `at` compares it with `xs.len`: ..
  note: hint: add the precondition `i < xs.len` to the parameter `i` of `at` (`usize i: i < xs.len`); ..
  note: hint: add the precondition `i < xs.len`
  note: strict mode requires every runtime check to be written in the source as an `assume`: ..
  note: hint: check it at run time where the program knows it holds: insert `assume i < xs.len`
  note: hint: to allow the bounds checks here again, remove `bounds` (or `all`) from the arguments of the attribute
```

Editors offer the precondition and the `assume` as quick fixes. The `assume` is inserted in front of the statement
that contains the operation. Where there is no such place (the statement does not start its line, or it does not always
evaluate the operation, as on the right side of `&&`), the hint only names the condition.

Plain `@strict` does the same for the checks of memory safety, whose conditions are
[memory predicates](assume.md#memory-predicates). Here `add_one` may be called by code that already holds another lock,
so taking the lock of `total` could deadlock; `assume unlocked` states that the thread holds none:

```oof
sync i64 total = 0

@strict
u0 add_one() {
    assume unlocked             // allowed: the check is written in the source
    lock total as mut t { t += 1 }
}
```

Without it, the error is:

```text
error: strict mode forbids the runtime deadlock check D0001 in `add_one`: the lock of `total` must follow the locks
       the thread holds
note: What is checked: before the lock is acquired, the program checks at run time that it comes after every lock
      the thread holds in the lock order; if it does not, it stops with a panic instead of risking a deadlock.
note: Why it can't be proven: `add_one` may be called while a lock on `sync` storage that is not a global is
      held, which may come later in the lock order, and the compiler orders only the locks of `sync` globals that
      `lock` blocks name and locks held on every path.
note: strict mode requires every runtime check to be written in the source as an `assume`: the analysis could not
      prove that this check always succeeds, for the reasons above
hint: check it at run time where the program knows it holds: insert `assume unlocked`
note: strict mode is declared here
```

## Static mode of a function

In static mode, the conditions must be proven instead. The precondition below moves the obligation to the callers, and
the compiler proves it at each call:

```oof
use std.io

@static(bounds)
u32 at([]u32 xs, usize i: i < xs.len) {
    xs[i]                   // proven by the precondition
}

u8 main() {
    io::println(f"{at(&[4u32, 5, 6], 2)}")
    0
}
```

`assume i < xs.len` in place of the precondition is an error here: it would run.

Within code in static mode, every entry of the report of kind *check* (also *check (invariant)*) that concerns memory
safety is a compile error with the entry's text, reasons and hints, the location of the `@static` attribute (or a note
naming `--static`) and the declarations the reasons are about:

```text
list.oof:6:5: error: static mode forbids the runtime lifetime check L0002 in `link`: overwriting `a.next` destroys the `Node` it holds
list.oof:3:1: note: static mode is declared here
list.oof:1:56: note: `Node.prev` is declared here; the reason above is about it
  note: What is checked: before the value is destroyed, the program checks at run time that no link still points into it; if one does, it stops with a panic instead of leaving a dangling link.
  note: Why it can't be proven: the `Node.prev` fields of the objects `a.next` owns can hold links into the checked value here, and the compiler does not track which object a link points to once it is stored in another object or passed on.
  note: Why the old value may not be `none`: the compiler knows that `a.next` is `none` only after a failed `some(..)` test, after `none` was assigned to it or its value was moved out, or in a new object built with `none` there (each with no later write that may reach it), and none of these is the case here.
  note: hint: clear the links into the object before it is destroyed (for example, set the `prev` fields that point to it to `none`), test that an optional is `none` before overwriting it, or keep the linked objects in one destruction group.
  note: static mode requires memory safety to be proven at compile time: the analysis could not prove that this check always succeeds, for the reasons above
```

## Categories

The arguments of `@static` and `@strict` add categories of checks that are not about memory safety. Each is an error
in the item in addition to what the mode forbids by itself:

| category | checks | explicit form in strict mode |
|---|---|---|
| `bounds` | the bounds checks of indexing (`B`) | `assume i < xs.len` |
| `arith` | the [arithmetic checks](report.md#arithmetic-checks) of the report (`V`, `Z`: integer operations that may overflow or divide by zero) | `assume d != 0`, `assume b <= a`, .. |
| `stack` | the [stack checks](stack.md#requiring-a-proven-stack) (`P`) of recursions whose depth is not proven | none: the depth must be proven |
| `all` | every category above, and every category added later | |

No condition can state how deep a recursion goes, so `stack` means the same in both modes: a recursion without a proven
bound is an error.

Categories combine: `@strict(bounds, arith)`. For the whole program the flags take the same names,
`--strict=bounds,arith` or `--static=all`, and `poof.toml` has the keys `strict` and `static`
(`strict = ["bounds", "stack"]`, `static = "all"`). `--static-stack` is a short form of `--static=stack`. For the whole
program, `stack` also fails a build whose generated code has no proven stack bound
([the stack](stack.md#requiring-a-proven-stack)).

Each error carries the advice of the report entry, with the quick fix of a missing precondition where there is one,
the attribute that requests the category, and how to allow the checks again:

```text
score.oof:2:39: error: static mode forbids the runtime arithmetic check Z0001 in `average`: `points / rounds` divides by a value that may be 0, and the compiler cannot prove that it is not
score.oof:2:39: note: checked at run time: it may panic
score.oof:1:1: note: static mode for arithmetic checks (`arith`) is declared here
  note: What is checked: before dividing, the program checks at run time that the divisor is not 0; otherwise it panics.
  note: Why it can't be proven: nothing in `average` excludes 0 for the parameter `rounds`: `points / rounds` panics when `rounds` is 0.
  note: static mode for arithmetic checks requires every integer operation to be proven at compile time not to panic
  note: hint: add the precondition `rounds != 0` to the parameter `rounds` of `average` (`u32 rounds: rounds != 0`); ..
  note: hint: add the precondition `rounds != 0`
  note: hint: to allow the arithmetic checks here again, remove `arith` (or `all`) from the arguments of the attribute
```

## Combining declarations

Several declarations may apply to one function: its own, that of its `impl` block, that of its module and the flags.
They combine by two rules:

1. The strictest mode applies: static is stricter than strict, strict is stricter than the default.
2. The categories add up: a category that any of them requests is an error in the function.

So the mode alone decides about `assume`, wherever a category comes from. In this module, bounds checks are errors
everywhere. `first` is strict and may write its check; `second` is static, so it may not, and must prove the bound:

```oof
@!strict(bounds)
use std.io

u32 first([]u32 xs) {
    assume xs.len > 0
    xs[0]
}

@static
u32 second([]u32 xs: xs.len > 1) {
    xs[1]
}

u8 main() {
    xs := [4u32, 5]
    io::println(f"{first(&xs)} {second(&xs)}")
    0
}
```

A declaration cannot relax another one: `@strict` on a function of a module declared `@!static` changes nothing. An
error that follows from two declarations names both.

## Checks that are errors in both modes

An [`unreachable`](../expr/control-flow.md#unreachable) that the compiler cannot prove (its check `N`) is an error in
static and in strict mode: it is a claim the program makes, and both modes require the claims
to be proven. A point that may be reached is written as an explicit panic, `oof "..."!!`.

The [check of a precondition](../conditions.md#checked-preconditions) at a call (`C`) is an
error in static and in strict mode too: *the precondition `x != 0` of `div` is not known to hold
here*, with its notes and fixes, a note that without static mode the precondition would be checked at run time, and
where static mode is requested.

Static obligations (the emptiness of arrays of linear elements) are errors in every mode.

Bookkeeping entries are not errors. They can only remain in static code if some check *outside* the static region
observes them; making that region static as well removes them. Blocking entries (`K`, waiting for a lock on
shared-mutable storage, listed with `--report=all`) are not errors either: waiting is not a memory-safety check, and code that uses `sync`
storage cannot avoid it. Deadlock checks (`D`) are checks and are errors.

## Which code is static

An entry belongs to the item that contains the instrumented operation, as in the report:

- An instantiation of a generic function is static if the generic function is. Each instantiation is checked on its
  own, so a `@static` generic function may be accepted for some type arguments and rejected for others; the error
  names the instantiation (`replace[*Node]`).
- A `context` block belongs to its enclosing function and is static with it.
- Checks inside a called function belong to that function, not to the static caller: static mode constrains the code
  written in the static region. A program is free of checks once every function in it is static, which `--static`
  requires.
- Functions the language implements (`*Tree::clone`, `i32::cmp`) are static only under `--static`.
- *Planned* (D-2026-12-17e): the standard library (`std`, `sal`, `cix`) is compiled in `@static(all)` mode, so that
  no runtime check of any category remains in its code and a program's checks are all in its own code. The compiler
  can enforce this already, and the library's own tests do, but some instances of generic library functions still
  keep checks (an overflow in `Range[i32]::len`, the size computation of `cix.mem::copy`), so the rule is not yet
  in force for programs. A stack check of a recursion that passes through the program's functions (a callback that
  calls back into the library) belongs to the program and is required only where the program requests `stack`.

Static mode applies to the result of the static analysis. With `--hbc=full` (no static elimination, every operation
stays) it is not enforced.

## Capabilities

Static mode is about one property, memory safety without runtime checks, and constrains only the code written in
the static region. The [capability attributes](../items/capabilities.md) (*since 0.0.13 (preview)*) state three
related properties of a function *and everything it calls*: `@nopanic` (no runtime check of any kind remains, no
overflow, no `!!`, no allocation), `@nowait` (nothing blocks) and `@noalloc` (no heap allocation). `@nopanic`
implies that no memory-safety check remains in the function and its callees, so it is stronger than `@static` on
the function alone; static mode remains the tool for whole modules and programs, and for checks that the program
may keep but wants to see.

## Working towards static mode

A typical way of developing a program in oof:

1. Write the program without regard to the report.
2. Inspect the report (`--report`), starting with checks inside loops, which are the most expensive.
3. Follow the hints: restructure ownership, keep linked objects in a common owner, replace stored links by indices or
   by owned back structures where appropriate, give functions more precise signatures.
4. Mark finished parts `@static` so that changes that would introduce new checks are rejected.
