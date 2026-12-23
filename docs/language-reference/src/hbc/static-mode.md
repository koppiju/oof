# Static mode

*Static mode* requires that a region of code needs no runtime check for its memory safety.

```oof
@static
u0 sum([]u32 values, &mut u64 total) { ... }

@static
impl Matrix { ... }          // all methods

@!static                     // as the first item of a module: the whole module
```

and for whole programs with the compiler flag `--static`; see also [Strict mode](#strict-mode). The static mode of a
function is the strictest of the modes declared on the function, its `impl` block and its module, and the one given on
the command line.

Static mode is about memory safety. Its arguments add further [categories](#categories) of runtime checks that are
errors as well: `@static(bounds, arith)`, or `@static(all)` for every category.

Within code in static mode, every entry of the [instrumentation report](report.md) of kind *check* (also *check (invariant)*) is a compile error
with the entry's text, reasons and hints, the location of the `@static` attribute (or a note naming `--static`) and
the declarations the reasons are about:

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

Bounds checks (`B`) are exempt unless the category `bounds` is requested, because they are often intended. *Since
0.0.6* the checks of [`assume`](assume.md) statements (`S`) are errors in static mode too: an assumption is checked at
run time, and static mode means that no memory-safety check runs at all.

### Categories

*Since 0.0.9-preview* (D-2026-12-17e). The arguments of `@static` add categories of checks that are not about memory
safety; each is an error in the item in addition to what `@static` forbids:

| category | checks | since |
|---|---|---|
| `bounds` | the bounds checks of indexing (`B`) | 0.0.1 |
| `arith` | the [arithmetic checks](report.md#arithmetic-checks) of the report (`V`, `Z`: integer operations that may overflow or divide by zero) | 0.0.9-preview |
| `stack` | the [stack checks](stack.md#requiring-a-proven-stack) (`P`) of recursions whose depth is not proven | 0.0.12 (preview) |
| `all` | every category above, and every category added later | 0.0.9-preview |

The categories combine: `@static(bounds, arith)`. For the whole program the flag takes the same names,
`--static=bounds,arith` or `--static=all` (`static = "all"` or `static = ["bounds", "stack"]` in `poof.toml`);
several `--static` flags add up, and `--static-stack` is a short form of `--static=stack`. For the whole program,
`stack` also fails a build whose generated code has no proven stack bound ([the stack](stack.md#requiring-a-proven-stack)).
A category is requested only by `@static` and `--static`: `@strict` and `--strict` take none.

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

An [`unreachable`](../expr/control-flow.md#unreachable) that the compiler cannot prove (its check `N`) is an error in
static and in strict mode (*since 0.0.12, preview*): it is a claim the program makes, and both modes require the claims
to be proven. A point that may be reached is written as an explicit panic, `oof "..."!!`.

The [check of a precondition](../conditions.md#checked-preconditions) at a call (`C`, *since 0.2.10, preview*) is an
error in static and in strict mode too: the error of 0.2.9, *the precondition `x != 0` of `div` is not known to hold
here*, with its notes and fixes, a note that without static mode the precondition would be checked at run time, and
where static mode is requested.

## Strict mode

*Since 0.0.6* (D104). **Strict mode** sits between the default and static mode: every runtime check the *compiler*
would insert is an error (bounds checks excepted, as in static mode), but the program may write checks itself with
`assume`. In strict code every runtime check is therefore visible in the source, and can be found by searching for
`assume` — as `unsafe` code can be found by searching for `unsafe`.

```oof
@strict
u0 add_one() {
    assume unlocked             // allowed: the check is written in the source
    lock total as mut t { t += 1 }
}
```

It is declared with `@strict` (on a function, an `impl` block, or `@!strict` as the first item of a module) and
for the whole program with `--strict`; the strictest of the declared modes applies (`@static` is stricter than
`@strict`). A strict-mode error names the kind of the check and, where a [memory predicate](assume.md#memory-predicates)
states it, the `assume` that would replace it; where the operation starts a line, editors offer to insert it:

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

| mode | checks the compiler inserts | checks of `assume` | bounds checks |
|---|---|---|---|
| default | allowed, reported | allowed, reported | allowed |
| strict (`@strict`, `--strict`) | errors | allowed, reported | allowed |
| static (`@static`, `--static`) | errors | errors | allowed |
| `@static(bounds)`, `--static=bounds` | errors | errors | errors |

Arithmetic and stack checks are errors only where their [category](#categories) is requested.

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
