# Static mode

*Static mode* requires that a region of code needs no runtime check for its memory safety.

```oof
@static
u0 sum([]u32 values, &mut u64 total) { ... }

@static
impl Matrix { ... }          // all methods

@!static                     // as the first item of a module: the whole module
```

and for whole programs with the compiler flag `--static` (`--static=bounds` corresponds to `@static(bounds)`). The
static mode of a function is the strictest of the modes declared on the function, its `impl` block and its module,
and the one given on the command line.

Within code in static mode, every entry of the [instrumentation report](report.md) of kind *check* is a compile error
with the entry's text, reasons and hints, the location of the `@static` attribute (or a note naming `--static`) and
the declarations the reasons are about:

```text
list.oof:6:5: error: static mode forbids the runtime lifetime check L0002 in `link`: overwriting `a.next` destroys its old value
list.oof:3:1: note: static mode is declared here
list.oof:1:56: note: `Node.prev` is declared here; the reason above is about it
  note: reason: stored link — 'Node.prev' links may point into 'Node'
  note: hint: clear the stored links into the object before destroying it, or keep the linked objects in one destruction group
  note: static mode requires memory safety to be proven at compile time: the analysis could not prove that this check always succeeds, for the reasons above
```

Bounds checks (`B`) are exempt unless `@static(bounds)` is given, because they are often intended. `@static` takes no
other argument.

Bookkeeping entries are not errors. They can only remain in static code if some check *outside* the static region
observes them; making that region static as well removes them. Blocking entries (`K`, waiting for a lock on
shared-mutable storage) are not errors either: waiting is not a memory-safety check, and code that uses `smu`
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

Static mode applies to the result of the static analysis. With `--hbc=full` (no static elimination, every operation
stays) it is not enforced.

## Working towards static mode

A typical way of developing a program in oof:

1. Write the program without regard to the report.
2. Inspect the report (`--report`), starting with checks inside loops, which are the most expensive.
3. Follow the hints: restructure ownership, keep linked objects in a common owner, replace stored links by indices or
   by owned back structures where appropriate, give functions more precise signatures.
4. Mark finished parts `@static` so that changes that would introduce new checks are rejected.
