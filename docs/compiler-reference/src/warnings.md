# Warnings

A warning points at code that compiles but probably does not do what you meant, such as a variable that is never used. It
does not stop the build. With [`--warnings=error`](options.md#warnings), it does; this is useful for automatic builds.

```oof,warning
use std.io

u8 main() {
    x := 2 + 3 // warning
    io::println("done")
    0
}
```

```console
$ oofc check main.oof --diagnostics=plain
main.oof:4:5: warning: the variable `x` is never used
main.oof:4:5: note: `x` is declared here
  note: a variable that is never read is most often a mistake: a forgotten use, or a use of another variable
  note: hint: remove the declaration if the variable is not needed (keep the initializer as a statement if it has an effect)
  note: hint: start the name with `_` to keep it unused on purpose: `_x`
  note: `@allow(unused_variable)` on the enclosing function or item silences this warning
```

For most warnings, [editors](editors.md) offer to fix the code with one click. Warnings are shown only for your own code,
not for the library.

## Silencing a warning

Every warning of this page has a name, `unused_variable` in the example. `@allow` with this name in front of a function,
struct, enum, global variable or `impl` block silences the warning there:

```oof
use std.io

@allow(unreachable_code)
u8 main() {
    io::println("before")
    return 0
    io::println("kept for debugging")
    0
}
```

```text
before
```

`@!allow(unused_variable)` at the start of a file silences it in the whole file. Several names are separated by commas.

## The warnings

### `unused_variable`

A variable is never read. This includes variables in patterns, `for` loops and `catch`, but not parameters. A variable that
is only assigned to counts as unused too.

Remove the variable, or give it a name that starts with `_`. In a loop, write `for _ in 0..n`.

The warning also appears as ``the changes to `t` are lost``: a pattern such as `if some(mut t) = this.text` moves the value into the
new variable `t`, so changing `t` does not change `this.text`. Use a link instead: `if some(t) = &mut this.text`. See
[bindings](../../language-reference/book/expr/match.html#bindings).

The same happens to other copies: after `mut p := points[0]`, `p.x = 5` changes only `p`, and in `for mut p in points { p.x = 5 }`
every `p` is a copy of an element. Write `p := &mut points[0]` and `for p in &mut points`. There is no warning if the copy is
used.

### `unused_mut`

A variable is declared `mut`, but nothing changes it. Remove `mut`. Changing the value that an owner or a link leads to does
not require `mut` on the variable itself.

### `unused_import`

A name imported with `use` is not used in the file. Remove the name or the whole line. `pub use` is never reported,
because it makes the name available to other modules. In the module of a
[generator](../../language-reference/book/items/annotations.html#generators), a name that only occurs in a template
`code { .. }` is used, too: the generated code looks it up there. Since imports belong to the file, only
`@!allow(unused_import)` silences this warning.

### `unused_item`

A function, struct, enum or global variable without `pub` is not used in its module. A function that is called only by
itself counts as unused. Remove the item, declare it `pub` if other modules should use it, or start its name with `_`.

Functions in `impl` blocks and traits are not reported. Nor is an item of a generator's module that a template
`code { .. }` names.

### `unreachable_code`

The statements after a `return`, `break`, `continue`, a panic or an endless loop are never executed.

### `duplicate_key`

A map is created with the same key twice, as in `Map[u32, u32] m = [(0, 1), (0, 2)]`. The later entry replaces the earlier
one.

### `unchanged_condition`

A loop such as `while some(job) = this.pending { .. }` takes a job out of `this.pending`, but gets a copy of it, because the type
of the job is a [copy type](../../language-reference/book/ownership/copy-move.html#copy). `this.pending` keeps the job, and
nothing in the loop changes it, so the loop never ends by itself. There is no warning if the loop contains a `break` or `return`
that ends it. Three ways to solve it:

- `while some(job) = replace(&mut this.pending, none) { .. }` empties the place, whatever type the job has.
- Change `this.pending` in the loop.
- Declare the type of the job `@affine`. Its values are then moved, and a move out of an optional leaves `none`.

### `type_dependent_move`

In generic code, `x := this.slot` with a field `?T slot` leaves `none` in the slot if `T` is a move type such as `[char]`, but
the slot keeps its value if `T` is a copy type such as `u32`. Write `x := replace(&mut this.slot, none)` to empty the slot for
every `T`, or take a link, `&this.slot`, to leave the value there. There is no warning if the function assigns to the slot, or if
the bounds of `T` allow only copy types.

### `inferred_copy`

A struct or enum without an attribute is [copied](../../language-reference/book/ownership/copy-move.html#copy) if all its
fields can be copied. The value then stays where it was, and it can be used again. That alone is no reason for this warning. It
is given where a change gets lost, or where something may happen twice that should happen once:

- An optional is read to empty it, but keeps its value. The compiler assumes that it should be emptied in two cases. In a function
  whose name starts with `take`, `pop`, `dequeue` or `remove`, such as `?Job mut.take() { this.pending }`, the function returns
  the value. Or the code makes a mutable link and uses it only to get the value:
  `for slot in &mut this.slots { if some(job) = *slot { run(job) } }`. To empty the place, write
  `replace(&mut this.pending, none)`. There is no warning if the function writes to the place.
- `for x in counter { .. break .. }` runs over a copy of the iterator `counter`, and later code uses `counter`, which has not
  advanced. `for x in &mut counter { .. }` advances it.
- A function ends the value that it consumes: it passes a part of it to an unsafe function that frees or closes something, or it
  returns nothing and its name starts with `close`, `free`, `dealloc`, `release`, `destroy` or `dispose`. After
  `buffer->free()`, the caller can still use `buffer`, or free it again.

In all three cases, the type can also say what is meant: with `@affine` its values are moved, and with `@copy` the copies are
wanted. Neither gets this warning, and neither do enums without payloads.

Other code can depend on moves, too, and gets no warning: `if some(job) = this.pending { run(job) }` runs the job again the next
time, exactly like code that wants to show a selected item each time. So declare a type `@affine` if its values stand for
something that exists or happens only once.

### `cancel_without_check`

`f->cancel()` is called for a thread that never looks whether it was cancelled. `cancel` cannot interrupt a thread: it asks it
to stop and then waits for its end. Without a check, that takes as long as `join`. Test `thread::cancelled()` in the loop of the
thread, or call `join` if you want to wait. See
[cancellation](../../language-reference/book/concurrency.html#cancellation).

This warning appears only when the program has no errors.

### `inferred_error_set`

A public function of a library is declared with `!` but without its errors. The compiler then
[finds them out](../../language-reference/book/errors.html#inferred-error-sets) from the body, so a change of the body can break
programs that use the library. Write the errors: `pub u32 parse([]char text) !ParseErr`.

## Warnings without a name

A few warnings cannot be silenced. Each is solved by the change that it proposes: an
[`assume`](../../language-reference/book/hbc/assume.html) that the compiler can prove, a `match` arm that is never reached, a
trait listed in `@impl(..)` for no reason, a type parameter whose name looks like a misspelt type, and `!` on a function that
never fails.

## Operations that always fail

Arithmetic that would panic whenever it runs is an error, not a warning:

```oof,error
u8 main() {
    x := 200u8 + 100 // error
    y := x / 0 // error
    z := 1u8 << 9 // error
    y + z
}
```

```console
$ oofc check main.oof --diagnostics=plain
main.oof:2:10: error: this arithmetic always overflows: the result 300 does not fit `u8`
…
main.oof:3:10: error: division by zero: the divisor is always 0
…
main.oof:4:10: error: shift by 9 is out of range for `u8`
…
```

This also works if the values are in variables, as long as the compiler knows them:

```oof,error
use std.io

u8 main() {
    u32 x = u32::MAX
    io::println(x + 3) // error
    0
}
```

The message then says which value leads to the problem: `` `x` is always 4294967295 when `x + 3` runs ``. Only operations
that fail for every possible value are reported. An operation that fails only sometimes is checked when the program runs
instead and appears in the [report](../../language-reference/book/hbc/report.html#arithmetic-checks).

If overflow is intended, use the operators `+%`, `-%` and `*%`, which drop the bits that do not fit, or `+|` and `-|`, which
stop at the limit of the type. See
[arithmetic](../../language-reference/book/expr/operators.html#wrapping-and-saturating-arithmetic).

An index that is outside of an array for certain is an error too; see
[arrays](../../language-reference/book/types/arrays.html).
