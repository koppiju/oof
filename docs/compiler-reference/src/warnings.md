# Warnings

*Since 0.0.12 (preview).* A warning points at code that compiles but most likely does not do what was meant: a
variable nothing reads, a `mut` nothing needs, an import or a private function nothing uses, statements that never
run. Warnings do not stop the build; with `--warnings=error` (see [Options](options.md)) a program with warnings
fails like one with errors, for continuous integration.

Every warning follows the rules of [Diagnostics](diagnostics.md): it says why the code is suspicious, labels the
declaration and the other locations involved, and gives a hint; most carry a mechanical fix, which editors offer as
a quick fix ([Editor support](editors.md)). Warnings are only reported for the program's own modules, never for the
library shipped with the compiler (`std`, `sal`, `cix`), which is kept free of warnings itself.

```text
main.oof:2:5: warning: the variable `x` is never used
main.oof:2:5: note: `x` is declared here
  note: a variable that is never read is most often a mistake: a forgotten use, or a use of another variable
  note: hint: remove the declaration if the variable is not needed (keep the initializer as a statement if it has an effect)
  note: hint: start the name with `_` to keep it unused on purpose: `_x`
  note: `@allow(unused_variable)` on the enclosing function or item silences this warning
```

## The warnings

| Name | Warning | Reported for | Silenced by |
|---|---|---|---|
| `unused_variable` | ``the variable `x` is never used``, ``the variable `x` is assigned but never read`` | a local variable or a binding (of a pattern, `for`, `catch`, `lock`, `with`) that nothing reads; assigning it (`x = ..`) is no read. Parameters are not reported (their names are part of the signature) | a name starting with `_` (`_x`); `for _ in 0..n` for a loop variable; `_` in patterns |
| `unused_variable` | ``the changes to `e` are lost`` | a `mut` binding holding a value a pattern moved out of a place (`if some(mut e) = this.slot`) that is only changed, never read: the change is destroyed with the binding instead of reaching the place (D173, see [Bindings](../../language-reference/book/expr/match.html#bindings)) | the fix: match a mutable link, `&mut this.slot`; a name starting with `_` |
| `unused_mut` | ``` `x` is declared `mut` but never changed ``` | a variable, binding or parameter declared `mut` that no assignment (to it, a field or an element of it), mutable link or slice (also the ones a mutating method, `push` or `for x in &mut a` takes) or mutable `lock`/`with` changes. Changing the target of an owner or a link held by the variable needs no `mut` on the variable | removing `mut` (the fix) |
| `unused_import` | ``the import `max` is never used``, ``none of the imports `min`, `max` is used``, ``the module `std.io` is imported as `io` but `io` is never used``, ``nothing that `use std.math::*` imports is used`` | a name of a `use` item that no code of the module names; `pub use` (a re-export for other modules) is never reported | removing the name or the item (the fix) |
| `unused_item` | ``the function `helper` is never used`` (also struct, enum, global variable) | a function, struct, enum or global variable without `pub` that no code of the module names outside its own declaration: a recursive call, a field of the struct's own type or the header of an `impl` block for it is no use. `main`, `@test` and `@entry_hook` functions, the functions of `impl` blocks, traits and `extern` blocks are not reported | a name starting with `_`; `pub` if other modules should use it |
| `unreachable_code` | `this code is never executed` | the statements of a block after a statement that never completes (its type is `never`): `return`, `break`, `continue`, a throw `oof::E`, a panic `!!`, a call of a function returning `never`, a `loop` without `break`. The diverging statement is labelled | removing the code (the fix) |
| `duplicate_key` | ``the key `0` is given twice in this map literal`` | a map [collection literal](../../language-reference/book/types/arrays.html#collection-literals) that gives the same constant key (a literal number, character, `u1` or text) in two entries: the later entry replaces the earlier one, as a repeated `insert` does (*since 0.0.14*) | removing an entry (the fix) |
| `cancel_without_check` | ``this `cancel` waits for the task to finish, like a `join` `` | a `cancel` of a future that comes from a `thread::spawn` in the same function, when neither the spawned code nor anything it calls checks `thread::cancelled()` or joins or cancels a task: cancellation is cooperative, so the task runs to its end (see [Cancellation](../../language-reference/book/concurrency.html#cancellation)). The spawns are labelled. Code the compiler does not follow (calls through function values, `extern` functions, futures passed in) counts as checking. Found after monomorphization, so it is reported only for programs without errors (*preview*) | checking `thread::cancelled()` in the task's loop; `join` if waiting is intended |

A variable gets at most one of these warnings (lost changes before unused before unneeded `mut`).

Other warnings have no name and cannot be silenced with `@allow`; each is removed by the change its hint proposes:
an [`assume`](../../language-reference/book/hbc/assume.html) the compiler proves, an unreachable `match` arm, a
redundant `@impl(..)`, a type parameter of an `impl` whose name is close to a type.

## `@allow`

`@allow(name, ..)` on a function, struct, enum, global variable or `impl` block silences the named warnings in it (on
an `impl` block: in all its functions); `@!allow(name, ..)` at the start of a module silences them in the whole
module. Imports belong to the module, so `unused_import` is silenced with `@!allow(unused_import)`. A name that is no
warning is an error with the closest name as a hint.

```oof
@allow(unreachable_code)
u8 main() {
    return 0
    io::println("kept for debugging")
}
```

## Operations that always fail

Arithmetic on constants that would panic whenever it runs is a compile error, with the computed values:

| Error | Meaning |
|---|---|
| ``this arithmetic always overflows: the result 300 does not fit `u8` `` | `+`, `-`, `*`, `/` (`-128i8 / -1`) or `%` with constant operands whose result lies outside the range of the type; the note shows the computation (`200 + 100` is 300) and the range. The hint proposes a wider type, or the wrapping (`+%`) and saturating (`+\|`) operators where overflow is intended |
| `division by zero: the divisor is always 0` (`remainder by zero: ..`) | `/` or `%` (also `/=`, `%=`) by a constant zero, whatever the dividend |
| ``shift by 9 is out of range for `u8` `` | `<<` or `>>` (also `<<=`, `>>=`) by a constant amount that is negative or not smaller than the bit width of the shifted type (`1u8 << 9`), whatever the shifted value; labels the shifted value with its type |

Constants are integer literals, immutable globals with constant initializers, and conversions (`as`) and operators of
constants. A constant index out of the range of an array is an error too ([Arrays](../../language-reference/book/types/arrays.html)).
