# Diagnostics

Every error and warning names the reason, points at every source location involved and, where possible, says how to
fix it. With `--diagnostics=pretty` (the default) each one is printed with source excerpts:

```text
Error: use of moved value `p`
   ╭─[ tests/programs/use_after_move.oof:7:5 ]
   │
 5 │     p := new Point(1, 2)
   │     ┬
   │     ╰── `p` declared here
 6 │     consume(p)
   │     ─────┬────
   │          ╰────── `p` is moved here
 7 │     consume(p)
   │     ─────┬────
   │          ╰────── `p` is used here after the move
   │
   │ Help: where a link suffices, pass `&p` instead of moving the value; otherwise assign `p` a new value before using it again
   │
   │ Note: a move transfers the value to its new owner and leaves the place without a value
───╯
```

The header gives the severity, the message and the primary location (`file:line:col`); each further location the
error talks about (the declaration, the earlier move, where a link was created, the conflicting lock, the parameter an
argument is passed to, ...) is underlined with its own label; notes explain why the code is rejected, and `Help:` lines
(hints) propose a fix.

With `--diagnostics=plain` the same diagnostic is one line per location, followed by indented notes:

```text
tests/programs/use_after_move.oof:7:5: error: use of moved value `p`
tests/programs/use_after_move.oof:7:5: note: `p` is used here after the move
tests/programs/use_after_move.oof:6:5: note: `p` is moved here
tests/programs/use_after_move.oof:5:5: note: `p` declared here
  note: a move transfers the value to its new owner and leaves the place without a value
  note: hint: where a link suffices, pass `&p` instead of moving the value; otherwise assign `p` a new value before using it again
```

Lines and columns count from 1; columns count bytes (so a non-ASCII character before the location counts more than once). Colours follow `--color` and the environment variable
`NO_COLOR` (see [Options](options.md)). The language server sends the same diagnostics to the editor, with lines and
columns converted to the editor's positions.

Diagnostics found in several instances of a generic function are printed once. The warnings and how to silence
them are listed in [Warnings](warnings.md).

## Read-only owners

*Since 0.0.7.* A change of a place that is frozen by a read-only owner `*T` (see
[Frozen values](../../language-reference/book/types/indirection.html#frozen-values)) labels the read-only owner and
the declaration of the variable or field holding it, and proposes the owner type `*mut T`:

```text
tests/programs/owner_frozen_write.oof:8:5: error: cannot assign to this place: it is owned by a value reached through the read-only owner `*Node`
tests/programs/owner_frozen_write.oof:8:5: note: this owner has the read-only type `*Node`
tests/programs/owner_frozen_write.oof:6:11: note: `l` is declared here
  note: hint: give the owner the type `*mut Node` to change what it reaches (everything reached through `*T` is read-only)
```

A write through a `&mut` link field of a frozen value labels the field's declaration and the read-only owner or link
that freezes the value. A rejected conversion between owner types explains the rule: a `*T` never becomes `*mut T`
again, and inside other types (`&mut *mut T`, `[*mut T]`, `Box[*mut T]`) the owner types must match exactly.

## Checks that always fail

With optimized hybrid borrow checking, a runtime check that would fail whenever it runs is a compile error instead
(`--hbc=full` leaves it to run time):

| Error | Meaning |
|---|---|
| ``` lifetime check L0001 always fails: overwriting `p` destroys its old value, but `r` still links into it ``` | a local link variable definitely links into the destroyed value; labels where the link was created, its uses afterwards and its end |
| ``` lifetime check L0002 always fails: destroying `head` at the end of the scope, but the link stored in `this.tail` still points into it ``` | *since 0.0.7 (D158)*: a link stored in a field definitely points into the destroyed value; labels the move that brought the value into the variable, the store of the link and the destruction; for a value moved out of an optional by `if some(x) = p` (or `while`), the fix *bind by link: `if some(x) = &mut p`* |

*Preview* (D236). A relocation check fails only when the array has to grow, so it is never refuted; a link that is
used after the operation on every path is rejected nonetheless, also with optimized instrumentation only:

| Error | Meaning |
|---|---|
| ``` `push` onto `players` may relocate its buffer, but `leader` still links into its elements and is used afterwards ``` (also *`pop` from `players` removes an element of its buffer, ..*) | a local link variable definitely links into the elements of the array (an element link, or a slice that cannot be empty) and is used after the operation on every path; labels where the link was created, the operation and the later uses; the hint proposes an index (`players[0]`), a copy, or the operation before the link ([relocation checks](../../language-reference/book/hbc/runtime-checks.html#relocation-checks)) |
| ``` `add` may push onto `players` and relocate its buffer, but `leader` still links into its elements and is used afterwards ``` (also *`f` may pop an element from `b`, ..*) | the same for a call that lends the array to a function that may `push` onto it or `pop` from it (directly or in a function it passes the link on to); labels the link, the call, the `push` or `pop` inside the callee and the later uses |

## Static obligations

Some errors are *static obligations* of hybrid borrow checking: properties the compiler must prove, reported in
every mode (also with `--hbc=full`) and never turned into runtime checks. `assume` states them where the compiler
cannot see them (checked at run time):

| Error | Rule |
|---|---|
| ``` `ps` holds linear elements and may not be empty when it is destroyed ``` | [arrays of linear elements](../../language-reference/book/ownership/lifecycle.html#arrays-of-linear-elements) |
| ``` the global `g` holds linear values and may not be empty when `main` ends ``` (or *when the context ends*, for a `@tls` global) | [linear globals](../../language-reference/book/items/globals.html#linear-globals) (*since 0.0.6*) |
| ``` the global `g` holds linear values, but the destruction of the global `h` may refill it after `main` has ended ``` | linear globals |
| ``` `max` returns a link to the local variable `p`, which is destroyed when `max` returns ``` | [returned links](../../language-reference/book/items/functions.html) (*since 0.0.7*, D151); labels the local, the link creation and the return |
| ``` overwriting `o` may change the variant of an enum while `p` links into its payload ``` (also *taking the value out of*, *destroying*, *calling `reset` with `&mut o`*, *calling `swap` ..*, *calling `kill` (which may write storage it is not given)*, *destroying `d` (whose destructor may write storage it is not given)*) | [links into a payload beyond the arm](../../language-reference/book/expr/match.html#links-into-a-payload-beyond-the-arm) (*since 0.0.9*, Q95): the frozen-variant duty; labels the write, the creation of the link and the variables holding it |
| ``` the `lock` block on `o` ends while `keep` links into the payload of an enum in it ``` | the same duty for shared-mutable values: the link must not outlive the `lock` block |
| ``` a link into the payload bound in place by `p` is kept where its variant cannot be guarded: .. ``` (stored behind a parameter, in a heap object, given to a context or to a function that may keep it) | the same rule: a link into an inline payload lives only in variables of the function holding the duty, or is returned to its callers |

Each names the value, labels its declaration, the operations that may have refilled it and the point where it must
be empty, and proposes how to empty it.

### Conditions

*Since 0.0.8* (D86, D148). The [conditions](../../language-reference/book/conditions.html) of parameters and variables
are static obligations too, checked in every mode. *Since 0.2.10 (preview)* a precondition at a call that is not
known to hold (the first and the last error below) is an error only in static or strict mode (`@static`,
`--static`, `@strict`, `--strict`), with a note that it would be checked at run time otherwise; in the default
mode the compiler [checks it at run time](../../language-reference/book/conditions.html#checked-preconditions) and
lists the check in the report (category *precondition*), with the same reason and the fix that guards the call:

| Error | Meaning |
|---|---|
| ``` the precondition `b != 0` of `div` is not known to hold here ``` | static or strict mode: no test, fact or `assume` before the call shows the condition (written with the arguments); labels the condition's declaration; the hint guards the call (fix: *guard the call with `if b != 0`*) or adds the condition to the calling function's preconditions; for arithmetic (`n * n <= a.len`) a note says where a computed term is known; a one-line note points to the language reference's conditions chapter for what the compiler proves conditions from |
| ``` the precondition `0 != 0` of `div` never holds here ``` | the facts at the call contradict the condition |
| ``` the precondition `x != 0` of `div` does not hold here ``` | *since 0.2.4 (preview)*; static or strict mode only *since 0.2.10*: the solver found inputs of the calling function for which the condition fails; a note shows them (*it fails for x = 0*), and the hints change the call or the preconditions instead of offering `assume` |
| ``` the postcondition `add > 22` of `add` does not hold ``` (or *is not known to hold*, *never holds*) | *since 0.2.4 (preview)*: at the postcondition, labelling the return that does not establish it; a refuted one shows the inputs (*for a = 11, b = 11 (allowed by the preconditions) the result is 22*). A loop invariant is likewise the error's location, with the loop's start, the end of an iteration or the `continue` as the label |
| (any of these, for a condition that compares floats) | *since 0.2.8 (preview)*: the inputs are found for floats too, written exactly and briefly (*for a = 1e-45, b = 2.0 (allowed by the preconditions) the result is 0.0*); a note says that float arithmetic rounds (underflow to 0, overflow to infinity, infinity and NaN pass through) and that float conditions are never proven from arithmetic |
| ``` the condition `y > 3` of `y` is not known to hold after this assignment ``` (or *never holds*) | a write to a variable with a condition (also its initialization) does not establish it |
| ``` this takes a mutable link to `y`, which has a condition ``` | a write through the link could not be checked; labels the condition |
| ``` the condition `a < 5` is stronger than the precondition of the trait's `f` ``` | an implementation may only weaken a trait member's precondition |
| ``` this part of a precondition calls a function ``` (computes with `<<`, indexes a sequence, ..; for a variable also computes with `+`) | outside the fragment of conditions |
| ``` this operand of `*` has type `f32`, but arithmetic in a condition is on integers only ``` / ``` the operands of `*` have different types ``` | arithmetic in a precondition (since 0.0.9, Q101) is on integers of one type |
| ``` this arithmetic of literals does not fit into `u8` ``` (or *divides by zero*) | the arithmetic of a precondition must be defined; literals are folded where they are written |
| ``` the condition of a variable cannot read through a link ``` / ``` .. cannot read the global `g` ``` | a condition of a variable reads only the variable, literals and immutable globals |

### Static and strict mode

[Static and strict mode](../../language-reference/book/hbc/static-mode.html) turn remaining runtime checks into errors.
Each error carries the text and the advice of the check's report entry and names the attribute or flag that forbids it.

| Error | Meaning |
|---|---|
| ``` static mode forbids the runtime lifetime check L0001 in `f`: .. ``` (or *strict mode forbids*) | the compiler cannot prove a memory-safety check. In strict mode, a fix or hint gives the `assume` that states the check, where a memory predicate does |
| ``` strict mode forbids the runtime bounds check B0001 in `at`: .. ``` (or *static mode forbids*) | the item requests the category `bounds`. The hints offer the missing precondition or a test and, in strict mode, the condition to `assume` (fix: *insert `assume i < xs.len`*) |
| ``` strict mode forbids the runtime arithmetic check Z0001 in `ratio`: .. ``` (or *static mode forbids*) | the item requests the category `arith`; the hints are those of a bounds check |
| ``` a proven stack bound forbids the runtime stack check P0001 in `even`: .. ``` | the item requests the category `stack`, in either mode: bound the depth of the recursion |
| ``` static mode forbids the assumption S0001 in `at`: .. ``` | an `assume` is checked at run time, which static mode forbids and strict mode allows |
| ``` the arguments of `@strict` are `all` or a comma-separated list of `bounds`, `arith` and `stack` ``` (or *of `@static`*) | an argument names no category |

If one declaration requests the category and another one makes the function static, the error names both.
