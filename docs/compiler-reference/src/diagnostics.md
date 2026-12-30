# Diagnostics

An error or warning of oof has three parts: *what* is wrong, *why* it is wrong, and *how* to fix it. This program uses a value
after it was given away:

```oof,error
use std.io

u0 consume([char] text) {
    io::println(text)
}

u8 main() {
    [char] name = "Ada"
    consume(name)
    consume(name) // error
    0
}
```

```console
$ oofc check main.oof
Error: use of moved value `name`
    ╭─[ main.oof:10:5 ]
    │
  8 │     [char] name = "Ada"
    │            ──┬─
    │              ╰─── `name` declared here
  9 │     consume(name)
    │     ──────┬──────
    │           ╰──────── `name` is moved here
 10 │     consume(name)
    │     ──────┬──────
    │           ╰──────── `name` is used here after the move
    │
    │ Help: where a link suffices, pass `&name` instead of moving the value; otherwise assign `name` a new value before using it again
    │
    │ Note: a move transfers the value to its new owner and leaves the place without a value
────╯
```

- The first line says what is wrong. The place follows as file, line and column.
- The marked places in the source explain how the problem comes about: here the declaration, the first use and the second.
- `Help` proposes a solution, `Note` explains the rule.

The [warnings](warnings.md) have a page of their own.

## The short form

With `--diagnostics=plain`, each place takes one line. This form is meant for scripts and for tools that jump to a place in a
file:

```console
$ oofc check main.oof --diagnostics=plain
main.oof:10:5: error: use of moved value `name`
main.oof:10:5: note: `name` is used here after the move
main.oof:9:5: note: `name` is moved here
main.oof:8:12: note: `name` declared here
  note: a move transfers the value to its new owner and leaves the place without a value
  note: hint: where a link suffices, pass `&name` instead of moving the value; otherwise assign `name` a new value before using it again
```

Lines and columns are counted from 1. A column is the number of a byte, so a character outside of ASCII counts more than once.
The [options](options.md#diagnostics) also control the colours.

## Errors about memory

oof checks most of its rules about memory when the program runs if it cannot prove them. Some violations are errors all the
same: those that would happen in every run, and those of rules that must always be proven.

The rest of this page explains these errors. If a message is not here, its own notes should suffice.

### `is owned by a value reached through the read-only owner` {#read-only-owners}

An owner `*T` does not permit changes to the value it owns, nor to anything inside of it. The message also reads
`it is the target of the read-only owner`.

```oof,error
struct Node(u32 value)

u8 main() {
    *Node node = new Node(1)
    node.value = 2 // error
    0
}
```

Give the owner the type `*mut Node`, or write `mut node := new Node(1)`. A `*T` cannot be turned back into `*mut T`. See
[frozen values](../../language-reference/book/types/indirection.html#frozen-values).

### `lifetime check … always fails` {#checks-that-always-fail}

A value is destroyed or overwritten although a link to it is used afterwards:

```oof,error
use std.io

u8 main() {
    mut p := new 5u32
    r := &*p
    p = new 6u32 // error
    io::println(*r)
    0
}
```

Use the link only before the change, or keep the old value. If the link is stored in a field and the value was taken out of an
optional with `if some(x) = p`, write `if some(x) = &mut p`, so that the value stays in its place.

With `--hbc=full`, this is not an error, but the program panics when it gets there.

### `may relocate its buffer, but … still links into its elements`

A growable array moves its elements to a larger block of memory when it is full. A link to an element would then lead to the
old block:

```oof,error
use std.io

u8 main() {
    mut [[char]] names = ["Ada", "Alan"]
    first := &names[0]
    names.push("Grace") // error
    io::println(first)
    0
}
```

Use the index instead of a link (`names[0]`), copy the element, or call `push` first. The same applies to `pop` and to functions
that call `push` or `pop` for an array that is passed to them. See
[relocation checks](../../language-reference/book/hbc/runtime-checks.html#relocation-checks).

### `returns a link to the local variable`

The variable is destroyed when the function returns, so the link would lead nowhere. Return the value itself. See
[functions](../../language-reference/book/items/functions.html).

### `may change the variant of an enum while … links into its payload`

After a `match` on an enum, a link leads to the contents of the current variant. While it exists, nothing may replace the enum by
another variant, because the contents would be gone. Messages that begin with *taking the value out of*, *destroying*,
*calling* or *starting a task* report the same problem. So do the messages that a `lock` block ends while such a link exists, and that the link
is stored in a place that the compiler cannot watch.

The compiler compares types, not places: it also refuses a change of another enum of the same type. In particular, two
parameters may lead to the same enum, because a caller may write `f(&mut v, &mut v)`. The message then names both.

Finish using the link before the change, or copy what you need. See
[links into a payload](../../language-reference/book/expr/match.html#links-into-a-payload-beyond-the-arm).

### `holds linear elements and may not be empty when it is destroyed`

Values of a [linear type](../../language-reference/book/ownership/lifecycle.html), such as futures, must be used up
explicitly. An array with such values must therefore be empty when it is destroyed. Consume the elements with
`futures->drain((f) => ..)` or with a loop: `for f in futures { discard f->join() }`. For
[global variables](../../language-reference/book/items/globals.html#linear-globals), the same must be true at the end of the
program.

If you know that the array is empty but the compiler does not, end it with `futures->free()`: the program then checks it.

### `destroys values of the linear type … which must be consumed instead`

A generic type or function is used with a linear type, but its code destroys a value of its type parameter, or its `drop`
frees a block of `sal.heap` without taking the values out of it. The message shows
the use and the place in the generic code. Keep the values in a growable array, or change the generic code so that it hands
every value on. See
[linear type arguments](../../language-reference/book/types/generics.html#linear-type-arguments).

## Errors about conditions {#conditions}

A [condition](../../language-reference/book/conditions.html) limits the values of a parameter, a result or a variable, such as
`u32 b: b != 0`.

### `the precondition … never holds here`

The call passes a value that violates the condition of the parameter in every run:

```oof,error
use std.io

u8 half(u8 n: n % 2 == 0) => n / 2

u8 main() {
    n := 3u8
    io::println(half(n)) // error
    0
}
```

Pass another value.

### `the precondition … is not known to hold here`

The compiler cannot prove that the value meets the condition. Normally this is not an error: the compiler inserts a check that
runs with the program and lists it in the report (see
[checked preconditions](../../language-reference/book/conditions.html#checked-preconditions)). It is an error in
[static and strict mode](../../language-reference/book/hbc/static-mode.html).

Test the condition before the call (`if b != 0 { .. }`), or give the calling function the same precondition. If the solver has
found values with which the call fails, the message is `… does not hold here`, and a note shows them: `it fails for x = 0`.

### `the postcondition … does not hold`

A function promises something about its result that is not true, or that the compiler cannot prove (`is not known to hold`). If
possible, a [counterexample](../../language-reference/book/conditions.html#the-solver) shows inputs for which it is wrong:

```oof,error
u32 add(u32 a: a < 50, u32 b: b < 50) ensure add > 22 => a + b // error

u8 main() => add(1, 2) as u8
```

```console
$ oofc check main.oof --diagnostics=plain
main.oof:1:46: error: the postcondition `add > 22` of `add` does not hold
main.oof:1:58: note: returns `a + b` here
  note: counterexample: for `a = 0`, `b = 0` the result is 0, and `0 > 22` is false
  note: hint: weaken the postcondition, or strengthen the preconditions so that every input they admit gives a result that satisfies it
```

The same messages exist for loop invariants. With floating point numbers, note that their arithmetic rounds; the compiler does
not prove conditions from it.

### `the condition … of … is not known to hold after this assignment`

A variable with a condition gets a value for which the compiler cannot prove it. Test the value before the assignment.

### `this takes a mutable link to …, which has a condition`

Through a mutable link, the variable could be changed without the compiler noticing. Pass the value and assign the result
instead.

### `is stronger than the precondition of the trait's …`

The implementation of a trait demands more from its callers than the trait does. Callers who know only the trait would break
that condition. An implementation may only demand the same or less.

### Errors in the condition itself

A condition compares values, uses `&&`, `||` and `!`, and does simple arithmetic on integers of one type. It can call functions
without side effects. Anything else is an error, such as a shift, arithmetic on floating point numbers, or literals whose sum
does not fit into the type. The condition of a variable is more limited: it uses the variable itself, literals and global
constants, without arithmetic. See the [language reference](../../language-reference/book/conditions.html#the-fragment).

## Errors of static and strict mode {#static-and-strict-mode}

[Static and strict mode](../../language-reference/book/hbc/static-mode.html) turn runtime checks that remain into errors. The
message contains what the [report](../../language-reference/book/hbc/report.html) says about the check, and names the attribute
or option that forbids it.

### `static mode forbids the runtime … check`, `strict mode forbids …` {#forbidden-check}

The compiler cannot prove that the operation always succeeds:

```oof,error
@strict(bounds)
u32 at([]u32 xs, usize i) => xs[i] // error

u8 main() => at(&[1, 2, 3], 1) as u8
```

Add the precondition that the hint proposes, here `usize i: i < xs.len`, or test the value before. In strict mode, you can also
write `assume i < xs.len`, which is checked when the program runs.

`@static` and `@strict` without arguments cover every kind of check. If only some of them matter to you, name their
[categories](../../language-reference/book/hbc/static-mode.html#categories): `@static(memory)` is about memory safety only.

### `a proven stack bound forbids the runtime stack check` {#forbidden-stack-check}

The category `stack` is demanded, by its name or by `@static` or `@strict` without arguments, but the compiler does not know how deep a recursion goes. Limit the depth, for example with a
precondition; see [the stack](../../language-reference/book/hbc/stack.html).

### `static mode forbids the assumption` {#forbidden-assumption}

An `assume` is checked when the program runs, and static mode does not permit this, whatever categories it names. Prove the condition, or use strict mode.
