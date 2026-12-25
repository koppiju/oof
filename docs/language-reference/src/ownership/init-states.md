# Initialization states

A variable cannot be used before it has a value, nor after its value has moved away. The compiler checks this for each
use, on every path through the function:

```oof,error
use std.io

struct Box([char] text)

u0 consume(Box b) { io::println(b.text) }

u0 maybe(u1 c) {
    b := Box("x")
    if c { consume(b) }         // `b` moves away on this path only
    io::println(b.text)         // error: `b` may have moved
}
```

At every point of the program, a variable is in one of three states:

| State | Meaning | May be read | May be assigned |
|---|---|---|---|
| *uninitialized* | declared without a value | no | yes |
| *live* | holds a value | yes | yes, if it is `mut`; the old value is destroyed first |
| *moved-out* | its value has moved away | no | yes, if it is `mut`; it is then live again |

Each field of a struct has a state of its own, also through owners. A struct as a whole is live if all its fields are.

**Where paths meet**, a variable is live only if it is live on every path. Above, `b` counts as moved-out after the
`if`. The program still knows on which path the value is left, and destroys it at the end of the scope.

**A value may come later.** A variable can be declared without a value, if every path gives it one before it is used.
It needs no `mut` if no path gives it a value twice:

```oof
u32 pick(u1 c) {
    u32 x
    if c { x = 1 } else { x = 2 }
    x
}
```

**Field by field.** A struct variable can also be filled one field after the other. As soon as every field has a value,
the struct is live, just as if it had been created at once. If only some fields were filled, only those are destroyed
at the end. The same is possible with a value that moved away, but then the struct must not be left half filled: see
[Refilling a moved-out value](copy-move.md#refilling-a-moved-out-value).

```oof
use std.io

struct Point(i32 x, i32 y)

u8 main() {
    mut Point p
    p.x = 3
    p.y = 4                     // now `p` holds a value
    io::println(f"{p.x + p.y}")
    0
}
```

```text
7
```
