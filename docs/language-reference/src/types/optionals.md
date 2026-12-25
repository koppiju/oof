# Optionals

An optional is a value that may be missing: the result of a search, the next node of a list, an entry of a form that was
left empty. The type `?T` holds either `some(v)` with a value `v` of type `T`, or `none`.

```oof
use std.io

?usize position([]char text, char wanted) {
    for i in 0..text.len {
        if text[i] == wanted { return some(i) }
    }
    none
}

u8 main() {
    if some(i) = position("hello", 'l') {
        io::println(f"found at {i}")
    }
    if position("hello", 'x') == none { io::println("no x") }
    0
}
```

```text
found at 2
no x
```

The compiler makes sure that nobody forgets the missing case: a `?usize` is not a `usize`, so the value must be taken
out before it can be used. There are no null pointers in oof; an optional takes their place.

A plain value converts to an optional by itself: `?u32 c = 5` is `some(5)`. `?T` is a copy type if `T` is one, and a
move type otherwise ([Copy types and move types](index.md#copy-types-and-move-types)).

## Inspecting optionals

```oof
# use std.io
struct Point(i32 x, i32 y)

i32 use_them(?i32 b, ?Point p) {
    // runs the block if there is a value, and names it `x`
    if some(x) = b { io::println(f"some {x}") }

    i32 v = b else 0                  // the value, or 0 if it is missing
    ?i32 px = p?.x                    // the field `x` of the value, or `none`
    i32 w = b?!                       // the value; panics if it is missing
    v + w + (px else 0)
}

# u8 main() {
#     io::println(f"{use_them(3, Point(1, 2))}")
#     0
# }
```

```text
some 3
7
```

| Form | Meaning | Described in |
|---|---|---|
| `if some(x) = e { .. }`, `while some(x) = e { .. }` | run a block with the value | [Conditions](../expr/control-flow.md#conditions) |
| `match e { some(x) => .., none => .. }` | handle both cases | [Pattern matching](../expr/match.md) |
| `e else fallback` | the value, or the fallback | [`else`](../expr/operators.md#else) |
| `e else return none` | the value, or give `none` to the caller | [`else`](../expr/operators.md#else) |
| `e?.f`, `e?.m(..)`, `e?->f(..)` | go on with the value, or skip the rest and give `none`; also if `e` is a call that fails | [Optional chaining](../expr/operators.md#optional-chaining) |
| `e?!` | the value, or a panic | [Postfix operators](../expr/operators.md#postfix-operators) |
| `e == none`, `e != none` | test whether there is a value | [Comparison operators](../expr/operators.md#comparison-operators) |

## Moving out of optionals

A value of a move type that is taken out of an optional leaves `none` behind. The optional itself stays usable:

```oof
# use std.io
# u8 main() {
mut ?*mut u32 slot = some(new 7)
?*mut u32 taken = slot                // `slot` is `none` now
io::println(f"{slot} {taken}")
slot = some(new 8)
#     io::println(f"{slot}")
#     0
# }
```

```text
none some(7)
some(8)
```

So an owner can be taken out of an object that is only reachable through a link: declare the field optional. The
object stays complete, with `none` in the field.

## Optional owners and links

`?*T` and `?&T` are the building blocks of linked data structures: a node owns the next one, if there is one, and
links to the previous one, if there is one. They need no more storage than the pointer itself.

## Restrictions

A [link](indirection.md#links) cannot point to the value inside an optional, because assigning `none` would remove the
value under the link:

```oof,error
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut ?Point p = Point(1, 2)
whole := &p                 // a link to the optional
inner := &p?!               // error: the point is stored inside the optional
?*mut Point q = new Point(3, 4)
target := &*q?!             // the point lies in a heap object of its own
#     io::println(f"{*whole == none} {inner.x} {target.x}")
#     0
# }
```

To work on the value in place, match the optional through a link: in `if some(v) = &mut p { .. }`, `v` is the value
itself, and nothing else can change `p` during the block. See [Bindings](../expr/match.md#bindings).
