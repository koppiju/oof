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

The same happens if only a part of the value moves out. The optional is `none` afterwards, and the parts that did not
move are destroyed at the end of the statement, or of the arm whose pattern took the value apart:

```oof
use std.io

struct Item(u32 id)
impl Item {
    @implicit
    pub u0 drop(Self self) { io::println(f"destroy {self.id}") }
}

struct Pair(*Item first, *Item second, u32 size)

u8 main() {
    ?Pair pair = some(Pair(new Item(1), new Item(2), 20))
    size := (pair?!).size                // copies the number: `pair` keeps its value
    first := (pair?!).first              // moves a part: `pair` is `none` now, `second` is destroyed
    io::println(f"{size} {first.id} {pair == none}")
    0
}
```

```text
destroy 2
20 1 true
destroy 1
```

If the part is an optional itself, only this part becomes `none`, and the value around it stays where it is. There is one
exception: if the way to the part leads through a `*mut T` owner in the optional, the owner is taken out, and the outer
optional becomes `none` too. For a variable `*mut Node s`, `n := (*s.next?!).next` takes the next node out of `s` and
destroys what is left of it. If `s` is a `*Node`, whose parts are read-only, `s.next` keeps its value.

An optional variable doesn't have to be `mut` for this: taking a value is a move, not an assignment. Copying a part or
linking to it takes nothing, and neither does a pattern that doesn't match or whose guard is false. It is an error to
take a value, or a part of it, through a `&` link or out of a global variable.

A [closure](../expr/lambdas.md) that takes a value or a part of it out of an optional variable takes the whole optional
when it is called. So the variable is empty after the call, even if the pattern in the closure doesn't match.

So an owner can be taken out of an object that is only reachable through a link: declare the field optional. The
object stays complete, with `none` in the field.

## Optional owners and links

`?*T` and `?&T` are the building blocks of linked data structures: a node owns the next one, if there is one, and
links to the previous one, if there is one. They need no more storage than the pointer itself.

## Restrictions

A [link](indirection.md#links) may point to the value inside an optional only while the optional keeps it:
assigning `none` would remove the value under the link. So while such a link is still used, the optional cannot be
written:

```oof,error
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut ?Point p = Point(1, 2)
inner := &p?!               // a link to the point stored inside the optional
p = none                    // error: `inner` links into the payload of `p` and is used below
?*mut Point q = new Point(3, 4)
target := &*q?!             // the point lies in a heap object of its own
#     io::println(f"{inner.x} {target.x}")
#     0
# }
```

The rule is the same for every link into the payload, also those the compiler makes for a method call or a format
string; see [Address stability](../hbc/address-stability.md). To work on the value in place over a longer stretch,
match the optional through a link: in `if some(v) = &mut p { .. }`, `v` is the value itself, and nothing else can
change `p` during the block. See [Bindings](../expr/match.md#bindings).
