# Expressions and statements

The body of a function consists of statements. Most of them are *expressions*: code that computes a value, such as
`a + b` or `area(r)`. In oof, blocks, `if`, `match` and loops are expressions too, so they can stand where a value is
needed:

```oof
use std.io

u8 main() {
    mut total := 0                          // a declaration
    for n in [3, 8, 5] {                    // a loop
        points := if n > 4 { 2 } else { 1 } // an `if` that has a value
        total += points
    }
    io::println(f"{total}")
    0                          // the value of the block, and so the result of `main`
}
```

```text
5
```

| Topic | Page |
|---|---|
| `{ .. }`, variables, unpacking | [Blocks and declarations](blocks.md) |
| `+`, `==`, `else`, `?.`, `=`, `..` and all others | [Operators](operators.md) |
| `if`, `while`, `for`, `loop`, `return`, `break`, `continue` | [Control flow](control-flow.md) |
| `match` | [Pattern matching](match.md) |
| `f(x)`, `v.push(x)`, `t->join()` | [Calls and methods](calls.md) |
| `(x) => x + 1` | [Lambdas](lambdas.md) |
| `f"x = {x}"` | [Formatting](format.md) |
| `!`, `!!`, `catch`, `oof` | [Error handling](../errors.md) |
| `unsafe` | [Unsafe code](../unsafe.md) |
| `lock`, `thread::spawn { .. }` | [Concurrency](../concurrency.md) |

```ebnf
expression     = assign_expr ;                         // see "Operators"
primary_expr   = literal
               | "none" | "some" "(" expression ")"
               | path_expr                             // variable, function, enum variant, type
               | "this"
               | "(" expression ")"
               | list_literal
               | "typeof" "(" expression ")" | "sizeof" "(" type ")"
               | lambda | oof_expr | block_like | jump_expr ;
block_like     = block | unsafe_block | if_expr | loop_expr | while_expr | for_expr
               | match_expr | lock_block | context_block ;
jump_expr      = "return" [ expression ] | "break" [ expression ] | "continue" ;
path_expr      = path ;
list_literal   = "[" [ expression { "," expression } [ "," ] ] "]"
               | "[" expression ";" expression "]" ;
```

A single name stands for the local variable of that name, if there is one, and otherwise for an item. Where an enum is
expected, it may also be one of its [variants](../items/enums.md#variants-without-their-enum).

## Places and values

Some expressions name a **place**: a location where a value is stored, such as a variable. All others only give a
**value**, such as `a + b`. The difference matters because only a place can be assigned.

These expressions are places:

- a variable or parameter `x`,
- the target `*p` of a pointer,
- a field `e.f` of a place, or of what an owner or link points to,
- an element `e[i]` of a sequence,
- the content `e?!` of an optional that is a place.

What happens to a place depends on where it is written:

- **Its value is used**: `b := a`, `f(a)`. The value is copied if it has a
  [copy type](../types/index.md#copy-types-and-move-types), and moved out of the place otherwise.
- **The place itself is used**: on the left of an assignment, after `&` and `&mut`, before the dot of a method call,
  and in `match e` and `if some(x) = e`. Nothing is copied or moved.

**Temporaries.** A value can be used where a place is needed, as in `Point(3, 4).len()` or `&Point(1, 2)`. The
compiler then stores it in a *temporary*, a variable without a name. It is destroyed at the end of the statement. If
the link initializes a variable, as in `r := &Point(1, 2)`, the temporary lives as long as the variable.

```oof
use std.io

struct Guard([]char name)

impl Guard {
    []char .label() { this.name }

    @implicit
    pub u0 drop(Self self) {                 // runs when a `Guard` is destroyed
        io::println(f"end of {self.name}")
        name, .. := self
        discard name
    }
}

u8 main() {
    long := &Guard("long")
    io::println(Guard("short").label())
    io::println(f"still there: {long.name}")
    0
}
```

```text
short
end of short
still there: long
end of long
```

### Mutable places

Assigning to a place, linking to it with `&mut` and calling a `mut` method on it need a *mutable* place. These are:

- a variable or parameter that is declared `mut`,
- a field or an element of a mutable place,
- what is reached through a `&mut T`, a `*mut T`, a `[]mut T` or a `#mut T`, unless the pointer itself is reached
  through one that only reads (see [Frozen values](../types/indirection.md#frozen-values)).

Whether a pointer variable can be changed and whether its target can be changed are independent:

```oof,error
struct Point(i32 x, i32 y)

u8 main() {
    a := Point(1, 2)
    b := Point(3, 4)
    mut &Point r = &a
    r = &b                       // `r` can point to another point
    r.x = 1                      // error: but its target can only be read
    *mut Point p = new Point(1, 2)
    p.x = 5                   // the target can be changed, although `p` is not `mut`
    (r.x + p.x) as u8
}
```

## Evaluation order

Expressions are evaluated from left to right: the left operand before the right one, the arguments of a call in the
order in which they are *written*, the elements of a list from the first to the last. There are two exceptions:

- `&&`, `||`, `else`, `catch` and `?.` evaluate what follows only if it is needed.
- In an assignment `p = e` or `p += e`, the right side is evaluated first (see [Assignment](operators.md#assignment)).

```oof
use std.io

u32 say(u32 n) {
    io::println(f"{n}")
    n
}

u8 main() {
    mut [u32; 5] a = [0; 5]
    a[say(1) as usize] = say(2) + say(3) * say(4)
    0
}
```

```text
2
3
4
1
```

The value of an operand is fixed before the next operand is evaluated. A later operand that changes the variable does not
change it:

```oof
use std.io

u32 bump(&mut u32 x) { *x += 1; *x }

u8 main() {
    mut a := 1u32
    io::println(f"{a * 10 + bump(&mut a)}")      // 1 * 10 + 2
    io::println(f"{a} {bump(&mut a)} {a}")
    0
}
```

```text
12
2 3 3
```

Four things are no values yet when the next operand is evaluated:

- A link: `f(&a, bump(&mut a))` gives `f` a link to `a`, which has changed by the time `f` reads it.
- The left side of `a == b` or `a < b` if its type implements `Eq` or `Ord`, by hand or with `@impl`: the comparison is
  a call with links to both sides, so it reads `a` after `b` has been evaluated.
- The array in `xs[i]`: it is read after `i`. If `i` is a call that replaces `xs`, the element comes from the new array.
- The array of a built-in method such as `xs.push(v)`: it is found after `v`. The same goes for the array of a slice
  `xs[i..j]`, which is found after `i` and `j`, and for the targets of a `lock` block: if a later target calls a function, the
  earlier ones are found after this call.

This holds for the whole way to an element or a field. In `grid[f()].cells[g()]`, first `f()` runs, then `g()`. Only
then does the program look up `grid`, check the first index, look up `cells` and check the second index. None of your
code runs between these steps. So if `g()` empties `grid`, the program stops with a panic at the first index. In the same
way, `(o?!).items.push(take(&mut o))` stops with `unwrapped none` if `take` has emptied `o`. An assignment looks up its
target in this way after it has evaluated the right side.

`replace` and `swap` get links, and a link is a value like any other argument: `replace(&mut xs[0], f())` first makes the
link to `xs[0]`, then calls `f()`. If `f()` moves or destroys the elements of `xs`, that is a compile error, or a panic
where the compiler cannot see it.

Two statements are easier to read than one expression that changes and reads the same variable.

## Statements

```ebnf
statement = declaration | unpacking | expression ;
```

A statement ends at the end of the line or with a `;` ([Statement termination](blocks.md#statement-termination)).
Functions, structs and other items cannot be declared inside of a block.

A value that nobody uses is probably a mistake. So a statement in the middle of a block must not have a value, and one
with a `;` neither. `discard e` says that the value is not needed:

```oof,error
u32 compute(u32 a, u32 b) { a * b }

u8 main() {
    compute(1, 2)            // error: the result is not used
    compute(1, 2);           // error: a `;` does not change that
    discard compute(1, 2)
    0
}
```

The results of functions that are marked
[`@implicit_discardable`](../items/functions.md#discarding-results) can be dropped with a `;` instead.

## Diverging expressions

Some expressions never give a value, because the program goes on somewhere else: `return`, `break`, `continue`,
throwing an error (`oof::E`), a `loop` without a `break`, and a call of a function with the result type
[`never`](../types/primitive.md#functions-that-never-return). They are called *diverging*. They fit wherever a value
of any type is expected:

```oof
# use std.io
u32 double_or_zero(?u32 input) {
    u32 n = input else return 0        // without a value, the function ends here
    n * 2
}

# u8 main() {
#     io::println(f"{double_or_zero(21)} {double_or_zero(none)}")
#     0
# }
```

```text
42 0
```

A block that always reaches a diverging expression is diverging itself.

`return` and `break` take everything to their right as their operand: `return a + b` returns the sum. See
[Control flow](control-flow.md).
