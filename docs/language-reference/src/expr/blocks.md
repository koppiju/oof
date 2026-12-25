# Blocks and declarations

A block `{ .. }` groups statements. The variables declared in it exist until its end, and its last expression is its
value.

```oof
use std.io

u8 main() {
    u32 side = 4                     // a variable with a declared type
    area := side * side              // a variable whose type is taken from the value
    mut count := 0                   // `mut`: can be changed
    count += 1

    volume := {                         // a block with a value
        height := 10u32
        area * height
    }
    io::println(f"{area} {volume} {count}")
    0
}
```

```text
16 160 1
```

## Blocks

```ebnf
block      = "{" { statement terminator } [ statement ] "}" ;
terminator = ";" | line_break ;
```

The value of a block is the value of its last statement, if this is an expression without a `;`. Otherwise the block
has no value (the type `u0`). So has the empty block `{}`.

```oof,error
u32 next(u32 n) { n + 1 }

u8 main() {
    u32 a = { t := next(2); t * t }        // 9
    u32 b = { if a > 5 { 1 } else { 2 } }  // 1: the `if` is the last statement
    u32 c = { x := 3 }                     // error: a declaration has no value
    (a + b + c) as u8
}
```

**Function bodies** are blocks. The value of the body is the result of the function, as if `return` were written
before it. A function with a result must give one on every path.

## Statement termination

A statement ends at the end of its line; a `;` is only needed between statements on the same line. The statement goes
on in the next line in these cases:

- The line is not complete: it ends with an operator or a comma, or a `(` or `[` is still open.
- The next line starts with something that cannot start a statement: `.` and `?.`, a binary operator such as `+`, `/`,
  `==`, `&&`, `else`, `as` or `catch`, or an assignment operator.

```oof
# use std.io
# u8 main() {
a := 5
b := 3
total := [1, 2, 3]
    .len                        // goes on
sum := a +                      // goes on
    b
product := a * 2
    + b                         // goes on
io::println(f"{total} {sum} {product}")
#     0
# }
```

```text
3 8 13
```

**Take care with `-`, `*`, `&`, `..`, `(`, `[` and `!`** at the start of a line: they can start a statement, so they
do. Write such an operator at the end of the line before:

```oof,error
u8 main() {
    a := 5
    b := 3
    difference := a
        - b                 // error: a statement of its own, whose value is not used
    difference as u8
}
```

Some details:

- The value of `return` and `break` starts on the same line. A `return` alone on its line returns nothing.
- In a declaration, the name is on the same line as the type.
- A statement that starts with a block, `if`, `match` or a loop ends with its `}`. To go on with its value, put it in
  parentheses (`(match x { .. }) + 1`), or store it in a variable first.
- Declarations outside of functions, such as `use std.io`, end at the end of the line in the same way.

## Scopes

A variable can be used from its declaration to the end of the block that contains it. This part of the program is its
*scope*. Parameters belong to the whole body of the function. The names in the pattern of a `match` arm, an `if` or a
`for` belong to the block behind the pattern.

At the end of the scope, the variables are destroyed, the last one first. This happens no matter how the block is
left, also with `return`, `break` or an error. See [Object lifecycle](../ownership/lifecycle.md).

### No shadowing

A name that is in use cannot be declared a second time. So within its scope, a name always means the same thing, and a
declaration that was meant as an assignment is found:

```oof,error
# use std.io
u32 limit(u32 x) {
    u32 y = 1
    u32 y = 2           // error: `y` is already declared
    u32 x = 3           // error: `x` is a parameter
    {
        y := 5          // error: `y` is declared in the block around this one
        limit := 0      // error: `limit` is the name of a function
    }
    { z := 1; io::println(f"{z}") }
    { z := 2; io::println(f"{z}") }    // fine: the first `z` does not exist any more
    x + y
}
```

This holds for all kinds of variables: declarations, parameters, parameters of lambdas, and names in patterns, `for`,
`lock` and `catch`. Names that are taken are the parameters and variables visible at that point, and all items visible
in the module: functions, types, global variables, and imported modules such as `io`.

## Variable declarations

```ebnf
declaration = [ modifier ] type identifier [ ( "=" | ":=" ) expression ]
            | [ modifier ] type identifier ":" condition "=" expression     // see "Conditions"
            | [ modifier ] identifier ":=" expression ;
modifier    = "mut" | "sync" ;
```

| Form | Meaning |
|---|---|
| `x := e` | the type is that of `e`; a number without a suffix is an `i32` or `f64` |
| `T x = e`, `T x := e` | `e` must have the type `T` or [convert](../types/conversions.md) to it |
| `T x` | no value yet; `x` must get one before it is used |
| `T x: c = e` | the [condition](../conditions.md) `c` must hold for the value |

Without `mut`, a variable gets its value once and keeps it. With `mut`, it can be assigned again and changed in place.
With `sync`, tasks that run at the same time can share it ([Shared variables](../concurrency.md#shared-variables)).

```oof,error
struct Point(i32 x, i32 y)

u8 main() {
    u8 x = 42
    x = 1                       // error: `x` is not `mut`
    mut y := 42
    y = 67

    u32 z                       // gets its value below, exactly once on every path
    if y > 50 { z = 1 } else { z = 2 }

    p := new Point(1, 2)        // the owner of a point on the heap
    p.x = z as i32              // changes the point, not the variable `p`
    x + p.x as u8
}
```

`mut` is about the variable itself. What can be changed behind a pointer is decided by the type of the pointer; `new`
gives a `*mut T` ([Owners](../types/indirection.md#owners)). More about variables without a value is under
[Initialization states](../ownership/init-states.md).

A value of a move type moves from the place it comes from into the new variable
([Copy, move and clone](../ownership/copy-move.md)). A variable cannot have the type `u0`, `never` or `[T; 0]`.

## Unpacking

A declaration with several names takes a struct or a [tuple](../types/tuples.md) apart, one variable for each field,
in the order of the fields:

```oof
# use std.io
@copy
struct Vec3(f32 x, f32 y, f32 z)

# u8 main() {
v := Vec3(1, 2, 3)
x, y, z := v
a, _, mut c := v                // `_` skips a field, `mut` is for `c` only
c += 0.5
.., last := v                   // `..` skips all the others
io::println(f"{x} {y} {z} {a} {c} {last}")
#     0
# }
```

```text
1 2 3 1 3.5 3
```

```ebnf
unpacking     = unpack_target "," unpack_target { "," unpack_target } ":=" expression ;
unpack_target = [ modifier ] identifier | "_" | ".." ;
```

- There must be one target for each field, unless there is a `..`. It can stand once, at any position.
- Targets are single names. To take apart a field, unpack it in another statement.
- All fields must be [visible](../items/visibility.md).

**Move types.** The value is used up, and each new variable is responsible for its part. Skipped fields are destroyed.
The destructor of the struct does *not* run. This is the way to take apart a value with a destructor, and the reason
why only the module that can see all fields may do it. A field of a [linear
type](../ownership/lifecycle.md#destructors) cannot be skipped, since it must be used up.

**Through a link.** If the value is a link, the new variables are links to the fields, and nothing moves:

```oof
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut q := Point(5, 6)
x, _ := &mut q                  // `x` is a `&mut i32`
*x = 9
io::println(f"{q.x} {q.y}")
#     0
# }
```

```text
9 6
```
