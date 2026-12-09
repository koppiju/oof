# Blocks and declarations

## Blocks

```text
block      = "{" { statement terminator } [ statement ] "}" ;
terminator = ";" | line break ;
```

A block executes its statements in order. Statements are separated by `;` or by a line break; a statement that
starts with a block-like expression needs no terminator (see [Statement termination](#statement-termination)).
The *value* of the block is:

- the value of its last statement, if that statement is an expression that is not terminated by `;`
  (this includes a block-like expression in last position);
- otherwise, if the end of the block cannot be reached because its statements diverge, the block is diverging;
- otherwise the block has type `u0`.

A `;` after a statement makes it evaluate to `u0`: `{ f() }` has the value of `f()`, `{ f(); }` has type `u0`.

```oof
u32 a = { t := f(); t * t }      // u32
u32 b = { g(); }                 // error: the block has type u0
u32 c = { if x { 1 } else { 2 } } // u32: the if is the last statement
```

The empty block `{}` has type `u0`.

## Statement termination

Semicolons are optional. A line break ends a statement if

1. the statement is complete at that point (it does not end with an operator, an opening delimiter or a keyword that
   requires an operand), and
2. the token after the line break can begin an expression or statement.

Consequently a line break does *not* end a statement when the next line starts with a token that can only continue
an expression: `.` (method chains), the binary-only operators (`+`, `/`, `%`, `==`, `!=`, `<`, `<=`, `>`, `>=`,
`&&`, `||`, `else`, `|`, `^`, `<<`, `>>`), assignment operators, `as`, `catch`, `!!`, `?!`. The tokens `-`, `*`,
`&`, `..`, `..=`, `(`, `[` and `!` can also begin an expression, so a line starting with one of them begins a new
statement, also after a type (`w := k as f64` followed by a line `[]u8 b = ..`) and after an error variant
(`.. catch return oof::Bad` followed by a line `(a, b)`). A `?` at the start of a line begins a type (`?u32 x = ..`). Inside parentheses and brackets line breaks are insignificant; inside the braces of a block they are
significant.

The following details complete the rule:

- The operand of `return` and `break` and the upper bound of a range must start on the same line as the keyword or
  the range operator; otherwise they are absent (`return` on a line of its own returns no value).
- In a declaration with explicit type, the name must be on the same line as the type.
- A statement that starts with a block-like expression (`if`, `match`, `loop`, `while`, `for`, a block, `unsafe { }`,
  `lock`, `context`) ends after that expression, without a terminator. An operator after it does not continue it:
  write `(match x { ... }).f()` or bind the value first.

```oof
i32 demo() {
    p := Point(23, 54)
    x, y := p
    mut r := 0
    if x > 0 {
        r = 89
    }
    r                       // the value of the block, returned from demo
}

total := items
    .filter(is_valid)       // continues: a line cannot start with '.'
    .count()
sum := a +
    b                       // continues: the first line ends with an operator
neg := a
-b                          // two statements: 'neg := a' and '-b' (an unused value: error)
```

A statement that is not the last one of its block and whose value is not of type `u0` is an error unless it is
terminated by `;` and its value may be discarded (see [Statements](index.md#statements)).

The body of a function is a block. If its final expression `e` is present, its value is returned, exactly as if it
were written `return e`:

```oof
u32 square(u32 x) { x * x }
```

Items at module level that end with a terminator (`use`, `ext`, `static`, functions without a
body) may also end with a line break instead of `;` (`use std.io`, `i32 LIMIT = 10`).

A function whose return type is not `u0` must return a value on every path: its body must have a value of the
return type or be diverging.

## Scopes

Every block introduces a new scope. A local variable is in scope from the end of its declaration to the end of the
innermost enclosing block. The parameters of a function are in scope in the outermost block of its body, as if
they were declared at its start. The bindings introduced by patterns (`if some(x) = e`, `match` arms, `for`) are
in scope in the block or arm they control.

When a scope is left — normally, or by `return`, `break`, `continue`, a thrown error or a jump through an enclosing
loop — the variables declared in it that are live are destroyed, in reverse declaration order (see
[Object lifecycle](../ownership/lifecycle.md) and [Destruction](../hbc/destruction.md)).

### No shadowing

Names are not shadowed (*since 0.0.7*, D152): in a function, a name denotes one variable from its declaration to
the end of its scope. Declaring a variable — with `:=`, a typed declaration, a pattern binding (`match` arms,
`if`/`while` conditions), the variable of a `for` loop, the binding of a `lock` block or of a `catch`, an unpacking
declaration, a lambda parameter — is an error if the name is already taken there:

- by a parameter of the function, or by a variable that is visible at that point (declared earlier in the same
  block or in an enclosing one);
- by an item visible in the module: a global variable, a function, a type, a trait, an imported name
  or a module alias (`io` after `use std.io`).

Variables of sibling blocks may have the same name: the first is no longer visible where the second is declared.
The error labels both declarations; for `x := e` whose type fits a variable `x` that may be assigned, it proposes
the assignment `x = e` as a quick fix.

```oof
u32 f(u32 x) {
    u32 y = 1
    u32 y = 2           // error: `y` is already declared in this scope
    u32 x = 3           // error: `x` is a parameter of this function
    {
        u32 y = y + 1   // error: `y` is already declared in an enclosing block
        u32 f = 0       // error: `f` is already the name of the function `f`
    }
    { z := 1 }
    { z := 2 }          // fine: the first `z` is not visible here
    y
}
```

The rule removes a class of mistakes in which an inner declaration was meant as an assignment:

```oof
&Point ref
{
    ref := max(&a, &b)  // error: `ref` is already declared in an enclosing block; fix: `ref = max(&a, &b)`
}
io::println(f"{ref.x}")
```

## Variable declarations

```text
declaration = [ modifier ] type identifier [ ( "=" | ":=" ) expression ]   // explicit type
            | [ modifier ] identifier ":=" expression ;            // shorthand, inferred type
modifier    = "mut" | "sync" ;
```

Like every statement, a declaration ends with a `terminator` (`;` or a line break).

- `T x = e` declares a variable of type `T` and initializes it with `e`, which must have type `T` or be
  implicitly convertible to `T` (see [Conversions](../types/conversions.md)).
- `T x := e` is the same as `T x = e` (*since 0.0.9*): `:=` is `=` with an empty
  [condition](../conditions.md), so a typed declaration may be written either way, for every form of type
  (`u32 n := 4`, `?*Node head := none`, `mut (u32, u1) t := (1, true)`). With a condition only
  `=` follows it (`u32 n: n > 0 = 4`); `T x: cond := e` is an error.
- `x := e` declares a variable whose type is the type of `e`. Untyped literals take their default type
  (`n := 7` declares an `i32`).
- `T x` declares a variable without initializing it. It must be assigned before it is used
  (see [Initialization states](../ownership/init-states.md)).
- Without a modifier the variable is immutable: it can be initialized once (also deferred, on every path at most
  once) and is not a mutable place. With `mut` it can be reassigned and mutated in place. With `sync` it is a
  *shared-mutable* variable that can be accessed by several threads (see [Concurrency](../concurrency.md)).
- The type of a variable must not be `u0` (or a type equivalent to it, such as `[T; 0]`).

```oof
u8 x = 42
mut u8 y := 42             // the same as `mut u8 y = 42`
y = 67
x = 1                      // error: x is not mutable
p := new Point(1, 2)       // *Point (p is immutable, so its point is too)
mut q := new Point(3, 4)   // q and its point can be modified
u32 z
if c { z = 1 } else { z = 2 }
```

Declaring a variable is a transfer from the initializer to the variable: a place used as initializer is copied or
moved (see [Copy, move and clone](../ownership/copy-move.md)).

## Unpacking

A shorthand declaration with several targets destructures a struct value into new variables, one per field, or a
[tuple](../types/tuples.md) into one variable per element (*since 0.0.9*; everything below holds for the elements
of a tuple as for the fields of a struct, which are all visible).

```text
unpacking     = unpack_target "," unpack_target { "," unpack_target } ":=" expression ;
unpack_target = [ modifier ] identifier | "_" | ".." ;
```

- The initializer must have a struct type `S` (or a tuple type). Its value is transferred into the statement: a place of a move type
  is moved out as a whole (it is moved-out afterwards); a place of a copy type is copied.
- The fields are matched to the targets in declaration order. An identifier declares a new variable of the field's
  type, initialized with the field's value; a modifier applies to that target only. `_` ignores one field. `..`
  ignores all fields not matched by the other targets; it may appear at most once, at any position.
- Without `..`, the number of targets must equal the number of fields of `S`.
- Ignored fields are destroyed at the end of the statement, in declaration order. They are subject to the usual
  rules on destruction; a field whose type cannot be destroyed implicitly here (a linear type, see
  [Destructors](../ownership/lifecycle.md#destructors)) cannot be ignored.
- Unpacking takes the value apart **as a whole**: the value is consumed, and its destructor — written or provided,
  implicit or explicit — does **not** run (*since 0.0.6*; until 0.0.5 a struct with a written destructor could not
  be unpacked). Each bound field is a value of its own with its own obligations: a linear field must be consumed, an
  affine one is destroyed at the end of its variable's scope. The code that unpacks the value is responsible for
  all of its fields; this is the way to take apart a value whose destructor forbids moving single fields out (see
  [Partially moved objects](../hbc/destruction.md#partially-moved-objects)).
- Every field of `S` must be visible where it is unpacked (`pub`, or unpacking in the module declaring `S`), since
  unpacking skips the destructor; elsewhere the type's own functions take its values apart:

  ```text
  error: `Ticket` cannot be unpacked here: its field `id` is private
  note: unpacking takes every field out of the value and skips its destructor, which only the module declaring
        `Ticket` may do
  ```
- Patterns cannot be nested: each target is a single name (unpack the bound part in a further statement).
- *Since 0.0.7 (D145).* If the initializer is a link `&S` or `&mut S` (`&p`, `&mut p`, `&*owner`, a link variable),
  the targets are bound to **links to the fields**: `x, y := &p` gives `x: &T` and `y: &U`, `&mut` links through a
  `&mut` link (which needs a mutable place, as for any `&mut`). Nothing is moved and no destructor is involved:
  these are ordinary links, exactly like `&p.x`, and the [lifetime rules](../hbc/lifetime.md) apply to them (a link
  used after the unpacked value is destroyed is an error or a check). `_` and `..` skip fields; the fields must be
  visible, as for unpacking a value.

  ```oof
  mut q := Point(5, 6)
  a, _ := &mut q          // a: &mut i32
  *a = 9                  // q is Point(9, 6)
  l := Line(Point(1, 2), Point(3, 4))
  first, .. := &l         // first: &Point
  fx, fy := first         // fx, fy: &i32
  ```

```oof
@copy
struct Point(i32 x, i32 y)
@copy
struct Vec3(f32 x, f32 y, f32 z)

p := Point(23, 54)
x, y := p                       // x = 23, y = 54
a, _, c := Vec3(1, 2, 3)        // a = 1, c = 3
.., mut last := Vec3(4, 5, 6)
first, .., z := v               // v is moved-out afterwards if Vec3 is not a copy type
a, b := Vec3(1, 2, 3)           // error: 2 targets for 3 fields
```
