# Enums

An enum is a type with a fixed list of possible values, its *variants*. A value is always exactly one of them:

```oof
use std.io

@copy
enum Shape(
    Circle(f64 radius),
    Rect(f64 w, f64 h),
    Empty,
)

f64 area(Shape s) {
    match s {
        Circle(r)  => 3.0 * r * r,
        Rect(w, h) => w * h,
        Empty      => 0.0,
    }
}

u8 main() {
    shapes := [Shape::Circle(1.0), Shape::Rect(2.0, 3.5), Shape::Empty]
    for s in shapes { io::println(f"{area(s)}") }
    0
}
```

```text
3
7
0
```

A variant can carry values, its *payload*, such as the radius of a circle. [`match`](../expr/match.md) finds out which
variant a value is and gives access to the payload. It must handle every variant, so a new variant cannot be forgotten
anywhere.

```ebnf
enum_decl = { attribute } [ "pub" ] "enum" identifier [ generic_params ]
            "(" variant { "," variant } [ "," ] ")" ;
variant   = identifier [ "=" const_expr ]                       (* without payload *)
          | identifier "(" type { "," type } [ "," ] ")"         (* payload without names *)
          | identifier "(" field { "," field } [ "," ] ")" ;     (* payload with names *)
```

An enum whose variants all have no payload is called a *C-like enum*. All others are *sum types*.

## Copied, moved or linear

An enum is copied when it is passed on if all its payloads can be copied and it has no destructor, so an enum without
payloads is copied. `@copy` makes sure that it stays so, and `@affine` makes it move. As for
[structs](structs.md#choosing-the-kind), there are three kinds:

| | `@copy enum` | `@affine enum` | `@linear enum` |
|---|---|---|---|
| passing a value on | copies it | moves it | moves it |
| going out of scope | nothing happens | the value is destroyed | is an error: the value must be used up |
| what payloads can be | copy types only | everything that may be destroyed implicitly | everything |

```oof
@copy
enum Color(Red, Green, Blue)                     // plain data

enum Tree(Leaf, Node(*Tree, *Tree))              // owns its subtrees: affine without an attribute

@linear
// must be used up, for example by `Request::drop(r)`
enum Request(Pending, Answered(i32))
```

Destroying a value destroys the payload of the variant that it has. An enum can have a
[destructor](../ownership/lifecycle.md#destructors), like a struct.

## C-like enums

```oof
use std.io

@copy
enum Color(Red, Green, Blue)

@copy
pub enum HttpStatus(
    Ok = 200,
    NotFound = 404,
    Teapot = 418,
)

u8 main() {
    c := Color::Green
    status := HttpStatus::Teapot
    io::println(f"{c} {c:#} {c as u8} {status as u16} {c == Color::Red}")
    0
}
```

```text
Green Color::Green 1 418 false
```

1. An enum has at least one variant, and the names of its variants are different.
2. Every variant has a number, its *discriminant*. It is the value given with `=`, a
   [constant expression](globals.md#constant-expressions), or else one more than that of the variant before. The first
   one is 0. Two variants cannot have the same number.
3. `c as u8` gives the number, in any integer type. There is no conversion back, because a number may belong to no
   variant; write a function with a `match` for it.
4. Values can be compared with `==` and `!=`. The other comparisons need `@impl(Ord)`.
5. In an [f-string](../expr/format.md), `{c}` writes the name of the variant, and `{c:#}` puts the name of the enum in
   front. A generic enum needs `@impl(Fmt)` for this. A handwritten `impl Fmt` takes the place of the built-in one.
6. A value takes the space of the smallest type among `u8`, `u16`, `u32` and `u64` that can hold all the numbers (or
   `i8` to `i64` if one is negative).

An enum can have functions and implement traits, like a struct (see [Traits](traits.md)).

## Sum types

1. The names of a payload are different within a variant, and no payload has the type `u0`.
2. An enum cannot contain itself directly, only through an owner or a link: `enum List(Cons(u32, *List), Nil)`.
3. Payloads are as visible as the enum. `pub` is not written on them.
4. Numbers (`= 1`) are only possible in C-like enums. A sum type cannot be converted with `as`, and how it is stored is
   not specified.
5. `==` needs `@impl(Eq)` or a handwritten `impl Eq`.

`@impl(Clone, Fmt, Eq, Ord, Hash)` implements the common traits from the payloads
([Compiler-implemented traits](traits.md#compiler-implemented-traits)):

```oof
use std.io

@impl(Fmt, Eq)
enum Maybe[T](Just(T value), Nothing)

u8 main() {
    a := Maybe::Just(5)
    io::println(f"{a} {a:#} {a == Maybe::Just(5)}")
    0
}
```

```text
Just(value: 5) Maybe::Just(value: 5) true
```

### Construction

A variant with a payload is constructed like a struct, with the values in order or by name. The named fields of a payload
can have [default values](structs.md#default-values), as in `Rect(f64 w = 1.0, f64 h = 1.0)`:

```oof
# use std.io
@impl(Fmt) @copy
enum Shape(Circle(f64), Rect(f64 w, f64 h), Empty)

# u8 main() {
a := Shape::Circle(1.5)
b := Shape::Rect(w: 2.0, h: 3.0)
c := Shape::Rect(2.0, 3.0)
d := Shape::Empty
#     io::println(f"{a} {b} {c} {d}")
#     0
# }
```

Whoever can see the enum can construct its variants. To protect values, wrap the enum in a struct with a private field.

### Variants without their enum

Where the compiler expects a value of an enum, the name of the enum can be left out: in a declaration with a type, an
assignment, an argument, a returned value, a field or element of a value, and in patterns.

```oof,error
enum Checked(Fine(u32 v), Wrong(u8 code))

Checked check(u32 x) {
    if x > 10 { Fine(x) } else { Wrong(0) }     // a `Checked` is returned
}

pub u0 examples() {
    Checked a = Fine(5)
    b := Fine(5)                          // error: which enum does `Fine` belong to?
    discard (a, b, check(3))
}
```

If something else has the same name, for example a function `Fine`, the short name is ambiguous, which is an error. A
local variable of that name is preferred over the variant.

The enum can also be [declared inside a struct](structs.md#types-declared-inside-a-struct), as the type of a field.

### Constructors

An enum can have constructors, like a [struct](structs.md#user-defined-constructors): functions named `init` that
return `Self`. They are called by the name of the enum:

```oof
use std.io

@copy @impl(Fmt)
enum Level(Low, Mid(u8 v), High(u8 v))

impl Level {
    pub Self init(u8 v) {
        if v < 10 { return Self::Low }
        if v < 100 { Self::Mid(v) } else { Self::High(v) }
    }
}

u8 main() {
    io::println(f"{Level(5)} {Level(42)}")
    0
}
```

```text
Low Mid(v: 42)
```

Without an `init`, the enum itself cannot be called; there is no field-wise constructor. All other rules are those of
structs. A constructor with one parameter may be `@implicit`. This is useful for error types, since `!` then converts
the errors of called functions ([Error types](../errors.md#error-types)):

```oof
# use std.io
enum FileErr(NotFound)
enum ParseErr(BadDigit)

@impl(Fmt)
enum AppErr(File(FileErr e), Parse(ParseErr e))

impl AppErr {
    @implicit pub Self init(FileErr e) { Self::File(e) }
    @implicit pub Self init(ParseErr e) { Self::Parse(e) }
}

# u8 main() {
AppErr a = FileErr::NotFound                    // AppErr::File(FileErr::NotFound)
#     io::println(f"{a}")
#     0
# }
```

### Inspection

`match` lists one pattern per variant, with one part per payload value. The parts stand in order, also if the payload
has names:

```oof
use std.io

enum Expr(Num(i64), Add(*Expr, *Expr), Neg(*Expr))

i64 eval(&Expr e) {
    match *e {
        Expr::Num(n) => n,
        Expr::Add(Expr::Num(0), b) => eval(b),   // the first operand is the number 0
        Expr::Add(a, b) => eval(a) + eval(b),
        Expr::Neg(a) => -eval(a),
    }
}

u8 main() {
    e := Expr::Add(new Expr::Num(3), new Expr::Neg(new Expr::Num(1)))
    io::println(f"{eval(&e)}")
    0
}
```

```text
2
```

Patterns can be nested, and they look through owners and links, as `Expr::Num(0)` does here.

What a name in a pattern stands for depends on the payload and on the matched value:

- A payload of a copy type is copied.
- If a variable is matched, a payload of any other type is moved out of it. The variable is used up then, and the parts
  of the payload that the pattern does not take are destroyed.
- If the value is reached through a link, as in `match *e`, nothing is moved: the name refers to the payload in place.

```oof
use std.io

struct Item(i32 id)
enum Box(One(Item), Two(Item, Item), Nothing)

i32 open(Box b) {
    match b {                                    // uses up `b`
        Box::One(a)    => a.id,
        Box::Two(a, _) => a.id,                  // the second item is destroyed
        Box::Nothing   => 0,
    }
}

i32 peek(&Box b) {
    match *b {                                   // only looks
        Box::One(a)    => a.id,
        Box::Two(a, c) => a.id + c.id,
        Box::Nothing   => 0,
    }
}

u8 main() {
    b := Box::Two(Item(1), Item(2))
    io::println(f"{peek(&b)} {open(b)}")
    0
}
```

```text
3 1
```

The full rules are in [Pattern matching](../expr/match.md#bindings).

A payload can be reached only by a pattern. A link to it cannot be kept, because assigning another variant to the enum
would overwrite it ([Address stability](../hbc/address-stability.md)). If you need such a link, store the value behind an
owner and link to the owner's target.

## Enum sets

A function that reads a number from a file can fail in two ways: the file is missing, or its text is no number. Its
error type is then a *set* of two enums, written with `|`:

```oof
use std.io

enum ParseErr(Empty, BadDigit)
enum RangeErr(TooBig)

u32 parse([]char s) !ParseErr | RangeErr {     // fails with a variant of either enum
    if s.len == 0 { oof::Empty }
    if s.len > 9 { oof::TooBig }
    mut n := 0u32
    for c in s {
        if c < '0' || c > '9' { oof::BadDigit }
        n = n * 10 + ((c as u8 - '0' as u8) as u32)
    }
    n
}

u8 main() {
    n := parse("12x") catch e {
        match e {
            ParseErr::Empty => io::println("nothing there"),
            ParseErr::BadDigit => io::println("not a number"),
            RangeErr::TooBig => io::println("too big"),
        }
        0
    }
    io::println(f"{n}")
    0
}
```

```text
not a number
0
```

The type `A | B` has the variants of `A` and of `B`. `A & B` has those that both have in common, which is useful if `A`
and `B` are sets themselves.

```ebnf
set_type     = intersection { "|" intersection } ;
intersection = unary_type { "&" unary_type } ;
```

1. The parts are enums, or other sets. Generic enums, linear enums and type parameters cannot be parts.
2. The order does not matter, and naming an enum twice changes nothing: `A | B` and `B | A | B` are the same type.
3. `&` binds tighter than `|`. After `as`, a set stands in parentheses: `x as (A | B)`.
4. `A & B` of two different enums would have no values and is an error.
5. A value converts implicitly to every set that has all its possible variants. The other direction needs a `match`:

   ```oof,error
   enum ParseErr(Empty, BadDigit)
   enum RangeErr(TooBig)

   pub u0 examples() {
       ParseErr | RangeErr e = RangeErr::TooBig  // fine
       RangeErr r = e                            // error: `e` could be a `ParseErr`
       discard r
   }
   ```

6. A `match` handles every variant of the set, or ends with `_`. The variants are named through their enums.
7. If two enums of a set have a variant of the same name, both are in the set. The name alone is ambiguous then; write
   it with its enum, also after `oof` (`oof::ParseErr::Empty`).
8. `{e}` writes the variant and `{e:#}` puts its enum in front, if this works for all the enums.
9. If none of the enums has payloads, the set is a copy type and its values can be compared with `==`.
10. If one of the enums has payloads, a value of the set is a value of one of its enums, with its payload. The set is a
    copy type if all its enums are, and it has no `==`.

[Error unions](../errors.md#error-unions) extend sets to error types that are no enums.

### Variant ids

This is how sets are stored; programs cannot see it. In a set without payloads, a value is stored as a number that is
unique among all variants of the program. So variants of different enums never have the same number, and widening a set
costs nothing. These numbers have nothing to do with the discriminants (`c as u8`), and they may change whenever the
program changes.

## Union enums

A set that is used often deserves a name. A *union enum* is a new enum that has the variants of other enums, its
*members*:

```oof
use std.io

enum ParseErr(Empty, BadDigit)
enum RangeErr(TooBig, TooSmall)

pub enum NumErr = ParseErr | RangeErr

u32 digit(char c) !ParseErr {
    if c < '0' || c > '9' { oof::BadDigit }
    (c as u8 - '0' as u8) as u32
}

u32 parse([]char s) !NumErr {
    if s.len == 0 { oof::Empty }
    if s.len > 1 { oof::TooBig }
    digit(s[0])!                                 // a `ParseErr` becomes a `NumErr`
}

[]char explain(NumErr e) {
    match e {
        Empty | BadDigit => "not a number",
        TooBig | NumErr::TooSmall => "out of range",
    }
}

u8 main() {
    n := parse("x") catch e { io::println(explain(e)); 0 }
    io::println(f"{n}")
    0
}
```

```text
not a number
0
```

```ebnf
union_enum_decl = [ "pub" ] "enum" identifier "=" path { "|" path } ;
```

1. The members are enums without type parameters, and other union enums. A union enum cannot be its own member.
2. The variants are the same as those of the members: `NumErr::TooBig` and `RangeErr::TooBig` are one variant.
3. If two members have a variant of the same name, it must be named through its member, such as `RangeErr::TooBig`.
4. A union enum is a type of its own. Another union enum with the same members is a different type.
5. A value of a member converts implicitly to the union enum, wherever one is expected. A union enum converts to
   others that have it as a member and to sets with all its variants. It never converts back to a member; use `match`.
6. It is a copy type if all members are, can be written with `{e}` if all members can, and has `==` if no member has
   payloads.
7. It cannot have `impl` blocks or attributes. Write functions that take it, like `explain`.

Unlike a set, a union enum appears under its own name in error messages, and its variants need no enum in front. The
conversion from a member costs at most one addition if no member has payloads.

Giving a set a name with `use A | B as Name` works as well, but the compiler warns and suggests a union enum.
