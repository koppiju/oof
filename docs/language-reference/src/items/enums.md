# Enums

An enum is a nominal type whose values are one of a fixed set of named *variants*.

```text
enum_decl     = { attribute } [ "pub" ] "enum" identifier [ generic_params ]
                "(" variant { "," variant } [ "," ] ")" ;
variant       = identifier [ "=" const_expr ]                       // unit variant
              | identifier "(" type { "," type } [ "," ] ")"         // tuple variant
              | identifier "(" field { "," field } [ "," ] ")" ;     // record variant
```

The variants are listed in parentheses, like the fields of a [struct](structs.md) (*since 0.0.5*; before, they were
written in braces: `enum Color { Red, Green }`, which is now an error with the fix-it `enum Color(Red, Green)`).

An enum whose variants are all unit variants is a *C-like enum*. Enums with tuple or record variants are
*sum types*. They are described [below](#sum-types).

Like a struct, an enum is a copy type only if it is declared `@copy enum` (*since 0.0.5*; before, an enum was a copy
type if all its payloads were). Every other enum is a move type with a destructor: affine by default and linear if
declared `@linear enum` (*since 0.0.7*; before, linear by default and affine if declared `@affine`), with the same
rules as for [structs](structs.md#choosing-the-kind):

| | `@copy enum` | `enum` | `@linear enum` |
|---|---|---|---|
| transfer | copied | moved | moved |
| payload types | copy types only | affine types (others need a written destructor) | any type except `u0` |
| destructor | not allowed | implicit and public (provided or written) | explicit and private (provided), or written |
| going out of scope | allowed | allowed everywhere | an error: the value must be consumed |
| type parameters | implicitly bounded by `Copy` | implicitly bounded by `Affine` (without a written destructor) | no implicit bound |

The rule is uniform: also an enum without payloads is moved unless it is declared `@copy`.

```oof
@copy
enum Color(Red, Green, Blue)              // plain data: copied
enum Tree(Leaf, Node(*Tree, *Tree))            // affine: destroyed where it goes out of scope
@linear
enum Request(Pending, Answered(i32))    // linear: every request must be consumed, e.g. `Request::drop(r)`
```

## C-like enums

```oof
@copy
enum Color(Red, Green, Blue)

@copy
pub enum HttpStatus(
    Ok = 200,
    NotFound = 404,
    Teapot = 418,
)
```

### Rules

1. An enum needs at least one variant. Variant names are unique within the enum.
2. A variant is named through its enum: `Color::Red`. The variant has the enum's type and visibility. Where the
   enum is known, the enum may be left out (see [Variants without their enum](#variants-without-their-enum)).
3. Each variant has an integer *discriminant*. A variant with `= c` has the value of the constant expression `c`
   (see [Global variables](globals.md#constant-expressions)), which must be an integer. Any other variant has the
   discriminant of the previous variant plus one, and the first variant defaults to `0`. Two variants with the same
   discriminant are a compile error.
4. A C-like enum is represented as the first type of `u8`, `u16`, `u32`, `u64` that can hold all discriminants.
   If a discriminant is negative, it is the first type of `i8`, `i16`, `i32`, `i64` that can hold them all.
5. A C-like enum declared `@copy` is a copy type and cannot have a destructor. Without `@copy` it is a move type like
   any other enum.
6. Values of the same enum type can be compared with `==` and `!=`. Other operators are not defined.
7. `e as I` converts to any integer type `I` and yields the discriminant (truncated or extended like an integer
   conversion). There is no conversion from integers to enums. A function that maps integers to variants with
   `match` can be written instead.

8. *Since 0.0.9-preview (D228).* A C-like enum that is not generic implements [`Fmt`](../expr/format.md) without
   `@impl(Fmt)`: `{c}` writes the variant, `Green`, and the alternate form `{c:#}` qualifies it, `Color::Green`.
   `@impl(Fmt)` on such an enum is redundant (a warning with a fix that removes it); an `impl Fmt for Color`
   written by hand is used instead of the provided one.

```oof
c := Color::Green
io::println(f"{c} {c:#}")       // Green Color::Green
n := c as u8                    // 1
s := HttpStatus::Teapot as u16
d := 2 as Color                 // error: no conversion from integer to `Color`
```

Enums are inspected with [`match`](../expr/match.md), which must cover every variant or contain a wildcard arm:

```oof
[]char name(Color c) {
    match c {
        Color::Red   => "red",
        Color::Green => "green",
        Color::Blue  => "blue",
    }
}
```

Enums can have inherent impls and implement traits like structs (see [Traits](traits.md)).

### Variant ids

*Since 0.0.9-preview (D228).* Besides its discriminant, every variant of a C-like enum that is not generic has a
*variant id*: a number that is unique in the whole program. The ids of one enum are consecutive, in declaration
order; 0 is no variant. A value of the enum itself is stored as its discriminant. A value of an [enum set](#enum-sets) and the error of a failed call
are stored as variant ids, so the variants of different enums never collide in one value. Variant ids are not
visible to programs (`as` yields the discriminant) and may change whenever the program changes.

## Enum sets

*Since 0.0.9-preview (D228).* An *enum set type* is a set of variants, combined from C-like enums that are not
generic with the set operators `|` (union) and `&` (intersection):

```text
set_type = intersection { "|" intersection } ;
intersection = unary_type { "&" unary_type } ;      // unary_type: a type without set operators at its top level
```

```oof
@copy
enum ParseErr(Empty, BadDigit)
@copy
enum RangeErr(TooBig)

u32 parse([]char s) !ParseErr | RangeErr { .. }      // fails with a variant of either enum
ParseErr | RangeErr e = RangeErr::TooBig             // implicit: RangeErr ⊆ ParseErr | RangeErr
RangeErr r = e                                       // error: ParseErr | RangeErr is not a subset of RangeErr
```

1. The operands are C-like enums that are not generic and other set types. Every variant belongs to
   exactly one enum and is identified by its enum and its name, never by its name alone. A set denotes the variants
   of its operands; `A | B` contains the variants of both, `A & B` those of both `A` and `B`.
2. Sets are compared by their contents: `|` and `&` are commutative, associative and idempotent, `A | A` is `A`
   itself, and `(A | B) & (B | C)` is `B`. A set of the variants of one enum is that enum.
3. `&` binds tighter than `|`; parentheses group. The operands are unary types: `?A | B` is `(?A) | B`, which is an
   error since `?A` is no enum. After `as`, a set type is written in parentheses (`x as (A | B)`), since `x as u8 |
   y` is an arithmetic expression.
4. An intersection without variants (`A & B` of two different enums) is a compile error where it is written: the
   type would have no values. A generic enum cannot be an operand, nor can a type parameter or (for now) a linear
   enum. An enum whose variants carry payloads can be an operand: see rule 11.
5. A value of a set type `S` converts implicitly to a set type `S'` if every variant of `S` is one of `S'`
   (`S ⊆ S'`): from an enum to a set containing it, and from a set to a superset. There is no implicit narrowing;
   a value is narrowed with `match`. Containers do not convert: `[A]` is not a `[A | B]`.
6. Values of any two set types (enums included) can be compared with `==` and `!=`; variants are equal only if they
   are the same variant of the same enum.
7. A `match` on a value of a set type has arms whose patterns name variants through their enums (`ParseErr::Empty`)
   or through a named set that contains them (`NumErr::TooBig`, for `use ParseErr | RangeErr as NumErr`). The arms
   must cover every variant of the set, or end with `_`.
8. Two enums of a set may declare variants of the same name: both are members, and the name is ambiguous through
   the set. `NumErr::X` or `oof::X` is then an error listing the variants, which are written through their enums.
9. Every set type implements [`Fmt`](../expr/format.md): `{e}` writes the variant (`TooBig`), `{e:#}` the variant
   qualified by its enum (`RangeErr::TooBig`), padded like a string.
10. A set of enums without payloads is a copy type. Its values are stored as [variant ids](#variant-ids): converting
    an enum to a set turns its discriminant into the variant id, converting a set to a superset changes nothing.
11. A set with an enum with payloads among its operands *holds values* (*since 0.0.9-preview*): a value is a value
    of one of its enums, with its payload. `match` binds the payloads (`ParseErr::Unexpected(c, at) => ..`), `{e}`
    writes the held value by its enum's `Fmt` (if every enum of the set implements it), and the set is a copy type
    if all its enums are. Such a set does not support `==`. A set of variant ids converts to a set that holds values
    (*since 0.0.20, preview*; before, it did not). It is laid out like an enum with one variant per operand enum.
    [Error unions](../errors.md#error-unions) (*since 0.0.20, preview*) add members that are no enums.

```oof
enum ParseErr(Unexpected(char c, Pos at), End)
@copy
enum IoErr(Closed)
char read(u32 i) !ParseErr | IoErr {
    if i == 9 { oof::Closed }
    next(i)!                                // ParseErr → ParseErr | IoErr
}

match e {                                   // e: ParseErr | IoErr
    ParseErr::Unexpected(c, at) => ..,
    ParseErr::End => ..,
    IoErr::Closed => ..,
}
```

The main use of sets is the [error type](../errors.md) of functions: `T f() !A | B` fails with a variant of `A` or
of `B`, and forwarding a callee's errors needs the callee's error type to be a subset. `A & B` names the errors that
two sets have in common, for example the error type of code that works with either of two subsystems.

## Union enums

*Since 0.0.9-preview (D234).* A *union enum* declares a new enum whose variants are those of other enums, its
*members*:

```text
union_enum_decl = [ "pub" ] "enum" identifier "=" path { "|" path } ;     // each path names an enum
```

```oof
@copy
enum ParseErr(Empty, BadDigit)
@copy
enum RangeErr(TooBig, TooSmall)
pub enum NumErr = ParseErr | RangeErr

u32 parse([]char s) !NumErr {
    if s.len == 0 { oof::Empty }                     // a variant of `NumErr`
    v := digit(s[0])!                                // forwards a `ParseErr` as a `NumErr`
    ..
}

match e {                                            // e: NumErr
    Empty | BadDigit => "not a number",
    TooBig => "too big",
    NumErr::TooSmall => "too small",
}
```

1. The members are enums that are not generic (generic members are not supported yet) and other union enums, whose
   members are taken over (`enum AppErr = NumErr | Late` has the variants of `ParseErr`, `RangeErr` and `Late`).
   A union enum cannot be its own member, not even through others.
2. The variants of a union enum are those of its members, with their payloads. They are named like the variants of
   an enum: `NumErr::TooBig`, bare `TooBig` in patterns and where a `NumErr` is expected, `oof::TooBig` in a function
   that fails with `NumErr`. They remain the variants of their members: `NumErr::TooBig` and `RangeErr::TooBig` are
   the same variant, the definition of `NumErr::TooBig` is the declaration in `RangeErr`, and patterns may name the
   variant through either enum.
3. Two members may declare variants of the same name. Such a name is ambiguous through the union enum: it is written
   through its member (`FsErr::NotFound`, `oof::FsErr::NotFound`, `FsErr::NotFound =>` in patterns), and the bare
   name, `X::NotFound` or `oof::NotFound` is an error that lists the qualified forms and labels the declarations.
   Names that only one member declares stay bare.

   ```oof
   pub enum IoErr = FsErr | NetErr | ConsoleErr | EndErr      // std.io; all but EndErr declare `Interrupted`

   match e {                                                   // e: IoErr
       UnexpectedEnd => ..,                                    // unique: bare
       FsErr::Interrupted | NetErr::Interrupted => ..,         // shared: through the member
       _ => ..,
   }
   ```
4. A union enum is a type of its own (nominal): `enum A2 = ParseErr | RangeErr` is a different type than `NumErr`,
   and both differ from the enum set `ParseErr | RangeErr`.
5. A value of a member converts implicitly to the union enum, wherever a value of the union enum is expected:
   declarations, arguments, returned values, `oof e`, forwarding with `!`, function pointers (`fn u32 () !ParseErr`
   → `fn u32 () !NumErr`), stored results (`Result[T, ParseErr]` → `Result[T, NumErr]`, for members without
   payloads) and the variants of enum sets of members. A union enum converts implicitly to the union enums it is a
   member of and to enum sets that contain all its variants, *never* back to a member: a value of a member is
   obtained with `match`.
6. A union enum has what all its members have: it is a copy type if all members are, it implements `Fmt` if every
   member does (`{e}` writes the variant as for a C-like enum, `Empty`; `{e:#}` qualifies it by the member that
   declares it, `ParseErr::Empty`), and supports `==` if no member has payloads. Attributes and inherent impls are
   not allowed on a union enum (yet); write functions that take it.
7. A `match` on a union enum must cover every variant of every member, or end with `_`.

**Representation.** A union enum is represented like the enum set of its members. Without payloads, a value is the
[variant id](#variant-ids) of its variant, which is the variant id of the member's variant: converting from a
union enum to one it is a member of, or to an enum set, costs nothing, and forwarding a member's error with `!` or
converting a stored `Result[T, ParseErr]` keeps the error word as it is. Converting a value of a member turns its
discriminant into the variant id, one addition. With a member that has payloads, the union enum is laid out like
an enum with one variant per member enum, and a value of a member is wrapped in its variant.

**Named enum sets.** An alias of a union of enums, `use A | B as U`, is deprecated (*since 0.0.9-preview*): it is a
warning with the fix `enum U = A | B`. The union enum has a name of its own in messages, and its variants can be
named without their enums where the name is unique. It is a new type, though: a value of a member converts into it,
and it converts into enum sets with all its variants, but it never converts into a member, and two union enums with
the same members are different types, whereas two aliases of the same set are the same type.

## Sum types

A variant can carry a *payload*. A tuple variant has unnamed fields, which are accessed by position in patterns.
A record variant has named fields:

```oof
@copy
enum Shape(
    Circle(f32),
    Rect(f32 w, f32 h),
    Empty,
)
```

### Rules

1. Field names are unique within a record variant. Payload types must not be `u0`. An enum must not contain itself
   inline (as for [structs](structs.md#rules)): `enum List(Cons(u32, ?*List), Nil)` is valid,
   `enum Bad(A(Bad))` is not.
2. Discriminants (`= c`) are allowed only on C-like enums. The representation of a sum type (a tag plus storage
   for the largest payload) is unspecified, and a sum type cannot be converted with `as`.
3. Record-variant fields have the visibility of the enum. `pub` on them is not allowed.
4. Every payload type of a `@copy enum` must be a copy type. A sum type without `@copy` is a move type, whatever its
   payloads.
5. A sum type without `@copy` has a destructor (`u0 drop(Self self)` in an inherent impl, or the provided one), like a
   struct. Destroying a value runs an `@implicit` destructor, then destroys the payload of the variant the value
   holds (and only that one).
6. Values of a sum type cannot be compared with `==` unless the enum implements `Eq`; they are inspected with
   `match`.
7. *Since 0.0.7 (D143).* `@impl(Clone, Fmt, Eq)` asks the compiler to implement these traits from the payload
   fields of all variants, as for structs ([Compiler-implemented traits](traits.md#compiler-implemented-traits)):
   `Clone` clones the payload of the value's variant (no field may hold a link), `Fmt` writes `Circle(1.5)`,
   `Rect(w: 2, h: 3.5)` or `Point`, and `Eq` compares the variants, then the payload fields. *Since 0.0.16*
   `@impl(Ord)` orders the values by the position of their variant in the declaration, then by the payload fields
   (lexicographically). A generic enum
   implements a trait for the instances whose payload types implement it:

   ```oof
   @impl(Fmt, Eq)
   enum Option[T](Some(T value), Nothing)

   io::println(f"{Option::Some(5)}")             // Some(value: 5)
   u1 same = Option::Some(1) == Option::Some(1)   // true
   ```

   *Since 0.0.7 (D154)*, the alternate form `{v:#}` qualifies the variant by the enum that declares it (without type
   arguments) and carries over to the payload: `{Option::Some(Color::Red):#}` writes `Option::Some(Color::Red)`
   ([format specifications](../expr/format.md#format-specifications)).

### Construction

Tuple variants are constructed like a function call. Record variants are constructed like a struct
constructor, with positional or named arguments:

```oof
a := Shape::Circle(1.5)
b := Shape::Rect(w: 2.0, h: 3.0)
c := Shape::Rect(2.0, 3.0)               // fields in declaration order
d := Shape::Empty
```

Variant constructors are public whenever the enum is (unlike the field-wise constructor of a struct, which is public
only if all its fields are `pub`).
Values of an enum whose variants must be protected should be wrapped in a struct with private fields.

### Constructors

*Preview.* An enum can declare constructors like a [struct](structs.md#user-defined-constructors): associated
functions `Self init(..)` in an inherent `impl` of the enum. The body returns a variant (`Self::V(..)`, `E::V(..)`
or a bare variant name). A call `E(args)` (and `new E(args)`) chooses among the visible `init` constructors by the
usual [overload resolution](../expr/calls.md#overload-resolution):

```oof
@copy
enum Level(Low, Mid(u8 v), High(u8 v))

impl Level {
    pub Self init(u8 v) {
        if v < 10 { Self::Low } else if v < 100 { Self::Mid(v) } else { Self::High(v) }
    }
    pub Self init(u1 high) { if high { Self::High(255) } else { Self::Low } }
}

a := Level(42)         // Level::Mid(42), by init(u8)
b := Level(true)       // Level::High(255), by init(u1)
c := Level::Low        // variants are still constructed by their path
```

1. An enum has no field-wise constructor: `E(..)` calls one of its `init` constructors, and an enum without one
   cannot be called (`Shape(1.0)` is an error that suggests a variant). Variants are constructed as before,
   `E::V(..)`.
2. Inside the impls of the enum, `Self(..)` also calls an `init` (there is no field-wise constructor it could
   denote), with the type arguments of `Self` for a generic enum. A call that would choose the constructor it is
   written in is warned about.
3. The rules of struct constructors apply otherwise: one overload set with one visibility, an error clause makes
   `E(..)` fallible, `E::init` cannot be named, a generic enum infers its type arguments from the arguments or the
   expected type, and an `ext` type of the enum has its constructors.
4. A constructor with one parameter can be `@implicit` ([Implicit
   constructors](../types/conversions.md#implicit-constructors)). This makes an enum with one variant per error
   type the error type that collects them: `!` converts a forwarded error into it
   ([Error types](../errors.md#error-types)).

```oof
@copy
pub enum AppErr(Fs(FsErr e), Parse(ParseErr e))

impl AppErr {
    @implicit pub Self init(FsErr e) { Self::Fs(e) }
    @implicit pub Self init(ParseErr e) { Self::Parse(e) }
}

AppErr a = FsErr::NotFound     // AppErr::Fs(FsErr::NotFound)
```

### Variants without their enum

*Since 0.0.7.* Where a value of an enum is expected, a variant may be named without its enum: in a returned
value, a typed declaration, an assignment, an argument, a constructor field or an array element whose type is the
enum (or an optional of it). The type arguments of a generic enum come from the expected type. In patterns, the
variants of the matched enum are named this way too (see [Patterns](../expr/match.md#patterns)).

```oof
enum Checked[T, E](OK(T v), ERR(E e))

Checked[u32, u8] check(u32 x) {
    if x > 10 { OK(x) } else { ERR(0) }      // Checked::OK, Checked::ERR
}

Checked[u32, u8] r = OK(5)
take(ERR(1))                                 // u0 take(Checked[u32, u8] r)
x := OK(5)                                   // error: cannot tell which enum `OK` belongs to
```

A bare name means the variant only if no other item of that name is in scope (a local variable always wins). If
an item of that name is in scope as well, the name is ambiguous, a compile error that offers to write
`Enum::Variant` instead. Without an expected enum (`x := OK(5)`), a variant name is a compile error that offers to
qualify it with each enum in scope that has such a variant.

### Inspection

The payload is accessed only through [pattern matching](../expr/match.md). A variant pattern lists one
sub-pattern per payload field, positionally, also for record variants:

```oof
f32 area(&Shape s) {
    match *s {
        Shape::Circle(r)        => 3.14159 * r * r,
        Shape::Rect(w, h)       => w * h,
        Shape::Empty            => 0.0,
    }
}
```

Binding a payload field copies it if its type is a copy type. If it is a move type, binding moves it out of the
scrutinee, which is then *consumed*: it becomes moved-out as a whole, and the payload fields of the matched variant
that no binding moves out are destroyed when the bindings are established. (An optional payload field is an
exception: binding it takes its value and leaves `none`, like any optional place, and the enum stays intact.)
Through a link, move-type payloads cannot be moved: an owner payload is bound as a link to its target, and other
move-type payloads cannot be bound. The full rules are in [Pattern matching](../expr/match.md#bindings).

```oof
struct Res(i32 id)
enum Item(Pair(Res, Res), Boxed(*Res), Nothing)

i32 first(Item it) {
    match it {
        Item::Pair(a, _) => a.id,       // `it` is consumed; the second `Res` is destroyed when `a` is bound
        Item::Boxed(b) => b.id,         // `b` owns the object now
        Item::Nothing => 0,
    }
}

i32 peek(&Item it) {
    match *it {
        Item::Boxed(b) => b.id,         // `b: &Res`, nothing is moved
        Item::Pair(a, _) => 0,          // error: `a` would move a `Res` out through the link
        Item::Nothing => 0,
    }
}
```

Variant patterns nest. A variant pattern matching an owner (or a link) to an enum matches the enum it points to, so
recursive types can be matched several levels deep:

```oof
enum Expr(Num(i64), Add(*Expr, *Expr), Neg(*Expr))

i64 eval(&Expr e) {
    match *e {
        Expr::Num(n) => n,
        Expr::Add(Expr::Num(0), b) => eval(b),     // the first operand is the number 0
        Expr::Add(a, b) => eval(a) + eval(b),      // `a`, `b: &Expr`
        Expr::Neg(a) => -eval(a),
    }
}
```

Moving a payload out of an enum that is itself nested in a payload (behind an owner, as `Expr::Num(..)` in
`Expr::Add(Expr::Num(..), _)` matched by value) is an error: the nested enum would be left moved-out inside a value
whose state the compiler does not track. Bind the outer payload first and match it on its own.

A link must never point into the payload of an enum stored inline, because assigning another variant to the enum
would overwrite the payload (D33, see [Address stability](../hbc/address-stability.md)). Patterns therefore never
bind links to payload fields, and `&` cannot be applied to a payload: payloads are not places of the language, they
are reached only by patterns. To link to a payload, store it behind an owner (`Circle(*Disk)`) and link to the owner's target. See
[Links and views](../hbc/links-views.md).

```oof
mut s := Shape::Circle(1.0)
match s {
    Shape::Circle(r) => { &f32 l = &r },    // ok: r is a local copy
    _ => {},
}
```

### Implementation notes

- A sum type is represented as a tag (the variant index, in the smallest unsigned integer type that holds it) and
  a union of the payloads; the representation is not part of the language.
- Links stored in payloads are counted like other stored links. Copying a value of a copy sum type retains the
  links of the variant it holds (the compiler cannot name them statically, so the retain covers the whole value and
  the generated code inspects the tag).
- Owners stored in payloads have ownership parents like owners stored in fields; the
  [ownership checks](../hbc/ownership-forest.md) treat a sum type by the payload types of all its variants.
- Consuming an enum that is the target of an owner (`match *e` moving a payload out) currently leaks the
  allocation of the target (the payload itself is moved or destroyed correctly).
