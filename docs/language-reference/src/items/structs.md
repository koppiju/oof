# Structs

A struct is a nominal product type: a named sequence of named fields. A struct is always a
[copy type](../ownership/copy-move.md): assigning or passing a struct value duplicates it, and the original stays
usable. For types that own memory or other resources and are therefore moved, oof has [classes](classes.md), which
have the same field list syntax.

```text
struct_decl  = "struct" identifier [ generic_params ]
               "(" [ field { "," field } [ "," ] ] ")" ;
field        = [ "pub" ] type identifier ;
```

Struct declarations can be preceded by the attribute `@impl`.
`generic_params` are described in [Generics](../types/generics.md). The fields are listed in parentheses, like the
parameters of the field-wise constructor `Point(1, 2)` that creates a value (see
[Construction](../ownership/lifecycle.md#construction)); there is one syntax for every product type, also for
[record variants](enums.md#sum-types) of enums.

```oof
struct Point(u32 x, u32 y)

pub struct Span(
    pub []char text,        // a link: links are copy types
    pub u32     line,
    ?&Span      parent,      // private field
)

struct Marker()              // a struct without fields
```

## Rules

1. Field names are unique within a struct.
2. A field type must not be `u0`.
3. A struct must not contain itself, directly or through other structs, enums, optionals, or arrays stored
   inline. Containment through a link is allowed, because a link stores only a pointer:

   ```oof
   struct Bad(u32 v, ?Bad next)     // error: `Bad` contains itself (infinite size)
   struct Item(u32 v, ?&Item next)   // ok
   ```

4. Fields are private unless marked `pub`. See [Visibility](visibility.md).
5. Every field type must be a copy type: a primitive type, a link (`&T`, `&mut T`, `[]T`), a raw pointer, a
   function type, an error set, another struct, a copy enum (see [Enums](enums.md#sum-types)), or an array or optional of copy
   types. Owners (`*T`, `[T]`), classes, promises, `smu` values and enums that are not copy types are not allowed.
   Such a type is declared as a [class](classes.md) instead:

   ```oof
   struct Holder(*u32 p)    // error: field `p` of the struct `Holder` has type `*u32`, which is not a copy type
   class Holder(*u32 p)     // ok
   ```

6. A struct cannot have a [destructor](../ownership/lifecycle.md#destructors): it is duplicated bit by bit, so
   there is no single value whose end a destructor could mark.
7. The type parameters of a generic struct are implicitly bounded by `Copy`, so every instance is a copy type
   (see [Generics](../types/generics.md#generic-structs)).
8. A struct without fields has size 0. Its single value is written `Marker()`.

Because of rules 5–7 a struct implements the intrinsic traits [`Copy`](traits.md#copy) and
[`Clone`](traits.md#clone) without any declaration.

## Layout

The fields of a struct are stored in declaration order. Each field is placed at the lowest offset that is a
multiple of its alignment and does not overlap earlier fields. The size of the struct is rounded up to a multiple
of its alignment, which is the largest alignment of its fields (1 for a struct without fields). This is the layout
of the equivalent C struct. Structs can be shared with C code through raw pointers. Passing them by value to
[extern](extern.md) functions is not supported yet.

## Field access

`e.f` denotes field `f` of the struct or class value `e`. If `e` is a link (`&T`, `&mut T`) or an owner (`*T`)
to a struct or class, it is dereferenced automatically, repeatedly if necessary. `e.f` is a *place*:

- it can be read (copying a copy-type field, or moving a move-type field out of a tracked place, see
  [Copy, move and clone](../ownership/copy-move.md#transfers)),
- it can be assigned if `e` is a mutable place,
- it can be linked to (`&e.f`, `&mut e.f`).

A place is *mutable* if it is a variable declared `mut`, a field or element of a mutable place, the target of a
`&mut` link, or the target of an owner stored in a mutable place.

```oof
mut p := Point(1, 2)
p.x = 5
&mut u32 rx = &mut p.x

q := Point(3, 4)
q.x = 0       // error: `q` is not mutable
```

## Constructors

### The field-wise constructor

Every struct and every class `T` has a synthesized *field-wise constructor* with one parameter per field, in declaration order. Each
parameter has the field's type and name. It is called like a function named `T`, with positional or named
arguments (see [Calls](../expr/calls.md)):

```oof
a := Point(1, 2)
b := Point(y: 2, x: 1)           // same value
mut c := new Point(1, 2)         // *Point, constructed in a new heap allocation
```

The field-wise constructor can be called inside the declaring module, and in other modules only if the type and all
its fields are `pub` (see [Visibility](visibility.md#construction)).

### User-defined constructors

*Since 0.0.2.* A struct or class can declare further constructors: associated functions named `init` in an inherent
`impl` of the type, returning `Self`, with any visibility and optionally an error set clause:

```text
init_decl = { attribute } [ "pub" ] "Self" "init" "(" [ params ] ")" [ error_clause ] block ;
```

```oof
struct Point(i32 x, i32 y)

impl Point {
    pub Self init(i32 xy) { Self(xy, xy) }                 // a point on the diagonal
    pub Self init(bool unit) { if unit { Self(1, 1) } else { Self(0, 0) } }
}

d := Point(7)          // calls init(i32)
e := Point(true)       // calls init(bool)
f := Point(1, 2)       // the field-wise constructor
```

1. A constructor is an ordinary associated function that returns the new value. Inside it, the value is built with
   the field-wise constructor, written `Self(..)`, which is always accessible in the type's module.
   Nothing exists before `init` returns, so there is no partially initialized value and no rule about using `this`
   during construction.
2. A call `T(args)` (and `new T(args)`) chooses among the `init` constructors visible at the call and the
   field-wise constructor, if it is accessible there, with the normal
   [overload resolution](../expr/calls.md#overload-resolution). Named arguments select by parameter name, so
   `Point(xy: 7)` and `Point(x: 1, y: 2)` are never ambiguous. `Self(..)` in an impl of `T` always denotes the
   field-wise constructor: a constructor cannot call itself by accident, and `Self(..)` is never ambiguous with an
   `init`.
3. All `init` constructors of a type form one overload set: they must differ in their parameter types and have the
   same visibility ([Overloading](functions.md#overloading)).
4. An `init` whose parameter types are the field types, in order, is a compile error: it would be ambiguous with
   the field-wise constructor (and could recurse into it). The field-wise constructor cannot be replaced; a type
   that must validate its fields makes them private and offers an `init` with different parameters.
5. A constructor with an error set clause (`Self init(..) !E`) is fallible. Like every call of a fallible function,
   `T(args)` must then be handled with `!`, `!!` or `catch` (see [Error handling](../errors.md)). Since nothing has
   been constructed when it fails, failure needs no cleanup beyond the values `init` itself created.
6. `init` is only reachable through its type. `T::init(..)`, the function value `T::init`, and the method call
   `p.init(..)` are compile errors.
7. `new T(args)` with an `init` evaluates the call and moves its result into the new allocation (see
   [Construction](../ownership/lifecycle.md#construction)).

```oof
errset AmountErr { NEGATIVE_CENTS }

pub class Account(i64 cents)            // private field: only `init` builds an account elsewhere

impl Account {
    pub Self init(i64 euros, i64 cents) !AmountErr {
        if cents < 0 { oof::NEGATIVE_CENTS }
        Self(euros * 100 + cents)
    }
}

a := Account(3, 50)!!                   // 350
b := new Account(1, -1) catch { Account(0, 0)!! }   // handles the call, then allocates
```

### Implicit constructors

*Planned.* A constructor with exactly one parameter will be markable `@implicit`. It then also defines an implicit
conversion from the parameter type to the struct type (see [Conversions](../types/conversions.md)):

```oof
struct Celsius(f32 degrees)
impl Celsius {
    @implicit
    Self init(f64 c) { Self(f32(c)) }
}

Celsius t = 36.6      // calls init(f64)
```

`@implicit` conversions are applied at most once per expression and are never chained. The compiler reports
`@implicit` on a constructor as not supported yet.

## Attributes

### `@impl`

`@impl(Trait, ...)` asks the compiler to implement traits for the type (see
[Traits](traits.md#compiler-implemented-traits)). A struct implements `Copy` and `Clone` already, so
`@impl(Copy)` and `@impl(Clone)` on a struct are redundant, and the compiler warns. `@impl` matters for
[classes](classes.md#impl).

## Methods and destructors

Methods, associated functions, and implementations of traits are declared in `impl` blocks. See
[Traits and implementations](traits.md). A struct cannot have a destructor (rule 6); a [class](classes.md) can.
