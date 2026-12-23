# Conversions

## Implicit conversions

An expression of type `S` is implicitly converted to type `T` where a value of type `T` is expected (initializer of a
declaration with explicit type, right-hand side of an assignment, function argument, return value, array element,
operand of a binary operator whose other operand determines the type). Only the following implicit conversions
exist; they are never chained.

| From | To | Note |
|---|---|---|
| untyped integer literal | any integer or floating point type | value must be representable (exactly, for floating point types) |
| untyped float literal | `f32`, `f64` | |
| `u8`/`u16`/`u32` | any wider unsigned type, any signed type that is wider | lossless widening |
| `i8`/`i16`/`i32` | any wider signed type | lossless widening |
| `u8`/`u16`/`i8`/`i16` | `f32`, `f64` | exact: `f32` holds every integer up to 2^24 |
| `u32`/`i32` | `f64` | exact: `f64` holds every integer up to 2^53 |
| `f32` | `f64` | |
| `&mut T` | `&T` | |
| `#own T` | `#mut T`, `#T` (`#T` only through a frozen place) | a copy of the address; the owning pointer is not consumed (*since 0.0.7*, see [Raw pointers](indirection.md#raw-pointers)) |
| `#mut T` | `#T` | a copy of the address (*since 0.0.9*); raw pointers never become stronger implicitly |
| `?&mut T` | `?&T` | |
| `*mut T` | `*T` | freezes the target (*since 0.0.7*; see [Frozen values](indirection.md#frozen-values)) |
| `?*mut T` | `?*T` | |
| `*T`, `*mut T` | `&T` | link to the owner's target |
| `*mut T` that is not frozen | `&mut T` | |
| `[T; N]`, `[T]` (a place or a temporary value) | `[]T` | slice of all elements, the same borrow as `&a`; a `[]mut T` needs `&mut a` (see [Whole arrays as slices](#whole-arrays-as-slices)) |
| `&[T; N]`, `&[T]` | `[]T` | slice of all elements of the linked array or buffer |
| `&[T; N]`, `&[T]`, string literals | `&[]T` | a link to the slice of all elements, stored in a temporary (*since 0.0.14*); `&e` with such an `e` links to the slice too |
| `&mut [T; N]`, `&mut [T]` | `[]mut T` (or `[]T`) | |
| string literal `&[char; N]` | `[]char` | the slice of the literal's static storage (*since 0.0.7*) |
| `[T; N]` | `[T]` | a new growable array; the elements are moved in (copied if they are copy values of a place) (*since 0.0.14*, see [Growable arrays](#growable-arrays)) |
| `&[T; N]`, `&mut [T; N]` with copy `T`, string literals | `[T]` | a new growable array with copies of the elements (*since 0.0.14*) |
| f-string | `[char]`, `[]char`, `&[char]`, `&[]char` | the formatted text in a new `[char]`, as with `.to_str()`; a slice or link borrows it from a temporary (*since 0.0.14*, see [f-strings](../expr/format.md)) |
| `?*T`, `?*mut T` | `?&T` (`?&mut T` from a `?*mut T` that is not frozen) | optional link to the owner's target |
| `T` | `?T` | wraps in `some`; a `*mut T` may freeze on the way (`?*T x = new T(..)`) |
| `none` | `?T` | |
| `P`, or a literal or collecting `for` that takes the type `P` | `T` | where `T` has a visible `@implicit` constructor `init(P p)`: calls it (*since 0.0.14*, see [Implicit constructors](#implicit-constructors)) |
| `N` | `S`, and `S` → `N` | `N` an `@implicit` [`ext`](../items/ext.md) type of `S` (*since 0.0.7*); the bits are unchanged |
| enum `A`, enum set `S` | enum set `S'` with `A ⊆ S'`, `S ⊆ S'` | [enum sets](../items/enums.md#enum-sets) (*since 0.0.9-preview*): the discriminant becomes the variant id; between sets nothing changes |
| member `A` of a union enum `X` (an enum, an enum set of members, or a union enum that is a member) | `X` | [union enums](../items/enums.md#union-enums) (*since 0.0.9-preview*, D234): like into an enum set; never back from `X` to a member |
| union enum `X` | union enum `Y` with `X` among its members, enum set `S` with all variants of `X` | nothing changes at run time |

Owner mutability converts only at the top of a type. Inside other types the owner types must match exactly
(*invariance*): `[*mut T]` does not convert to `[*T]`, `&mut *mut T` not to `&mut *T`, `Box[*mut T]` not to
`Box[*T]`. Through a mutable link it would be unsound: with `&mut *T r = &mut m` for `m: *mut T`, `*r = frozen` would
make a frozen object mutable through `m`. Under an immutable link, or for a container value that is moved as a whole,
it would be sound, but oof keeps the rule uniform (move the elements one by one to freeze them).

When the type arguments of a generic call are inferred, an argument `*mut T` takes the type `*T` that the expected
type asks for: `Pair[u8, *i32] p = Pair(7, new 40)` is a `Pair[u8, *i32]`.

The conversions from an owner to a link and from a link to an array or growable array to a slice apply to places
and to value expressions. A value expression is first stored in a temporary, which lives until the end of the enclosing
statement, or until the end of the variable's scope if the conversion initializes a declaration (as for `&e`, see
[Places and values](../expr/index.md#places-and-values)).

A link to a slice `&[]T` is expected where a generic parameter of a link becomes a slice, as in `m.get(&K key)` of
a `Map[[]char, V]`: a string literal (or `&"text"`, or a link to an array) converts to a link to the slice of its
elements, so `m.get("key")` needs no explicit slice.

```oof
[u32; 3] a = [1, 2, 3]
[]u32 s = &a              // &[u32; 3] converts to []u32
&Point r = new Point(1, 2) // the owner is stored in a temporary that lives as long as r
```

### Whole arrays as slices

An array `[T; N]` or a growable array `[T]` converts implicitly to a shared slice `[]T` of all its elements, whether
it is a place (`total(week)`) or a temporary value (`Url::parse(f"{scheme}:{rest}".to_str())`). The conversion is
the same borrow as an explicit `&week`, which stays valid: the slice protects the list until its last use, and a
temporary lives until the end of the statement, as for `&`. A mutable slice `[]mut T` of a whole list is written
`&mut a`, so that a change of the elements is visible where the list is passed. Range indexing (`a[..]`,
`a[lo..hi]`) yields a slice of either kind without `&`.

```oof
u32 total([]u32 xs) { mut s := 0u32; for x in xs { s += x }; s }
u0 zero([]mut u32 xs) { for i in 0..xs.len { xs[i] = 0 } }

u8 main() {
    mut [u32; 4] week = [3, 1, 4, 1]
    n := total(week)        // the same as `total(&week)`
    zero(&mut week)         // `zero(week)` is an error
    t := total(week[1..])   // a range index is a slice already
    (n + t) as u8
}
```

Passing the list itself for a `[]mut T` is an error that names the slice type, the parameter and the fix:

```text
Error: expected a mutable slice `[]mut u32`, found the array `[u32; 4]`
   ╭─[ main.oof:7:10 ]
   │
 2 │ u0 zero([]mut u32 xs) { for i in 0..xs.len { xs[i] = 0 } }
   │         ──────┬─────
   │               ╰─────── parameter `xs` is declared here with type `[]mut u32`
   │
 7 │     zero(week)
   │          ──┬─
   │            ╰─── this is the whole array `[u32; 4]`, not a mutable slice of it
   │
   │ Help: write `&mut week`
   │
   │ Note: a whole array is passed as a mutable slice only with `&mut`, so that a change of its elements is visible where the array is passed; a shared slice `[]T` takes it without `&`
───╯
```

The fix is also a quick fix in the editor. The same holds for the `@implicit` `ext` types of a slice:
`Path p = name` for a `[char] name`.

History: from 0.0.9-preview until D-2026-12-22q, a whole list needed `&` for a shared slice too (D-2026-12-11c);
code written with `&a` stays valid. Rationale for the return: a temporary list passed to a slice parameter (the
text of `.to_str()`, a function's result) needed `&` before a long expression, which hid what the call passes, while
a shared borrow changes nothing the caller can observe during the call. A mutable slice can change the elements,
so that borrow stays written at the call.

### Growable arrays

*Since 0.0.14.* Where a growable array `[T]` is expected, an array `[T; N]`, a link to an array of copy elements
`&[T; N]` (in particular a string literal) and an f-string (into `[char]`) convert to a new growable array: a new
buffer is allocated and the elements are moved or copied into it. Text needs no `.to_str()` or `.copy()` any more:

```oof
mut names := Map[u32, [char]]()
discard names.insert(0, "hansi")      // the literal is copied into a new [char]
[char] label(u32 n) { f"item {n}" }    // the f-string becomes the returned [char]
[u8] bytes() { [u8; 3] a = [1, 2, 3]; a }
```

- An f-string converts to every text type: `[char]` takes the new text itself, while `[]char`, `&[char]` and
  `&[]char` (also as a type argument, `m.get(f"k{i}")` of a `Map[[]char, V]`) borrow it from a temporary that
  lives until the end of the statement, or of the scope of the variable it initializes. An f-string is also the
  receiver of text methods (`f"x{i}".len`); see [f-strings](../expr/format.md).
- The conversion applies only where the target type is given: a declaration with a type, an assignment, an argument,
  a return value, a field of a constructor, an element of a list literal, the right operand of `else`, `as`. It never
  applies where expressions meet in a common type (the operands of `==`, the branches of an `if` without expected
  type) and not to the receiver of a method call, whose method is looked up on the receiver's own type:
  `x := "abc"` stays a `&[char; 3]`, and `buf == "abc"` compares without allocating.
- Every other conversion is preferred: an overload taking a slice `[]T` wins over one taking `[T]`.
- A link copies the elements, so they must be copy values: `&[[char]; 2]` does not convert to `[[char]]` (pass
  the array itself to move its elements).
- A slice `[]T` and a link `&[T]` to a growable array do *not* convert: that would copy a sequence of any length
  without a trace in the code. Copy them explicitly with `s.to_array()` (`s.copy()` for text).
- The conversion allocates: in a [`@noalloc`](../items/capabilities.md) function it is an error like `new` or
  `push`, labelled at the converted expression, and `--report=allocs` lists it. Take a slice parameter `[]T` where
  the value is only read, which needs no copy. Hybrid borrow checking adds no runtime check for it: the elements are
  pushed onto a buffer that no link can reach yet.

Rationale: text is the common case — string literals are links to static storage, but containers and structs own
their text as `[char]` — and the explicit copies (`"..".copy()`, `f"..".to_str()`) were noise. The conversion
stays visible where it matters: only fixed-size sources convert, so the cost is bounded by the source text, and the
capability check and the reports name every one.

`u32`/`i32` do not convert implicitly to `f32` (16 777 217 is the first integer `f32` cannot represent), and the
64-bit integers `u64`, `i64`, `usize`, `isize` convert implicitly to no floating point type; `as` converts them with
rounding. A rejected numeric conversion is reported with the reason, this table and the explicit form (*since 0.0.4*):

```text
Error: mismatched types: expected `f32`, found `u32`
   │ Help: convert explicitly with `as f32` (rounds to the nearest value), or use `f64`, which represents every value exactly
   │ Note 1: `u32` does not convert implicitly to `f32`: `f32` represents every integer exactly only up to 2^24 = 16777216, …
```

## Implicit constructors

*Since 0.0.14* (D224). A struct (*preview:* or an enum) defines an implicit conversion into itself by marking a
constructor with one parameter `@implicit`: where a `T` is expected, a value of the parameter type `P` becomes `T(value)`.

```oof
@copy struct Celsius(f64 degrees)
impl Celsius {
    @implicit pub Self init(f64 d) { Self(d) }
}

Celsius room = 21.5               // Celsius(21.5)
u0 heat(Celsius to) { .. }
heat(22.0)                        // heat(Celsius(22.0))
Celsius normal() { 36.6 }         // the returned value converts
Set[u8] s = [1, 2, 3]             // Set[u8]([1, 2, 3]): liboof's `@implicit init([T] elements)`
Map[usize, [char]] m = for i in 0..10 { (i, f"{i}") }
```

Where the conversion applies:

| Context | Converts | Example |
|---|---|---|
| declaration with a type, assignment | yes | `Celsius c = 21.5`, `c = 18.0` |
| argument (also of a constructor: a field) | yes | `heat(22.0)`, `Reading(at: 18.0)` |
| returned value | yes | `Celsius normal() { 36.6 }` |
| element of a list literal with a known element type | yes | `[Celsius; 2] two = [1.0, 2.0]` |
| branch of an `if`/`match`/block whose type is given | yes, branch by branch | `Celsius c = if hot { 30.0 } else { 18.0 }` |
| `x := e` | no: `x` takes the type of `e` | `x := 21.5` is an `f64` |
| operand of an operator | no: the operands' types are not given by the context | `c == 21.5` is an error, write `c == Celsius(21.5)` |
| inference of type arguments | no | `take[T](Wrapper[T] w)`: `take(1.5)` cannot infer `T` |

Rules:

1. An implicit constructor is declared `@implicit Self init(P p)` in an inherent impl of a struct or (*preview*) an
   enum ([enum constructors](../items/enums.md#constructors)). It takes exactly
   one parameter that is not `Self`, has no type parameters of its own (the target type gives the impl's type
   arguments, which determine `P`), cannot fail (no error clause: there is no written call to handle errors at), is not
   `unsafe` and has no precondition (the hidden call could not establish one). A trait member named `init` is an
   ordinary function and cannot be `@implicit`.
2. It converts only where the target type is known (the table above), like the [conversion to growable
   arrays](#growable-arrays): never in `x := e`, never for the operands of an operator, never to infer the type
   arguments of a generic call. (A local declaration that names a generic type without its type arguments,
   `Set s = [1, 2]` or `Map m = for i in 0..n { (i, f"{i}") }`, takes them from the elements of the literal or the
   values the `for` collects, as `x := e` takes a whole type; see
   [Type arguments](generics.md#type-arguments). The target type is still written, only its arguments come from the
   initializer.)
3. Conversions are not chained: the value must have the type `P` already; an `f32` does not widen to `f64` on the
   way to a `Celsius`, a `Celsius` with an implicit constructor into `Kelvin` does not let an `f64` become a
   `Kelvin`. The exceptions are values without a fixed type of their own, which take `P` directly: a number
   literal, a string literal, a list literal `[..]` (its elements are checked against the element type of `P`, so
   `[(0, "ju")]` becomes a `[(u32, [char])]`) and a collecting `for` expression (it collects into `P`; a body
   without a value for an element, `if c { x }`, skips it as usual). So `Set[u8] s = [1, 2, 3]` is one conversion.
   A list literal or `for` checked against the constructor taking a sequence (`[E]`, also `[E; N]` or `[]E` for a
   literal) needs that constructor to be the only such one of the type.
4. The constructor must be visible where the conversion happens, as for `@implicit` destructors: a private one
   converts only in its own module, a `pub` one everywhere.
5. The conversion must be unique. Several fitting implicit constructors (`init(f64)` and `init(f32)` for `1.5`), or
   an implicit constructor competing with a built-in conversion (from an `@implicit ext` type of the struct), are
   an error that names every candidate and proposes the explicit form `T(x)`. The one exception is the kind of a
   literal (*since 0.0.16*): an integer literal takes a constructor with an integer parameter rather than one with a
   floating point parameter (`init(i64)` before `init(f64)` for `5`), and a string literal the text type that keeps
   its storage rather than one that copies it (`init([]char)` before `init([char])` for `"ju"`). Among parameters of
   the same kind (`i32` and `i64`, `f32` and `f64`) a literal does not choose.
6. The value is passed as the argument of a written call would be: moved, or copied if it is a copy value. In
   overload resolution an implicit constructor ranks after every built-in conversion
   ([Overload resolution](../expr/calls.md#overload-resolution)).
7. The explicit call `T(x)` keeps working and is the way to convert where the rules above do not apply. Hovering a
   converted value (or the name or `=` of the declaration it initializes) in the language server names the
   conversion, e.g. "converted to `Celsius` by `@implicit init(f64)` of `Celsius`", with a link to the constructor;
   the editor setting `oof.inlayHints.implicitConversions` also shows the call as an inlay hint around the value
   (`Celsius(` … `)`).

A type mismatch with a type that has implicit constructors lists the types it converts from and, if a constructor
accepts the value as the argument of an explicit call (with the conversions of a call), offers `T(x)` as the fix:

```text
Error: mismatched types: expected `Set[u32]`, found `[u32; 3]`
   │ Help: call the constructor explicitly: `Set[u32](a)`
   │ Note: `Set[u32]` converts implicitly only from `[u32]` (by its `@implicit` constructors), and only a value of that type or a literal converts: conversions are not chained
```

The built-in conversions stay built in where they convert into types that cannot declare a constructor or where
they keep the representation: a string literal to `[char]`, `[]char` or `&[]char`, an f-string to text, arrays to
growable arrays and slices, and the conversions between an `@implicit` [`ext`](../items/ext.md) type such as
`Path` (`@implicit ext []char as Path`) and its representation, which reinterpret the value without a call.

Rationale: an implicit conversion is a language feature that any type can offer, instead of the compiler calling
library functions by name (the former `from_elements` protocol of collection literals). It is visible at the
declaration (`@implicit`) and in the editor, and the rules keep it predictable: one conversion, only where the target
type is known, and an error instead of a choice when there are several.

## Unifying branches

The branches of an `if`/`else`, the arms of a `match` and the elements of a list literal must agree on one type.
If the context expects a type `T`, each of them is converted to `T`. Otherwise the type is that of the first
(non-diverging) branch, arm or element to whose type all the others convert implicitly; if there is none, the
expression is ill-typed. Read-only links to arrays of the same element type but different lengths, such as
string literals, meet in the slice type: `if c { "yes" } else { "no" }` has type `[]char` (*since 0.0.7*).

## Explicit conversions

`e as T` converts explicitly. In addition to all implicit conversions, `as` performs:

- integer ↔ integer: truncation or extension (two's complement); never panics,
- integer ↔ floating point: rounding toward zero, saturating at the bounds, `NaN` becomes `0`,
- `char` ↔ `u8`, `u1` → integer (`false` = 0, `true` = 1),
- enum without payload → integer (its discriminant). The reverse does not exist: `as` never fails, but an integer
  may name no variant; map the values with `match` (`match b { 0 => Color::Red, 1 => Color::Green, _ => .. }`,
  the error sketches it with the enum's variants),
- link → raw pointer of the same mutability, raw pointer ↔ `usize`; a link to an array `&[T; N]` also converts to a
  pointer to its first element (`"text" as #char`, *since 0.0.7*),
- raw pointer → raw pointer of any pointee and mutability: `p as #u8`, `p as #mut Header` (*since 0.0.7*; like
  pointer casts in C, only the type changes, the address stays). Writing through a `#mut` pointer derived from an
  immutable source remains undefined behavior ([Unsafe code](../unsafe.md#undefined-behavior)),
- between a type created with [`ext`](../items/ext.md) and its representation, if the type is declared `@explicit`
  or `@implicit`, and always in the module that declares the type.

An operand computed from untyped literals only (`300 as u8`, `(1 + 2) as f32`) takes the target type of a numeric
conversion from `as` (`u8` for a conversion to `char`). Any other operand whose type is still untyped, such as a
variable bound to an untyped literal or the variable of a `for` over an untyped range, keeps its type open: the cast
does not decide it, its other uses do, or the default type (*since 0.0.16*):

```oof
a := [1.0, 2.0]
for i in 0..2 {
    x := i as f64           // `i` is not made `f64` by the cast ...
    io::println(f"{a[i]} {x}")  // ... the index makes it `usize`
}
```
