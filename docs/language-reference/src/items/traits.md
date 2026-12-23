# Traits and implementations

A *trait* declares a set of functions that types can implement. An *impl* block attaches functions to a type:
either the type's own functions (an *inherent* impl) or the implementation of a trait for the type (a *trait*
impl).

## `impl` blocks

```text
impl_decl   = "impl" [ path [ type_args ] "for" ] type "{" { impl_member } "}" ;   // parameters: see Generic impls
impl_member = { attribute } [ "pub" ] [ "override" ] [ "unsafe" ] type fn_name [ generic_params ]
              "(" [ params ] ")" [ error_clause ] block ;
fn_name     = identifier                       // associated function
            | "." identifier                   // method
            | "mut" "." identifier ;           // mutating method
```

The attributes allowed before an `impl` block are `@static` and `@strict` (see [Static mode](../hbc/static-mode.md)) and
`@allow`.

```oof
@copy
struct Counter(u32 n)

impl Counter {
    pub Counter zero() { Counter(0) }                  // associated function
    pub u32 .get() { this.n }                          // method
    pub u0 mut.add(u32 d) { this.n += d }             // mutating method
}

mut c := Counter::zero()
c.add(5)
u32 v = c.get()       // 5
```

### Methods

A member whose name starts with `.` is a *method*. Inside a method, the implicit parameter `this` refers to the
value the method was called on:

| Declaration | Type of `this` | Can be called on |
|---|---|---|
| `R .m(...)` | `&Self` | any place or value of type `Self` |
| `R mut.m(...)` | `&mut Self` | a mutable place of type `Self` |

`this` is a [link](../types/indirection.md#links). It is copied like any link: it can be passed on, stored, or
returned, subject to the rules in [Memory safety](../hbc/index.md). `this` itself cannot be reassigned. Through
`this` of type `&Self`, no field can be assigned and no mutating method can be called:

```oof
impl Counter {
    u0 .reset() { this.n = 0 }   // error: cannot assign through `this` of type `&Counter`
}
```

**Method calls.** `e.m(args)` calls method `m` with `this` linked to `e`:

1. If `e` has type `T` with a method `m`, `this` is `&e` (or `&mut e`). If `e` is a link or an owner, it is
   dereferenced automatically, repeatedly if necessary, until a type with a method `m` is found.
2. For a `mut.` method, the dereferenced place must be mutable (see [Structs](structs.md#field-access)): a `mut`
   variable, a field or element of a mutable place, the target of a `&mut` link, or the target of an owner stored in a mutable place.
3. If `e` is a value that is not a place (for example a call result), it is stored in a temporary, which is
   destroyed at the end of the enclosing statement. A temporary counts as a mutable place.

```oof
a := Counter(1)
a.add(1)                     // error: `a` is not mutable
mut h := new Counter(1)
h.add(1)                     // ok: target of an owner in a mutable variable
&Counter l = &*h
l.add(1)                     // error: `l` is a `&Counter` link
```

A method can also be called like an associated function, by passing the link for `this` explicitly as the first
argument: `Counter::add(&mut c, 5)`. This form disambiguates methods of different traits with the same name
(see [below](#method-resolution)).

### Associated functions

A member without `.` is an *associated function*. It has no `this` and is called through the type:
`Counter::zero()`. Inside an impl, `Self` names the implementing type, so `Self::zero()` is the same call.

Associated functions that take `Self` by value can consume a value of the type:

```oof
impl File {
    pub u0 close(Self f) { /* ... */ }
}
File::close(f)         // f is moved into close
```

Associated functions are never called with method syntax: `f.close()` is an error when `close` is an
associated function.

### Associated constants

*Since 0.0.9 (D201).* A member `T NAME = value` without parameters is an *associated constant*: a constant of the
type, named through it without parentheses, `Point::ORIGIN`, and as `Self::NAME` inside the impl. Its value must
be a constant expression: literals, operators and casts of constants, immutable globals, other associated
constants, constructors of structs and variants, and the type queries of [`cix.num`](../stdlib/cix.md)
(`num::bits[T]()`), which are constants once the type arguments are known. The value is computed for the type the
constant is named through, so a constant of a generic impl has the value of that instance (`u8::MAX` is 255,
`u16::MAX` 65535). A constant of a number type, `char` or `u1` is a compile-time constant: each use is its value,
folded like a [constant global](globals.md#constant-expressions), so it may appear in array lengths
(`[u8; u16::BITS]`) and in the initializers of constant globals, which are folded too. In generic code it is named
through a type parameter (`T::MAX`) and computed for each instance.

```oof
struct Point(i32 x, i32 y)

impl Point {
    pub i32 LIMIT = 100
    pub Point ORIGIN = Point(0, 0)
    pub i32 TWICE = Self::LIMIT * 2

    pub u1 .inside() { this.x < Self::LIMIT && this.y < Self::LIMIT }
}

io::println(Point::TWICE)      // 200
```

Writing `Point::LIMIT()` is an error (a constant is not a function), and so is a constant in a trait or an
`extern` block, or one declared `mut` or `sync`.

### Special members

| Member | Declared as | Described in |
|---|---|---|
| constructor | `Self init(...)` (an associated function, called as `T(..)`) | [Structs](structs.md#user-defined-constructors) |
| destructor | `u0 drop(Self self)` | [Object lifecycle](../ownership/lifecycle.md#destructors) |
| clone | `Self .clone()`, in `impl Clone for T` | [Clone](#clone) |

`init` and `drop` are declared in an inherent impl. They and `clone` are *intrinsic functions*: the compiler calls
them implicitly (`drop` only if it is `@implicit`), so none of them may have an error clause. `drop` cannot be
overloaded. A struct or enum without `@copy` and without a written `drop` gets a provided one (see
[Destructors](../ownership/lifecycle.md#destructors)).

### Rules for inherent impls

1. An inherent impl `impl T { ... }` must be in the module that declares `T`. A module may contain several inherent
   impls of the same type. Their members form one scope. *Since 0.0.9*, a module of the standard library may also
   declare inherent impls of a struct or enum of the platform layer `sal` that it re-exports with `pub use`:
   `std.fs` re-exports `File` of `sal.fs` and declares `File::open(Path p)`, which builds on `std`'s `Path` and
   `OpenOptions`. The functions of a type are thus all found through the type, while `sal` stays independent of the
   layer above it. Such an impl adds functions only: the constructor `init` and the destructor `drop` stay in the
   module of the type. Its members are public or private to the module of the impl.
2. `T` must be a struct, an enum, or a type created by [`ext`](ext.md) in this module. Inherent impls of
   primitive types and built-in type constructors (`&T`, `?T`, `[T; N]`, ...) are not allowed. Use
   [`ext`](ext.md) to create a local type first. The standard library is the exception (D198, D202): its modules
   declare the methods, associated functions and constants of the built-in types (see
   [the orphan rule](#the-orphan-rule)). An impl of the standard library for a type parameter needs a numeric
   bound (`impl T: int`) or a trait bound; the latter is a *blanket impl* (D208, `impl T: Ord + Copy` in `std.cmp`)
   whose methods belong to every type satisfying the bounds, structs and enums included.
3. Members are private unless marked `pub`. Overloading follows [Functions](functions.md#overloading).

## Traits

```text
trait_decl   = "trait" identifier [ generic_params ] [ ":" path { "+" path } ] "{" { trait_member } "}" ;
trait_member = { attribute } [ "unsafe" ] type fn_name [ generic_params ] "(" [ params ] ")" [ error_clause ]
               ( terminator | block ) ;
```

A member without a body (ended by `;` or a line break) is a *required* function. A member with a body is a
*provided* function, a default that implementations inherit. Inside a trait, `Self` denotes the implementing type:

```oof
pub trait Shape {
    f64 .area()                                    // required
    f64 .perimeter()                               // required
    u1 .larger_than(&Self other) {               // provided
        this.area() > other.area()
    }
    Self unit()                                    // required associated function
}
```

1. Member names are unique within a trait. Trait members cannot be overloaded.
2. Members have the visibility of the trait. `pub` is not allowed on them.
3. A provided function can call the trait's other functions through `this` or `Self::`. Inside the trait, `Self`
   is a type parameter bounded by the trait itself, so a provided function is checked once like any
   [generic](../types/generics.md) function and instantiated for each implementing type.
4. A trait cannot be used as a type. There are no trait objects. Traits are used through their implementations
   and as bounds of [generic](../types/generics.md) parameters; all calls of trait functions are resolved at
   compile time (static dispatch).
5. Trait members cannot have type parameters of their own (not implemented yet). *Since 0.0.9-preview* a trait may
   have type parameters (see [Generic traits](#generic-traits)).

### Trait impls

`impl Tr for T { ... }` implements trait `Tr` for type `T`:

1. Every required function of `Tr` must be defined, with the same kind (method, mutating method, or associated
   function), the same parameter types (with `Self` replaced by `T`), the same return type, and the same
   `unsafe`-ness.
2. The error clause of an implementing function must be a subset of the one declared in the trait. An
   implementation may fail with fewer errors, but not with more.
3. Provided functions are inherited. To redefine one, the impl must define it with the modifier
   [`override`](#override).
4. The impl must not define functions that are not members of `Tr`. Helpers go into an inherent impl.
5. `pub` is not allowed on members of a trait impl.
6. For each pair of trait and type, there is at most one impl in the whole program; a generic trait with other
   arguments counts as another trait (see [Generic traits](#generic-traits)).
7. A trait impl may be generic: `impl Eq for Box[T: Eq] { .. }` implements the trait for every instance of `Box`
   whose type argument implements `Eq` (the parameters are introduced in the header, see
   [Generic impls](../types/generics.md#generic-impls)). Two impls of a trait conflict if their types could denote a
   common type, where a type parameter matches any type (so `impl Tr for Box[T]` and `impl Tr for Box[i32]`
   conflict).

```oof
@copy
struct Square(f64 side)

impl Shape for Square {
    f64 .area() { this.side * this.side }
    f64 .perimeter() { 4.0 * this.side }
    Self unit() { Square(1.0) }
}
```

### Generic traits

*Since 0.0.9-preview (D225; a first part of D162).* A trait may declare type parameters, and a member may name a
trait as its return type:

```oof
pub trait Iterator[T] {
    ?T mut.next()
}

pub trait Iterable[T] {
    Iterator[T] .iter()          // some type implementing `Iterator[T]`, chosen by each impl
}
```

1. An impl names the arguments after the trait: `impl Iterator[u32] for Counter`, `impl Iterable[(&K, &V)] for
   Map[K, V]`. The arguments may use the impl's type parameters; their number must match the trait's parameters.
2. A member whose return type is a trait `Tr[args]` returns an *opaque* type: each impl declares the function with
   a type of its choice, which must implement `Tr` with these arguments (`MapIter[K, V] .iter() { .. }`). Callers
   on a known type see that type (`m.iter()` has type `MapIter[K, V]`), so no trait objects are involved.
3. A type implements a generic trait once per set of arguments (*since 0.0.9-preview*): `impl FromError[FsErr] for
   Response` and `impl FromError[NetErr] for Response` are two different traits for `Response`; two impls with
   arguments that could denote the same types conflict. The arguments of opaque return types are chosen by the
   impl, not by the caller.
4. Where a type implements the trait once, the arguments follow from the implementing type, like the associated
   types of other languages: a call of a member on a value takes them from the impl, so `c.next()` on a `Counter`
   has type `?u32`. This is why the iterator traits are generic traits rather than traits with associated types,
   which oof does not have. Where it implements the trait several times, a call takes the impl for the types of its
   arguments (`Response::from_error(FsErr::NotFound)`) and does not convert them; uses that need the arguments
   from the type alone (`for` over a type with several `Iterable` impls) are errors. `x!` chooses its `FromError`
   impl by the error type (see [`Fallible` and `FromError`](../errors.md#fallible-and-fromerror)).
5. *Since 0.0.10, preview* the trait's parameters may have bounds, `trait Labeled[T: Fmt]`: the members may use the
   bounds on `T` (a provided function formats `this.label()`), and every impl must give arguments that satisfy them
   (`impl Labeled[u32] for Ticket`; `impl Labeled[Opaque] for Ticket` is an error that labels the bound if `Opaque`
   does not implement `Fmt`). A bound includes the [supertraits](#supertraits) of the traits it names. Inside the
   trait, the provided functions call the other members through `this` and `Self::`; the trait's arguments are then
   its own parameters.
6. Not yet supported (planned with the rest of D162): a generic trait as the bound of a type parameter
   (`T: Iterator[u32]`), and calling a member of a generic trait through a type parameter whose bounds do not
   require it (a generic trait can be required through a [supertrait](#supertraits), *preview*).

```oof
trait Labeled[T: Fmt] {
    T .label()
    u0 .print_label() { io::println(f"label: {this.label()}") }    // uses `Fmt` on `T`
}

struct Ticket(u32 number)

impl Labeled[u32] for Ticket {
    u32 .label() { this.number }
}
```

The iterator traits of the prelude are generic traits; `for` loops use them (see
[Iterators](../expr/control-flow.md#iterators)).

### Supertraits

*Since 0.0.10, preview (the rest of D162).* A trait may name other traits after a `:`, its *supertraits*:
`trait Ranked: Named { .. }` says that every type implementing `Ranked` implements `Named` as well.

```oof
trait Named {
    [char] .name()
}

trait Ranked: Named {
    u32 .rank()
    [char] .title() { f"{this.name()} (#{this.rank()})".to_str() }    // `Named` through `Self`
}

impl Named for Player { [char] .name() { this.nick.clone() } }
impl Ranked for Player { u32 .rank() { this.place } }                 // needs the impl above

u0 announce[T: Ranked](&T x) {
    io::println(f"{x.name()} is ranked {x.rank()}")                   // `T: Ranked` includes `T: Named`
}
```

1. Every impl of a trait needs an impl of each of its supertraits for the same type; a missing one is an error that
   labels the supertrait in the trait's declaration. A generic impl meets the requirement through its own bounds
   (`impl Ranked for Boxed[T: Ranked]` next to `impl Named for Boxed[T: Named]`: `T: Ranked` includes `T: Named`).
2. A bound includes the supertraits of the traits it names, transitively: on a `T: Ranked`, the members of `Named`
   are callable, and `T` satisfies a bound `Named` elsewhere. The same holds for `Self` inside the trait, so provided
   functions call the members of the supertraits, and for the bounds of a trait's parameters.
3. Method syntax on a concrete type needs the trait of the member in scope, as for other traits; a trait in scope
   brings its supertraits into scope (*preview*, D-2026-12-22o): with `use ranks::Ranked`, `p.name()` finds the
   member of `Named` on a `Player`.
4. Supertraits cannot form a cycle (`trait A: B` and `trait B: A` is an error labelling both).
5. A supertrait may be a generic trait with arguments (*preview*, D-2026-12-22o), written in terms of the declaring
   trait's parameters: `trait Counted: Source[u32]`, `trait IndexMut[K, V]: Index[K, V]`. An impl `IndexMut[usize,
   u32] for Grid` then needs `impl Index[usize, u32] for Grid`; an impl of `Index` with other arguments does not
   count, and the error names the arguments it needs. The arguments must satisfy the bounds of the supertrait's
   parameters. The provided functions call the supertrait's members through `this` with these arguments, and so
   does generic code bounded by the trait (`c.pull()` on a `C: Counted` returns `?u32`). Generic traits whose
   members return a trait (`Iterable`, see above) cannot be supertraits yet: the types those members return are
   chosen by each impl.
6. The comparison traits of `std.cmp` have no supertraits: `Ord` does not include `Eq` (see
   [Comparison traits](#comparison-traits)).

### `override`

`override` marks a member of a trait impl that intentionally redefines a provided function of the trait. Redefining
a provided function without `override` is a compile error. So is `override` on a member that replaces nothing, and
`override` outside trait impls (since 0.0.2 the field-wise constructor cannot be replaced; an `init` with the field
types as parameters is an error, see [Structs](structs.md#user-defined-constructors)):

```oof
impl Shape for Square {
    f64 .area() { this.side * this.side }
    f64 .perimeter() { 4.0 * this.side }
    Self unit() { Square(1.0) }
    override u1 .larger_than(&Self other) { this.side > other.side }   // ok
}
```

### Visibility of methods

A trait impl is usable in a module if the trait and the type can both be named there. Calling a trait method with
method syntax `e.m()` additionally requires the trait to be *in scope*: declared in the current module, bound by
`use` (explicitly or by wildcard), or part of the prelude (`Copy`, `Clone`, `Eq`, `Ord`, `Fmt`, *since 0.0.9*
the stream traits `Read` and `Write` of `std.io`, and *since 0.0.9-preview* the iterator traits `Iterator`,
`Iterable`, `IterableMut` and `IntoIterator`).

When a call finds no method only because the trait is not in scope, the error names the trait and offers the `use`
item that imports it. This includes the traits of library modules the program does not use yet, if that module
implements the trait for the receiver's type: `x.hash_code()` on a `u8` suggests `use std.hash::{ Hash }`.

### Method resolution

For `e.m(args)`, at each step of automatic dereferencing (see [Methods](#methods)) the compiler looks for `m`:

1. among the methods of the inherent impls of the type. If found, that method is called,
2. otherwise among the methods of the traits in scope that are implemented for the type. If exactly one trait
   provides `m`, its method is called. If several do, the call is ambiguous and must be written as
   `Trait::m(link, args)`,
3. otherwise among the methods of the standard library's blanket impls whose bounds the type satisfies (`3.max(7)`,
   D208). Links and owners are dereferenced first, and arrays, growable arrays and slices take the methods of their
   element slices instead.

If no step finds `m`, the call is a compile error.

For a receiver whose type is a type parameter, the traits of its bounds are searched (whether in scope or not).
Trait impls of link types are not considered by method syntax: a link is always dereferenced to its target, so
`l.clone()` on a link `l` clones the target, not the link.

A trait function can also be called through a type: `T::f(..)` for a type parameter `T`, `Self::f(..)`, or
`S::f(..)` for a struct or enum `S` that implements a trait in scope with a function `f` and has no associated
function `f` of its own. `Tr::f(..)` names the trait; the implementing type is then inferred from the arguments
and the expected result, like a [type argument](../types/generics.md#type-arguments).

## Intrinsic traits

The traits `Copy`, `Affine` and `Clone` are declared by the language and are part of the prelude. The compiler
calls their functions implicitly.

### `Copy`

```oof
trait Copy {}
```

`Copy` is a marker trait without functions. A type implementing it is a *copy type*: every transfer of its values
duplicates the bits instead of moving (see [Copy, move and clone](../ownership/copy-move.md)).

1. Primitive types except `u0`, links, raw pointers, function pointers and sets of enums without payloads are `Copy`. So are
   arrays and optionals of copy types. The language provides these implementations.
2. Every [struct](structs.md) and [enum](enums.md) declared `@copy` is `Copy`: its fields (payloads) must be copy
   types, it cannot have a destructor, and the type parameters of a generic one are bounded by `Copy`. A struct or
   enum without `@copy` is never `Copy`.
3. Owners `*T`, buffers `[T]`, futures, and every type containing one inline are never `Copy`.
4. `Copy` cannot be implemented by hand: `impl Copy for T {}` is a compile error for every type. Whether a type is
   a copy type follows from its declaration (the attribute `@copy`).

### `Affine`

```oof
trait Affine {}
```

*Since 0.0.5.* `Affine` is a marker trait without functions, known to the compiler. A type implementing it is
*affine everywhere*: its values may be destroyed implicitly in every module (go out of scope, be overwritten, be
`discard`ed). Types that do not implement it are linear somewhere: their values must be consumed explicitly there
(see [Destructors](../ownership/lifecycle.md#destructors)).

1. Every copy type is `Affine`.
2. A struct or enum is `Affine` if it is declared without `@copy` and `@linear` (*since 0.0.7*; before, with
   `@affine`), or if its destructor is `@implicit pub`. A linear type (declared `@linear`, an explicit destructor)
   and a type whose `@implicit` destructor is private are not.
3. Owners `*T`, buffers `[T]`, arrays `[T; N]` and optionals `?T` are `Affine` if `T` is. Futures are never `Affine`.
4. A type parameter is `Affine` if it is bounded by `Affine` or `Copy`. The type parameters of an affine struct or
   enum without a written destructor are implicitly bounded by `Affine` (see
   [Affine structs](structs.md#affine-structs)), so that its field-wise destructor can destroy every field.
5. `Affine` cannot be implemented by hand: `impl Affine for T {}` is a compile error. A bound `T: Affine` lets generic
   code drop values of `T` implicitly.

### `Clone`

```oof
trait Clone {
    Self .clone()
}
```

`clone` creates an independent duplicate of a value, including the resources it owns. It may allocate.

1. Every `Copy` type implements `Clone`, with a bitwise copy as `clone`. An explicit `impl Clone` for a copy type
   is a compile error.
2. An owner `*T` and a buffer `[T]` implement `Clone` if `T` does. Cloning allocates new storage and clones the
   target or elements into it. An array `[T; N]` implements `Clone` if `T` does. An optional `?T` implements
   `Clone` if `T` is a copy type or an owner `*U` of a clone type `U` (the inline payload of other optionals cannot
   be linked, see [Address stability](../hbc/address-stability.md), so it cannot be passed to `clone`).
3. A copy struct implements `Clone` because it is `Copy`. A struct without `@copy` implements `Clone` through `@impl(Clone)`
   (field-wise, see [below](#compiler-implemented-traits)) or an explicit impl. An enum that is not a copy type
   implements `Clone` only through an explicit impl.
4. `clone` must not mutate `this`, takes no parameters other than `this`, returns `Self` by value, and must not
   have an error clause. A clone that cannot complete must panic.

The compiler calls `clone` implicitly for array repetition `[e; N]` when the element type is not `Copy`. In that
case `e` is cloned `N - 1` times and moved into the last element (*since 0.0.10, preview*; see
[Arrays](../types/arrays.md#arrays)).

## Compiler-implemented traits

The attribute `@impl(Trait, ...)` on a struct or (*since 0.0.7*) an enum asks the compiler to implement the listed traits, instead of
writing the impls by hand:

```oof
@impl(Clone)
struct Document([char] title, [[char]] paragraphs)
```

1. The arguments are paths to traits. `@impl` is allowed on structs and enums; an `@impl` without arguments
   is a compile error. On an enum, the *fields* below are the payload fields of all its variants (D143).
2. `@impl(Clone)` on a struct without `@copy` synthesizes a field-wise `clone`: `Self(f1.clone(), ..., fn.clone())`. Every field type
   must implement `Clone` (copy types do); otherwise each offending field is reported. A field whose type depends
   on a type parameter is checked per instance: `clone` exists for the instances whose fields are clone types.
   The struct cannot also have an explicit `impl Clone`. *Since 0.0.7* no field may hold a link or a slice, also not
   inside an optional, an array or an inline struct or enum (a copied link would point into the original value; see
   [`@impl` on structs](structs.md#impl)).
3. On a copy struct, `@impl(Clone)` and `@impl(Copy)` are redundant (it is `Copy` and therefore `Clone`); the
   compiler warns. `@impl(Copy)` on a struct without `@copy` is a compile error.
4. `@impl(Fmt)` (*since 0.0.7*) synthesizes a `fmt` that writes `Name(field: value, ..)`, each field by its own
   formatting; every field type must implement [`Fmt`](../expr/format.md), or be a link (written `&Node`) or an
   optional or owner of such a type (D156). It is allowed on copy structs too.
5. `@impl(Eq)` (*since 0.0.7*) synthesizes `eq`, so that `==` and `!=` compare the values: a struct field by
   field, an enum by its variant and then the payload fields. Every field type must implement `Eq`.
6. `@impl(Hash)` (*since 0.0.8*) synthesizes `hash` of [`std.hash`](../../../stdlib-reference/book/hash.html): a struct feeds
   its fields to the hasher in order, an enum the position of its variant and then the payload fields. Every field
   type must implement `Hash`; the module that declares the type must `use std.hash` (to name the trait). Together
   with `@impl(Eq)` it makes a type a key of `std.collections::Map` and `Set`.
7. On an enum, `Clone` clones the payload of the value's variant (through owners: a new owner of a clone of the
   target), and `Fmt` writes the variant's name with its payload in parentheses, `Some(1)`, `Rect(w: 2, h: 3.5)` for
   a record variant, `Point` for a variant without payload:

   ```oof
   @impl(Fmt, Clone, Eq)
   enum Option[T](Some(T value), Nothing)

   a := Option::Some(5)
   io::println(f"{a} {a == a.clone()}")    // Some(value: 5) true
   ```

   *Since 0.0.9-preview (D228)*, a C-like enum that is not generic implements `Fmt` without asking:
   `@impl(Fmt)` on it is redundant (a warning whose fix removes it), and an `impl Fmt for` it written by hand
   replaces the provided one ([C-like enums](enums.md#c-like-enums)).

8. `@impl(Ord)` (*since 0.0.16*) synthesizes `cmp` of [`Ord`](#comparison-traits), so that `<`, `<=`, `>`, `>=`,
   `.max`, `.min` and `.clamp` work on the type: a struct compares its fields in declaration order and the first
   field that differs decides (lexicographic order); an enum compares the positions of the variants in its
   declaration first and then, for equal variants, the payload fields in the same way. Every field type must
   implement `Ord`; an offending field is reported with a label at `Ord` in the attribute and a hint showing the
   impl to write by hand. `Ord` does not imply `Eq` (it is not declared with `Eq` as a supertrait): `==` needs `@impl(Eq)` as well,
   and the two derived impls are consistent (`a.cmp(&b)` is `Equal` exactly when `a == b`).

   ```oof
   @copy
   @impl(Eq, Ord)
   struct Version(u32 major, u32 minor, u32 patch)

   u1 older = Version(1, 2, 3) < Version(1, 10, 0)      // true: 2 < 10 decides
   newest := Version(1, 2, 3).max(Version(1, 10, 0))    // Version(1, 10, 0)

   @impl(Ord)
   enum Shape(Point, Circle(f64 r), Rect(f64 w, f64 h))
   u1 b = Shape::Circle(9.0) < Shape::Rect(0.0, 0.0)    // true: `Circle` is declared before `Rect`
   ```

   *Since 0.0.16*, sequences (`[char]`, `[T]`, `[]T`, `[T; N]`) implement `Eq` and `Ord` when their elements do
   ([below](#comparison-traits)), so a field holding text qualifies: `@impl(Eq, Ord) struct Person([char] name, u32
   age)` orders people by name, then by age. For a sequence field whose elements lack the trait, the error names the
   element type.

9. In general, the compiler can implement a trait for a type only if every field implements that trait. Currently
   it can implement `Clone`, `Fmt`, `Eq`, `Hash` and (*since 0.0.16*) `Ord`; other traits in `@impl` are compile
   errors and are implemented with an `impl` block.

## Comparison traits

The traits `Eq` and `Ord` of the module `std.cmp`, which are part of the prelude together with the enum
`Ordering { Less, Equal, Greater }`, give the comparison operators their meaning for other types
(see [Comparison operators](../expr/operators.md#comparison-operators)):

```oof
pub trait Eq {
    u1 .eq(&Self other)
    u1 .ne(&Self other) { !this.eq(other) }
}

pub trait Ord {
    Ordering .cmp(&Self other)
    u1 .lt(&Self other) { this.cmp(other) == Ordering::Less }
    u1 .le(&Self other) { this.cmp(other) != Ordering::Greater }
    u1 .gt(&Self other) { this.cmp(other) == Ordering::Greater }
    u1 .ge(&Self other) { this.cmp(other) != Ordering::Less }
}
```

The language implements `Eq` for every type with a built-in `==` and `Ord` for every type with a built-in `<`
(integers, floating point types, `char`, raw pointers); *since 0.0.16* also for arrays, growable arrays and slices
whose elements implement the trait, element by element and lexicographically like their operators (a prefix first),
so text satisfies `T: Eq` and `T: Ord`. These implementations cannot be written by hand. *Since 0.0.16* `std.cmp`
also implements `Eq` for every optional whose payload implements it (`impl Eq for ?T: Eq`: both empty, or both
holding equal payloads, compared in place), so `?Point` meets a bound `T: Eq` and an optional field takes part in
`@impl(Eq)`. Optionals are not ordered. It also
implements `Fmt` for numbers, `u1`, `char`, text, enums without payloads and enum sets, optionals of `Fmt` types and, *since 0.0.14* (D203),
arrays, slices and growable arrays of `Fmt` elements (`[1, 2, 3]`), so that `show[T: Fmt](T x)` accepts a `[u32]`
(see [Formatting](../expr/format.md#holes)). `std.cmp`
also provides the generic functions `max` and `min`.

`Ord` does not include `Eq`: `std.cmp` declares `Ord` without `Eq` as a [supertrait](#supertraits), so a type
parameter that is compared with `<` and with `==` names both bounds, `T: Ord + Eq` (the error for `==` on a `T: Ord`
proposes to add `Eq` there). This keeps every operation of generic code visible in its bounds.

## Indexing traits

*Preview* (D-2026-12-21h). The generic traits `Index` and `IndexMut` of the prelude give `x[k]` its meaning for
types that are not arrays, growable arrays or slices (those keep their built-in indexing and its
[bounds checks](../types/arrays.md#indexing)):

```oof
pub trait Index[K, V] {
    &V .index(K key)
}

pub trait IndexMut[K, V]: Index[K, V] {
    &mut V mut.index_mut(K key)
}
```

1. `x[k]` on a value of a type that implements `Index[K, V]` is the place `*x.index(k)`: it has type `V`, can be read
   (copied, if `V` is a copy type), linked to (`&x[k]`) and indexed or accessed further (`x[k][j]`, `x[k].f`).
2. Where the place is changed, `x[k]` is `*x.index_mut(k)` instead: assignments and compound assignments
   (`x[k] = v`, `x[k] += 1`), `&mut x[k]`, `lock x[k] as mut v`, a `mut.` method called on it, and a change of a
   part of it (`x[k].f = v`, `x[k][j] = v`). `x` must then be a mutable place itself; in `m[a][b] = v` both indexes go
   through `IndexMut`. A type with `Index` but without the matching `IndexMut[K, V]` is an error there, which
   labels the `Index` impl and shows the missing impl. `Index[K, V]` is a supertrait of `IndexMut[K, V]`, so a type
   cannot implement `IndexMut` without the `Index` impl for the same arguments (*preview*, D-2026-12-22o).
3. A type may implement `Index` for several key types (a matrix by `(usize, usize)` for a cell and by `usize` for a
   row). With one impl the key converts to its `K` like an argument (`m[3]` with `K = u64`); with several, the impl
   is the one whose `K` is the type of the key, without conversions (`m[1usize]`); an untyped literal that fits
   several key types is an error that names them.
4. `index` and `index_mut` are ordinary trait members that return a link into `this`: hybrid borrow checking
   treats `x[k]` exactly like the call `x.index(k)`. A link to the element held across a change of `x` that may
   relocate it is counted, and the check is listed in the [instrumentation report](../hbc/report.md) with the
   index expression as the site that creates the link; uses that keep no link across such a change need no check.
   Whether an element exists is the impl's business. An impl may state it as a precondition of `index`
   (`&V .index(usize i: i < this.len())`, see [traits and generics](../conditions.md#traits-and-generics)): then
   `x[k]` is like indexing an array, proven where the caller shows the condition and otherwise checked at the call
   and reported.

```oof
struct Matrix([f64] cells, usize cols)

impl Index[(usize, usize), f64] for Matrix {
    &f64 .index((usize, usize) at) { &this.cells[at.0 * this.cols + at.1] }
}

impl IndexMut[(usize, usize), f64] for Matrix {
    &mut f64 mut.index_mut((usize, usize) at) { &mut this.cells[at.0 * this.cols + at.1] }
}

mut m := Matrix([1.0, 2.0, 3.0, 4.0], 2)
m[(1, 0)] += 0.5            // m.index_mut((1, 0))
io::println(f"{m[(0, 1)]}") // m.index((0, 1))
```

The library implements both traits for `Map[K, V]` (`m[&k]`, with the precondition `this.contains(key)`; `get`
returns `none` instead) and `Deque[T]` (`q[i]`, counted from the front, with the precondition `i < this.len()`).
*Since 0.2.10 (preview)*, D-2026-12-22l: a loop over `0..q.len()` or a test `m.contains(&k)` proves them, and an
unproven `q[i]` or `m[&k]` has one reported precondition check at the call instead of a panic inside the impl.

## The orphan rule

To keep the program's set of trait impls consistent, an impl may only be written by one of the two parties that
own its components:

1. `impl Tr for T` is allowed only in the module that declares `Tr` or in the module that declares `T`.
2. If `T` is not a nominal type declared in some module (a primitive type, or a type built with `&`, `*`, `#`, `?`,
   `[ ; ]`, or `fn`), only the module declaring `Tr` may implement it. This also covers the intrinsic traits:
   since `Clone` is declared by the language, it can be implemented only for structs and enums without `@copy`, in the
   module declaring the type (`Copy` and `Affine` cannot be implemented at all).
   *Since 0.0.8*, the modules of the library shipped with the compiler ([liboof](../stdlib/index.md)) may also
   implement its traits for such types in any of its modules, so that only the programs using such a module
   compile the impl.
3. An inherent impl is allowed only in the module declaring the type, or, for a struct or enum of `sal`, in a
   module of `std` that re-exports it ([above](#rules-for-inherent-impls)). *Since
   0.0.9* (D198, D202), the built-in types (arrays, growable arrays and slices, the numbers, `char` and `u1`) are
   treated as declared by the standard library: only the modules of `std` may write an inherent impl for them (`impl
   []char { .. }` in `std.str` gives text its methods, `s.trim()`). Such an impl may be generic: the bounds of a
   parameter are written at its name, also when it is the element type (`impl []T: Eq`, `impl [T: Copy]`), the
   payload of an optional (`impl Eq for ?T: Eq`) or the
   whole self type, which must then have a numeric bound (`impl T: int` in `std.num` gives every integer type
   `T::MAX`, `T::parse(..)` and `x.try_add(y)`). The functions and constants of a built-in type are named through
   it, `u32::parse("42")`, `u32::MAX`, also through a type parameter whose bounds admit the impl (`T::MAX` for `T:
   int`). Their methods exist in every program: the prelude loads the modules that declare them (*since 0.0.9*), and
   only the functions a program reaches are compiled. A `use` of such a module counts as used by a call of one of
   them. Such an impl in any other module is an error; a program adds methods to a built-in type through an
   [`ext`](ext.md) type or a trait of its own. The methods of a slice type `[]T`, those of the standard library and
   those of the traits implemented for it (`impl Hash for []char`), also apply to arrays `[T; N]` and growable arrays
   `[T]` (and string literals): a method call on them that finds no method of their own uses the slice of their
   elements as the receiver.
4. There is at most one impl of a trait (with the same arguments, for a generic trait) for a type in the whole
   program. Two modules that both satisfy rule 1 cannot both implement it.

Rule 1 applies to the implementing type as written: for `impl Tr for Box[i32]`, the module declaring `Box` (or
`Tr`) may write the impl.

To implement a foreign trait for a foreign type, create a local type with [`ext`](ext.md) and implement the
trait for that:

```oof
use std.fmt::Display
use std.time::Instant

impl Display for Instant { /* ... */ }    // error: neither `Display` nor `Instant` is declared in this module

ext std.time::Instant as Stamp
impl Display for Stamp { /* ... */ }      // ok: `Stamp` is declared here
```
