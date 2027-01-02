# Traits and implementations

An `impl` block gives a type its functions. A *trait* names functions that several types have in common, so that code
can work with all of these types:

```oof
use std.io

@copy
struct Square(f64 side)
@copy
struct Rect(f64 w, f64 h)

trait Shape {                                    // what every shape can do
    f64 .area()
}

impl Shape for Square { f64 .area() { this.side * this.side } }
impl Shape for Rect   { f64 .area() { this.w * this.h } }

impl Rect {                                      // functions of `Rect` alone
    u1 .is_square() { this.w == this.h }
}

u0 describe[T: Shape](T shape) {            // for every type that implements `Shape`
    io::println(f"area {shape.area()}")
}

u8 main() {
    describe(Square(2.0))
    describe(Rect(2.0, 3.0))
    io::println(f"{Rect(2.0, 3.0).is_square()}")
    0
}
```

```text
area 4
area 6
false
```

An `impl` block for the type alone is called an *inherent* impl; one with `for` is a *trait* impl.

## `impl` blocks

```ebnf
impl_decl   = { attribute } "impl" [ path [ type_args ] "for" ] type "{" { impl_member } "}" ;
impl_member = { attribute } [ "pub" ] [ "override" ] [ "unsafe" ] type fn_name [ generic_params ]
              "(" [ params ] ")" [ error_clause ] body
            | [ "pub" ] type identifier "=" expression terminator ;      (* an associated constant *)
fn_name     = identifier                         (* associated function *)
            | "." identifier                     (* method *)
            | "mut" "." identifier ;             (* mutating method *)
```

There are three kinds of functions in an `impl` block:

```oof
use std.io

@copy
struct Counter(u32 n)

impl Counter {
    // associated function: called through the type
    pub Counter zero() { Counter(0) }
    pub u32 .get() { this.n }              // method: reads the value it is called on
    pub u0 mut.add(u32 d) { this.n += d }   // mutating method: may change this value
}

u8 main() {
    mut c := Counter::zero()
    c.add(5)
    io::println(f"{c.get()}")
    0
}
```

```text
5
```

The attributes `@static`, `@strict` and `@allow` can stand before an `impl` block and then apply to all its functions.
The type parameters of generic types are described under [Generic impls](../types/generics.md#generic-impls).

### Methods

A function whose name starts with `.` is a *method*. It is called on a value, and `this` is a
[link](../types/indirection.md#links) to that value:

| Declaration | Type of `this` | Can be called on |
|---|---|---|
| `R .m(..)` | `&Self` | every value |
| `R mut.m(..)` | `&mut Self` | values that may be changed |

`Self` is the type of the `impl` block. `this` itself cannot be assigned. A method that is not `mut.` cannot change
the value:

```oof,error
struct Counter(u32 n)

impl Counter {
    pub u0 .reset() { this.n = 0 }               // error: `this` is a read-only link
}
```

For a call `e.m(args)`:

1. If `e` is a link or an owner, it is followed until a type with a method `m` is found.
2. For a `mut.` method, the value must be changeable: a variable declared `mut`, a part of such a variable, or
   something reached through a `&mut` link or a `*mut` owner ([Mutable places](../expr/index.md#mutable-places)).
3. If `e` is the result of a call, it is kept until the end of the statement. It may be changed.

```oof,error
struct Counter(u32 n)

impl Counter {
    pub u0 mut.add(u32 d) { this.n += d }
}

pub u0 examples() {
    a := Counter(1)
    a.add(1)                                     // error: `a` is not declared `mut`

    mut b := new Counter(1)
    b.add(1)                                   // fine: changes the value on the heap

    &Counter link = &*b
    link.add(1)                                  // error: `link` is read-only
}
```

A method can also be called like an associated function, with the link as the first argument: `Counter::add(&mut c, 5)`.

### Associated functions

A function without `.` is an *associated function*. It has no `this` and is called through the type,
`Counter::zero()`, or `Self::zero()` inside the `impl` block.

If its first parameter is `Self self`, it takes the value itself and uses it up. Such a function can also be called
with `->`:

```oof
@affine
struct Ticket(u32 number)

impl Ticket {
    pub u32 tear(Self self) { self.number }
}

u8 main() {
    a := Ticket(1)
    b := Ticket(2)
    discard Ticket::tear(a)
    discard b->tear()                        // the same kind of call: `b` is used up
    0
}
```

The notation with a dot, `a.tear()`, is only for methods. See [Move calls](../expr/calls.md#move-calls).

### Associated constants

A constant that belongs to a type is written like a global variable in its `impl` block:

```oof
use std.io

@copy
struct Point(i32 x, i32 y)

impl Point {
    pub i32 LIMIT = 100
    pub i32 TWICE = Self::LIMIT * 2
    pub Point ORIGIN = Point(0, 0)

    pub u1 .inside() { this.x < Self::LIMIT && this.y < Self::LIMIT }
}

u8 main() {
    io::println(f"{Point::TWICE} {Point::ORIGIN.inside()} {u16::MAX}")
    0
}
```

```text
200 true 65535
```

- The value must be a [constant expression](globals.md#constant-expressions). In an `impl` block of a generic type it is
  computed for each type that the parameters stand for. Outside of it, the path names the type with its arguments:
  `Ring[u16]::SIZE`.
- Constants may use each other in any order, but a constant whose value needs itself is an error.
- The constant is named through the type, without parentheses. In generic code it can be named through a type
  parameter: `T::MAX`.
- Traits and `extern` blocks cannot contain constants, and a constant cannot be `mut` or `sync`.

### Special members

The compiler knows the meaning of three functions:

| Function | Declared as | Page |
|---|---|---|
| constructor | `Self init(..)`, called as `T(..)` | [User-defined constructors](structs.md#user-defined-constructors) |
| destructor | `u0 drop(Self self)` | [Destructors](../ownership/lifecycle.md#destructors) |
| clone | `Self .clone()` in `impl Clone for T` | [`Clone`](#clone) |

`init` and `drop` belong into an inherent impl. A type has at most one `drop`, and it is for all instances of a generic
type: its impl must cover every type argument that the declaration of the type allows. If the destructor needs a trait,
put the bound on the type: `struct Pool[T: Name](..)`. A constructor may exist for some instances only.

### Rules for inherent impls

1. An inherent impl stands in the module that declares the type. There may be several for one type; their functions
   belong together.
2. The type is a struct, an enum, or a type made with [`ext`](ext.md) in this module. Only the standard library can
   give functions to the built-in types, such as `3.max(7)` or `text.trim()`. To add your own, make a type with `ext`,
   or declare a trait and implement it.
3. The functions are private to the module unless they are marked `pub`. They can be
   [overloaded](functions.md#overloading).

## Traits

```ebnf
trait_decl   = "trait" identifier [ generic_params ] [ ":" supertrait { "+" supertrait } ]
               "{" { trait_member } "}" ;
supertrait   = path [ type_args ] ;
trait_member = { attribute } [ "unsafe" ] type fn_name "(" [ params ] ")" [ error_clause ] ( terminator | body ) ;
```

A function without a body is *required*: every type that implements the trait must define it. A function with a body is
*provided*: it is a default that the types get for free. `Self` is the type that implements the trait.

```oof
use std.io

pub trait Shape {
    f64 .area()                                  // required method
    Self unit()                                  // required associated function
    u1 .larger_than(&Self other) {               // provided
        this.area() > other.area()
    }
}

@copy
struct Square(f64 side)

impl Shape for Square {
    f64 .area() { this.side * this.side }
    Self unit() { Square(1.0) }
}

u8 main() {
    io::println(f"{Square(2.0).larger_than(&Square::unit())}")
    0
}
```

```text
true
```

1. The names in a trait are different; its functions cannot be overloaded, and they have no type parameters of their
   own.
2. The functions are as visible as the trait, so `pub` is not written on them.
3. A provided function can use the other functions of the trait, through `this` or `Self::`.
4. A trait is not a type. A function that accepts every shape is a generic function with a *bound*,
   `u0 describe[T: Shape](T shape)`. The compiler makes a version for each type, so the call of a trait function costs
   no more than any other call. See [Generics](../types/generics.md).

### Trait impls

`impl Tr for T { .. }` implements the trait `Tr` for the type `T`:

1. It defines every required function, of the same kind (method, mutating method or associated function), with the same
   parameter types and the same return type, and `unsafe` if the trait says so.
2. Its functions may fail with fewer errors than the trait says, but not with more: with one of the enums in the
   trait's error type, or with a union of some of its members. A single type that is no enum, such as `![char]`, must be
   the trait's error type.
3. It may replace provided functions, with [`override`](#override).
4. It contains no other functions. Helpers belong into an inherent impl.
5. `pub` is not written on its functions.
6. A trait is implemented at most once for a type in the whole program.
7. It may be generic: `impl Tr for Box[T: Tr] { .. }` implements the trait for all boxes whose content implements it
   ([Generic impls](../types/generics.md#generic-impls)). Two impls that could both apply to the same type are an error,
   such as one for `Box[T]` and one for `Box[i32]`.

### Default values

The [default value](functions.md#default-values) of a parameter is written in the trait and holds for every type that
implements it. An implementation declares the parameter without it:

```oof
use std.io

trait Greeter {
    u0 .greet([]char name = "world")
}

struct Polite()

impl Greeter for Polite {
    u0 .greet([]char name) { io::println(f"Good day, {name}") }
}

u8 main() {
    Polite().greet()
    Polite().greet("Ada")
    0
}
```

```text
Good day, world
Good day, Ada
```

A default value in the implementation is an error.

### `override`

Replacing a provided function must be said explicitly, so that it does not happen by accident:

```oof,error
trait Shape {
    f64 .area()
    u1 .larger_than(&Self other) { this.area() > other.area() }
}

@copy
struct Square(f64 side)
@copy
struct Circle(f64 radius)

impl Shape for Square {
    f64 .area() { this.side * this.side }
    override u1 .larger_than(&Self other) { this.side > other.side }        // fine
}

impl Shape for Circle {
    f64 .area() { 3.14 * this.radius * this.radius }
    // error: `override` is missing
    u1 .larger_than(&Self other) { this.radius > other.radius }
}
```

`override` on a function that replaces nothing is an error too.

### Generic traits

A trait can have type parameters. The types that stand for them are written after the trait in each impl:

```oof
use std.io

trait Labeled[T: Fmt] {
    T .label()
    // `T: Fmt` makes this possible
    u0 .print_label() { io::println(f"label: {this.label()}") }
}

struct Ticket(u32 number)
struct Folder([char] name)

impl Labeled[u32] for Ticket    { u32 .label() { this.number } }
impl Labeled[[char]] for Folder { [char] .label() { this.name.clone() } }

u8 main() {
    Ticket(7).print_label()
    Folder("letters").print_label()
    0
}
```

```text
label: 7
label: letters
```

1. If a type implements the trait once, the compiler takes the types from the impl: `Ticket(7).label()` is a `u32`.
2. A type may implement the trait several times with different types. A call then chooses the impl by the types of its
   arguments, without converting them:

   ```oof
   use std.io

   enum FileErr(Missing)
   enum NetErr(Offline)

   struct Response(u32 code)

   impl FromError[FileErr] for Response {
       Self from_error(FileErr e) { discard e; Response(404) }
   }
   impl FromError[NetErr] for Response {
       Self from_error(NetErr e) { discard e; Response(503) }
   }

   u8 main() {
       io::println(f"{Response::from_error(NetErr::Offline).code}")
       0
   }
   ```

   ```text
   503
   ```

   Where nothing but the type itself could tell, such as in a `for` loop over a type with several `Iterable` impls, the
   use is an error.
3. The types must satisfy the bounds of the parameters, such as `T: Fmt` above.
4. A generic trait cannot be the bound of a type parameter, but it can be required through a
   [supertrait](#supertraits).

**Functions that return a trait.** A trait function can name a trait as its return type. Each impl then returns a type
of its own choice that implements this trait. The [iterator traits](../expr/control-flow.md#iterators) work this way:

```oof,item
pub trait Iterator[T] {
    ?T mut.next()
}

pub trait Iterable[T] {
    Iterator[T] .iter()                    // each impl chooses its own iterator type
}
```

A caller sees the type that the impl chose.

### Supertraits

A trait can require other traits, its *supertraits*:

```oof
use std.io

trait Named {
    [char] .name()
}

trait Ranked: Named {                           // whoever is `Ranked` is `Named` too
    u32 .rank()
    [char] .title() { f"{this.name()} (#{this.rank()})".to_str() }
}

struct Player([char] nick, u32 place)

impl Named for Player  { [char] .name() { this.nick.clone() } }
impl Ranked for Player { u32 .rank() { this.place } }         // needs the impl above

u0 announce[T: Ranked](&T x) {
    io::println(f"{x.name()} is {x.title()}")         // `T: Ranked` includes `Named`
}

u8 main() {
    announce(&Player("Ada", 1))
    0
}
```

```text
Ada is Ada (#1)
```

1. An impl of a trait needs impls of all its supertraits for the same type.
2. A bound includes the supertraits, and theirs. So do `this` and `Self` inside the trait.
3. Importing a trait makes the methods of its supertraits available too.
4. Traits cannot require each other in a circle.
5. A supertrait can be generic: `trait Counted: Source[u32]`. The impl of the supertrait must have exactly these types.
   Traits with functions that return a trait, such as `Iterable`, cannot be supertraits.

### Visibility of methods

To call a method of a trait as `e.m()`, the trait must be known in the module: declared there, imported with `use`, or
part of the [prelude](modules.md#name-resolution). Inside of an `impl Trait for T`, the trait is known as well. If it is not, the error message names the trait and the `use`
declaration that is missing.

### Method resolution

For a call `e.m(args)`, the compiler looks for `m`

1. in the inherent impls of the type,
2. in the traits that are known in the module and implemented for the type,
3. in the methods that the standard library gives to every type with certain traits, such as `.max` for all types that
   implement `Ord` and `Copy`.

It takes the first that it finds. If the type has none, it follows links and owners and tries again. Arrays and
growable arrays also have the methods of [slices](../types/arrays.md).

If several traits have a method `m`, the call must name the trait:

```oof,error
struct Robot(u32 id)

trait Walk { u32 .speed() }
trait Swim { u32 .speed() }
impl Walk for Robot { u32 .speed() { 5 } }
impl Swim for Robot { u32 .speed() { 2 } }

pub u32 fast(&Robot r) { r.speed() }             // error: `Walk` or `Swim`?
pub u32 slow(&Robot r) { Swim::speed(r) }        // fine
```

If the type of `e` is a type parameter, the traits of its bounds are searched, whether they are imported or not.

A method call on a link always means the value behind it: `l.clone()` clones the value, not the link.

An associated function of a trait is called through the type (`Square::unit()`), through a type parameter
(`T::unit()`), or through the trait (`Shape::unit()`), if the expected type tells which type is meant.

## Intrinsic traits

The compiler itself uses the traits `Copy`, `Affine` and `Clone`. They are known in every module.

### `Copy`

`Copy` has no functions. The types that have it are the *copy types*: passing a value on copies it instead of moving it
([Copy, move and clone](../ownership/copy-move.md)). A bound `T: Copy` allows generic code to use a value several
times.

1. Numbers, `u1`, `char`, links, raw pointers, function types, and sets of enums without payloads are copy types. So are
   arrays, optionals and tuples of copy types.
2. A struct or enum is a copy type if all its fields are, it has no destructor, and it is not declared `@affine` or
   `@linear`. If a field gives write access (`&mut T`, `[]mut T`) or is a raw pointer (`#T`, `#mut T`), it must be
   declared `@copy`.
3. Owners, growable arrays, futures, and everything that contains one are not.
4. `impl Copy for T` is an error.

### `Affine`

`Affine` has no functions either. A type has it if its values may be destroyed implicitly in every module: they may go
out of scope, be overwritten or be `discard`ed. The other types are linear, at least in some modules
([Linear structs](structs.md#linear-structs)). A bound `T: Affine` allows generic code to drop values of the type `T`.

1. Copy types are `Affine`.
2. A struct or enum that is not `@linear` is `Affine`. One that is `@linear`, or whose `@implicit` destructor
   is private, is not.
3. Owners, arrays, growable arrays and optionals are `Affine` if their content is. Futures never are.
4. The type parameters of a struct or enum without an attribute can only be replaced by `Affine` types, because its
   fields are destroyed implicitly.
5. `impl Affine for T` is an error.

### `Clone`

```oof,item
trait Clone {
    Self .clone()
}
```

`clone` makes an independent copy of a value, including the memory it owns.

1. Every copy type has `Clone`; its clone is a plain copy. It cannot be implemented by hand for these types;
   declare a type `@affine` if its `clone` has to do more.
2. An owner `*T`, a growable array `[T]` and an array `[T; N]` have it if `T` does. The clone owns new memory.
3. An optional `?T` has it if `T` is a copy type, or an owner of a type with `Clone`.
4. All other structs and enums get it with [`@impl(Clone)`](#compiler-implemented-traits) or an `impl Clone for T`.
5. `clone` cannot fail with an error.

In `[e; N]`, an element that is not a copy type is cloned for each place but the last
([Arrays](../types/arrays.md#arrays)).

## Compiler-implemented traits

For some traits, the obvious implementation goes through the fields one by one. `@impl` lets the compiler write it, for
structs and enums:

```oof
use std.io

@impl(Clone, Fmt, Eq)
enum Shape(Dot, Circle(f64 r), Label([char] text))

@copy
@impl(Fmt, Eq, Ord)
struct Version(u32 major, u32 minor)

u8 main() {
    a := Shape::Circle(1.5)
    io::println(f"{a} {a == a.clone()} {a == Shape::Dot}")

    newest := Version(1, 2).max(Version(1, 10))
    io::println(f"{newest} {Version(1, 2) < Version(2, 0)}")
    0
}
```

```text
Circle(r: 1.5) true false
Version(major: 1, minor: 10) true
```

| Trait | A struct | An enum |
|---|---|---|
| `Clone` | clones every field | clones the payload |
| `Fmt` | writes `Name(field: value, ..)` | writes the variant and its payload, `Circle(r: 1.5)` |
| `Eq` | is equal if all fields are | is equal if the variant and its payload are |
| `Ord` | the first field that differs decides | the variant declared first is smaller; for the same variant, the payload decides |
| `Hash` | hashes every field | hashes the variant and its payload |

1. Every field, or payload, must have the trait. The error message names the one that does not. For a generic type, this
   is checked for each type that is used: a `Box[T]` with `@impl(Fmt)` can be formatted if `T` can.
2. `@impl(Clone)` is not possible if a field holds a link or a slice. The copy of a link would still lead to the original
   value. Write `impl Clone` by hand.
3. A type that names a trait in `@impl` cannot also have an `impl` block for this trait, not even for some of its instances
   only (`impl Fmt for Box[T: int]`).
4. `@impl(Fmt)` accepts links as well, and writes their type instead of the value.
5. `Ord` does not include `Eq`. For `==` and `<`, name both.
6. `Hash` must be imported from `std.hash`. Together with `Eq` it makes a type a key of the
   [collections](../../../stdlib-reference/book/hash.html).
7. The compiler warns where `@impl` is not needed: `Clone` on a copy type, `Fmt` on a
   [C-like enum](enums.md#c-like-enums).
8. A trait of a library can be named in `@impl` if the library brings a [generator](annotations.md#generators) for it. For
   all other traits, write an `impl` block.

## Comparison traits

The operators `==` and `<` work on your own types if these implement the traits `Eq` and `Ord`. Both are known in every
module:

```oof,item
pub trait Eq {
    u1 .eq(&Self other)
    u1 .ne(&Self other) { !this.eq(other) }
}

pub enum Ordering(Less, Equal, Greater)

pub trait Ord {
    Ordering .cmp(&Self other)
    u1 .lt(&Self other) { this.cmp(other) == Ordering::Less }
    u1 .le(&Self other) { this.cmp(other) != Ordering::Greater }
    u1 .gt(&Self other) { this.cmp(other) == Ordering::Greater }
    u1 .ge(&Self other) { this.cmp(other) != Ordering::Less }
}
```

Often `@impl(Eq, Ord)` is enough. An implementation by hand can compare in another way:

```oof
use std.io

struct Task(u32 priority, [char] title)

impl Ord for Task {
    // the title does not matter
    Ordering .cmp(&Self other) { this.priority.cmp(&other.priority) }
}

u8 main() {
    io::println(f"{Task(1, "sleep") < Task(5, "eat")}")
    0
}
```

```text
true
```

- All types with a built-in `==` or `<` implement the traits ([Comparison](../expr/operators.md#comparison-operators)):
  numbers, `char` and raw pointers. So do arrays, growable arrays and slices, if their elements do. Text is compared
  character by character.
- An optional has `Eq` if its content does. Optionals have no order.
- Generic code that uses both `<` and `==` needs both bounds: `[T: Ord + Eq]`.

## Indexing traits

`x[k]` works on your own types if they implement `Index`, and `x[k] = v` if they also implement `IndexMut`:

```oof
use std.io

struct Matrix([f64] cells, usize cols)

impl Index[(usize, usize), f64] for Matrix {
    &f64 .index((usize, usize) at) { &this.cells[at.0 * this.cols + at.1] }
}

impl IndexMut[(usize, usize), f64] for Matrix {
    &mut f64 mut.index_mut((usize, usize) at) {
        &mut this.cells[at.0 * this.cols + at.1]
    }
}

u8 main() {
    mut m := Matrix([1.0, 2.0, 3.0, 4.0], 2)
    m[(1, 0)] += 0.5                             // calls index_mut
    io::println(f"{m[(0, 1)]} {m[(1, 0)]}")      // calls index
    0
}
```

```text
2 3.5
```

The traits are:

```oof,item
pub trait Index[K, V] {
    &V .index(K key)
}

pub trait IndexMut[K, V]: Index[K, V] {
    &mut V mut.index_mut(K key)
}
```

1. `x[k]` means `*x.index(k)`. It can be read, linked to (`&x[k]`) and used further (`x[k].f`).
2. Where the element is changed, `x[k]` means `*x.index_mut(k)`: in assignments, for `&mut x[k]`, and for calls of
   `mut.` methods. `x` must be changeable itself.
3. A type can have several kinds of keys, for example `(usize, usize)` for a cell and `usize` for a row. The type of the
   key then decides, without conversions. With only one kind, the key is converted like an argument.
4. A link to an element follows the same rules as every link that a method returns
   ([Memory safety](../hbc/index.md)).
5. `index` can have a precondition, such as `&V .index(usize i: i < this.len())`. It is then proven or checked at each
   `x[k]` ([Conditions in traits](../conditions.md#traits-and-generics)).

In the standard library, `Map` (`m[&k]`, where the key must exist) and `Deque` (`q[i]`) implement both traits. Arrays,
growable arrays and slices have [their own indexing](../types/arrays.md#indexing).

## The orphan rule

Two modules must not implement the same trait for the same type in different ways. Therefore an impl may only stand in
one of two places: the module that declares the trait, or the module that declares the type.

For a type that no module declares, such as `u32` or `?*Node`, that leaves the module of the trait. So you can implement
your own traits for all types, and all traits for your own types.

To implement a trait of another module for a type of another module, make a type of your own with [`ext`](ext.md):

```oof,error
use std.time::Instant

impl Fmt for Instant {         // error: neither `Fmt` nor `Instant` is declared here
    u0 .fmt(&mut Formatter out) { out.write(f"some time") }
}

ext std.time::Instant as Stamp

impl Fmt for Stamp {                             // fine: `Stamp` is declared here
    u0 .fmt(&mut Formatter out) { out.write(f"some time") }
}
```
