# Structs

A struct is a nominal product type: a named sequence of named fields. Every struct is one of three kinds
(*since 0.0.5*; before, the kinds were written `struct` and `class`; the defaults changed in 0.0.7):

- a **copy struct**, declared `@copy struct`, is a [copy type](../ownership/copy-move.md): assigning or passing a
  value duplicates it, and the original stays usable. It holds only copy types and has no destructor.
- a **struct** without either attribute is an *affine move type*: assigning or passing a value moves it, and the source
  is no longer usable. It may hold owners, growable arrays and other affine types, and has a
  [destructor](../ownership/lifecycle.md#destructors) that runs implicitly where a value goes out of scope.
- a **linear struct**, declared `@linear struct` (*since 0.0.7*), is a move type whose values are never destroyed
  implicitly but must be consumed explicitly, for example with `T::drop(x)`. It may hold anything, also linear
  values such as futures and owning raw pointers.

```text
struct_decl  = { attribute } [ "pub" ] "struct" identifier [ generic_params ]
               "(" [ field { "," field } [ "," ] ] ")" ;
field        = [ "pub" ] type identifier ;
```

The kind of a struct is given by the attributes `@copy` and `@linear` (*since 0.0.7*, D146; before, the prefixes
`copy struct` and, briefly, `linear struct`, which are now errors with a fix that writes the attribute on the line
above). A type is either `@copy` or `@linear`, never both (an error labelling both). Struct declarations can also be
preceded by the attribute [`@impl`](#impl). The attribute `@affine` of 0.0.5–0.0.6 was removed in 0.0.7: structs are affine
without it, and the compiler reports it with a fix that deletes it.
`generic_params` are described in [Generics](../types/generics.md). The fields are listed in parentheses, like the
parameters of the field-wise constructor `Point(1, 2)` that creates a value (see
[Construction](../ownership/lifecycle.md#construction)); there is one syntax for every product type, also for
[record variants](enums.md#sum-types) of enums.

```oof
@copy
struct Point(u32 x, u32 y)

@copy
pub struct Span(
    pub []char text,        // a link: links are copy types
    pub u32     line,
    ?&Span      parent,      // private field
)

@copy
struct Marker()         // a struct without fields

struct Node(
    i32       value,
    ?*Node    next,          // an owner: only a move type may hold one
)

@linear
struct File(i32 fd)          // linear: every `File` must be consumed explicitly
```

## Choosing the kind

| | `@copy struct` | `struct` | `@linear struct` |
|---|---|---|---|
| transfer | copied | moved | moved |
| field types | copy types only | affine types (others need a written destructor) | any type except `u0` |
| destructor | not allowed | implicit and public (provided or written) | explicit and private (provided), or written |
| going out of scope | allowed | allowed everywhere | an error: the value must be consumed |
| `Copy` / `Clone` | always both | `Clone` with `@impl(Clone)` or an `impl Clone` | the same |
| type parameters | implicitly bounded by `Copy` | implicitly bounded by `Affine` (without a written destructor) | no implicit bound |

A copy struct is the right choice for plain data (points, colors, small records of numbers and links). A type that
owns memory and may simply be forgotten (a tree, a list, a buffer) is a plain `struct`. A type whose values stand
for a resource or an obligation that must not be dropped silently (a file handle, a lock token, a ticket, a pending
request) is a `@linear struct`: the compiler then checks that every value is consumed on every path.

`class` is no longer part of the language (*since 0.0.5*). It stays reserved, and a declaration with `class` is
reported (and checked as a `struct`):

```text
error: `class` is gone: write `struct` (a move type whose values are destroyed implicitly), or `@linear struct` if
       they must be destroyed explicitly
```

## Rules

1. Field names are unique within a struct.
2. A field type must not be `u0`.
3. A struct must not contain itself, directly or through other structs, enums, optionals, or arrays stored
   inline. Containment through a link or an owner is allowed, because it stores only a pointer:

   ```oof
   @copy
   struct Bad(u32 v, ?Bad next)        // error: `Bad` contains itself (infinite size)
   @copy
   struct Item(u32 v, ?&Item next)     // ok
   struct Cell(u32 v, ?*Cell next)          // ok
   ```

4. Fields are private unless marked `pub`. See [Visibility](visibility.md).
5. Every field type of a copy struct must be a copy type: a primitive type, a link (`&T`, `&mut T`, `[]T`), a raw
   pointer, a function type, a copy struct, a copy enum (see [Enums](enums.md)), or an array or optional
   of copy types. Owners (`*T`, `[T]`), move types, futures and `sync` values are not allowed:

   ```oof
   @copy
   struct Holder(*u32 p)     // error: field `p` of the copy type `Holder` has type `*u32`, which is not a copy type
   struct Holder(*u32 p)          // ok
   ```

6. A copy struct cannot have a [destructor](../ownership/lifecycle.md#destructors): it is duplicated bit by bit, so
   there is no single value whose end a destructor could mark.
7. The type parameters of a generic copy struct are implicitly bounded by `Copy`, so every instance is a copy type
   (see [Generics](../types/generics.md#generic-structs)).
8. A struct without `@copy` is never a copy type, even if all its fields are copy types. `impl Copy` and
   `@impl(Copy)` are compile errors.
9. A struct without fields has size 0. Its single value is written `Marker()`.

Because of rules 5–7 a copy struct implements the intrinsic traits [`Copy`](traits.md#copy) and
[`Clone`](traits.md#clone) without any declaration.

## Linear structs

*Since 0.0.5* (*since 0.0.7* declared `@linear`; before, every struct without `@copy` and `@affine` was linear). A
struct declared `@linear struct` is *linear*. If its module declares no
destructor for it, the compiler provides one: an explicit, private, field-wise `u0 drop(Self self) {}`. Every value
must then be consumed on every path:

- by `T::drop(x)` inside the declaring module (the destructor of a linear struct is always private, see below),
- by another consuming function: any function that takes the value by value (e.g. a `pub u0 close(File f)` of the
  module, which outside of it is the only way to get rid of a `File`),
- by moving it away (returning it, storing it in a field or a growable array, passing it to a context), or
- by moving its fields out (unpacking `fd, buf := f`, or moving fields one by one where they are visible): the
  provided destructor only destroys the fields, so a value without fields left needs no destruction.

Letting a value go out of scope, `discard`, overwriting it, or destroying it as part of another value is a compile
error, which names the consuming functions visible there (see [Destructors](../ownership/lifecycle.md#destructors)):
the type's own ones (outside the declaring module only the public ones, so a private destructor like the one of
`std.process::Child` is never suggested) and, *since 0.0.9-preview*, the functions of the current module that take
the value, except the function the error is in; where no consuming function is visible, the error explains how the
value can leave the scope instead. Calling the private destructor outside the declaring module (`f->drop()`,
`File::drop(f)`) is a compile error as well: it names the same consuming functions and hints at passing the value to
one of them (*since 0.0.9-preview*; before, it was reported as an ordinary private function).

```oof
@linear
struct File(i32 fd)

impl File {
    pub Self open(i32 fd) { Self(fd) }
    pub u0 close(File f) { File::drop(f) }   // consuming: the only way to end a `File` outside this module
}

u8 main() {
    f := File::open(3)
    g := File::open(4)
    File::close(f)
    0
}   // error: value of linear type `File` must be consumed: call `File::close` or `File::drop`
```

The provided destructor destroys the fields implicitly, so each field must be affine in the declaring module.
A field of a linear type (or one that stores a linear value, such as a future) is a compile error that names every
such field; such a struct writes its own destructor, which consumes those fields:

```oof
@linear
struct Lease(i32 id)
@linear
struct Worker(Lease lease, i32 hours)  // error: the provided destructor of `Worker` cannot destroy field `lease`

@linear
struct Shift(Lease lease, i32 hours)
impl Shift {
    u0 drop(Self self) { Lease::drop(self.lease) }   // explicit: consumes `self`, may move its fields out
}

@linear
struct Pool(?Lease idle)
impl Pool {
    u0 drop(Self self) {
        idle, .. := self                             // unpacking consumes `self` and moves the field out
        if some(l) = idle { Lease::drop(l) }
    }
}
```

Unpacking `f, .. := self` is the general way to take the linear fields out: it consumes `self` whatever the fields
are. `self.f` moves a field out too, but for an optional field it only takes the payload and leaves `none` behind,
so `self` itself is still to be consumed.

A written destructor without `@implicit` is explicit as well: it replaces the provided one, and the struct stays
linear. A private `@implicit u0 drop(..)` makes a linear struct affine inside its module (and linear outside of it).
The destructor of a linear struct is never `pub` (*since 0.0.9-preview*; before, only an `@implicit pub` one was an
error): a public destructor would let every module destroy the values, by `x->drop()` if it is explicit and
implicitly if it is `@implicit`, so `@linear` would gain nothing over an affine type. The error labels the `pub` and
the `@linear` and fixes it by removing `pub`: the module then offers public consuming functions instead, such as
`pub u0 close(Self self) { Self::drop(self) }`. For an `@implicit` destructor the other fix removes `@linear`, which
makes the struct affine everywhere (see [Destructors](../ownership/lifecycle.md#destructors)). The type parameters of a linear struct have no implicit bound,
so a generic linear struct may hold linear values; its provided destructor is then rejected for the instances whose
fields it cannot destroy.

### Linear through a type parameter

*Since 0.0.9* (Q98b). A generic wrapper is often exactly as linear as what it wraps: a buffered reader of a linear
source must be consumed (it owns the source), a buffered reader of standard input, a file or a socket need not.
`@linear(R)` declares that: the struct is linear for the instances whose argument for `R` is linear, and affine for
the others.

```oof
@linear(R)
pub struct BufReader[R: Read](R inner, [u8] buf, usize pos, usize filled)

u0 lines() {
    mut r := BufReader(io::stdin())     // `Reader` is affine, so is `BufReader[Reader]`: it may go out of scope
    ..
}

@linear
struct Tape(..)                         // a source that must be handed back
impl Read for Tape { .. }

Tape scan(Tape t) !IoErr {
    mut r := BufReader(t)               // linear like the `Tape`: must be consumed, here by `into_inner`
    ..
    r->into_inner()
}
```

1. The arguments name type parameters of the struct (several are allowed: linear if any of them is). The other
   type parameters keep the implicit `Affine` bound of an affine struct.
2. The struct is declared affine otherwise: it has no destructor (one is a compile error), and its values are
   destroyed field by field where they may be destroyed. An instance with a linear argument is linear because a
   field of it is: dropping it is the usual error, which names the linear value it stores and hints at a function
   that takes the wrapper by value and gives the value back.
3. The fields that depend on the named parameters are checked for each instance; the others must be affine.
4. At an error exit an instance is given up field by field, so a `BufReader[Tape]` gives up its `Tape` by the
   tape's [error-path destructor](../errors.md#error-path-destructors) if it has one.
5. `@linear(R)` works for enums too.

## Affine structs

*Since 0.0.5* (*since 0.0.7* without an attribute; before, declared `@affine`). The values of a struct declared without
`@copy` and `@linear` may be destroyed implicitly *everywhere*: they may go out of scope, be overwritten or
`discard`ed, and be destroyed as part of other values.

1. Without a written destructor, the compiler provides an implicit, public, field-wise destructor. Every field type
   must then be affine everywhere: a copy type, an affine struct or enum, a type with an `@implicit pub` destructor,
   or an owner, growable array, array or optional of affine types. Otherwise the compiler reports the struct, naming
   each field that is not affine, with a fix that declares it `@linear` (or write a destructor, rule 2). A field
   holding an owning raw pointer `#own T` is never affine: only code the programmer writes can free it. The type
   parameters of such a struct are implicitly bounded by
   [`Affine`](traits.md#affine), so that the provided destructor can destroy the fields of every instance; the bound is
   implied in impl headers and signatures that apply the struct to type parameters, as for copy structs.
2. With a written destructor, it must be `@implicit pub u0 drop(Self self)`. It consumes the fields that are not
   affine; the fields left at its end are destroyed implicitly after it returns, so leaving a linear one there is a
   compile error. An `@implicit` destructor runs on a copy of the destroyed value, so it can only *take* optional
   fields out of `self` (leaving `none`); a linear field of an affine struct is therefore declared optional:

   ```oof
   struct Worker(i32 id, ?Future[i32] job)

   impl Worker {
       @implicit pub u0 drop(Self self) {
           if some(p) = self.job { discard p->join() }   // joined when the worker goes out of scope
       }
   }
   ```

3. An explicit destructor (no `@implicit`) or a private `@implicit` destructor on an affine struct is a compile
   error: the struct promises implicit destruction everywhere. A struct that is affine only inside its module is
   declared `@linear` and has a private `@implicit` destructor.

## Layout

The fields of a struct are stored in declaration order. Each field is placed at the lowest offset that is a
multiple of its alignment and does not overlap earlier fields. The size of the struct is rounded up to a multiple
of its alignment, which is the largest alignment of its fields (1 for a struct without fields). This is the layout
of the equivalent C struct, for both kinds. Structs can be shared with C code through raw pointers. Passing them by
value to [extern](extern.md) functions is not supported yet.

*Preview (D191).* The equivalence covers every field type, because no value carries
metadata of the memory-safety checks ([Runtime checks](../hbc/runtime-checks.md#where-the-metadata-lives)):

| Field type | In the C struct |
|---|---|
| integers, floats, `u1`, `char` | the C type of the same size |
| owner `*T`, link `&T` / `&mut T`, raw pointer `#T` | `T *` |
| `?*T`, `?&T` | `T *`, null for `none` |
| slice `[]T`; `?[]T` | `struct { T *ptr; uint64_t len; }`; `ptr` is null for `none` |
| growable array `[T]` | `struct { void *data; uint64_t len; uint64_t cap; }` |
| array `[T; N]` | `struct { T a[N]; }` |
| another struct | that struct, inline |
| other optionals `?T` | `struct { bool some; T val; }` |
| `sync T` | `T` |

A field may carry a condition after its name (*since 0.2.0, preview*, D240): an invariant of every value of the struct
that every construction and every write of the field must establish, and that every read may use as a fact (see
[Conditions on struct fields](../conditions.md#conditions-on-struct-fields)):

```oof
@copy
struct Range(u32 lo, u32 hi: lo < hi)    // `Range(5, 3)` is an error; `r.hi - r.lo` is known to be positive
```

A heap object is an allocation of exactly the size of its type, and the address an owner or link holds is the
address of the object's first field. (With `--metadata=header`, and in the released versions, a counted link is two
words, a slice three, and heap objects that need metadata are preceded by a header.)

## Field access

`e.f` denotes field `f` of the struct value `e`. If `e` is a link (`&T`, `&mut T`) or an owner (`*T`, `*mut T`) to a
struct, it is dereferenced automatically, repeatedly if necessary. `e.f` is a *place*:

- it can be read (copying a copy-type field, or moving a move-type field out of a tracked place, see
  [Copy, move and clone](../ownership/copy-move.md#transfers)),
- it can be assigned if `e` is a mutable place,
- it can be linked to (`&e.f`, `&mut e.f`; not mutably if a [field condition](../conditions.md#conditions-on-struct-fields)
  reads `f`).

A place is *mutable* if it is a variable declared `mut`, a field or element of a mutable place, the target of a
`&mut` link, or the target of an owner `*mut T` that is not frozen (see
[Mutable places](../expr/index.md#mutable-places)).
If `e` is frozen (reached through a read-only owner `*T` or an immutable link), a link field `f` of type `&mut U` reads
as `&U`, and through a read-only owner an owner field of type `*mut U` as `*U`.

```oof
mut p := Point(1, 2)
p.x = 5
&mut u32 rx = &mut p.x

q := Point(3, 4)
q.x = 0       // error: `q` is not mutable
```

## Constructors

### The field-wise constructor

Every struct `T` has a synthesized *field-wise constructor* with one parameter per field, in declaration order. Each
parameter has the field's type and name. It is called like a function named `T`, with positional or named
arguments (see [Calls](../expr/calls.md)):

```oof
a := Point(1, 2)
b := Point(y: 2, x: 1)           // same value
mut c := new Point(1, 2)         // *mut Point, constructed in a new heap allocation
```

The field-wise constructor can be called inside the declaring module, and in other modules only if the type and all
its fields are `pub` (see [Visibility](visibility.md#construction)). An `init` with the field types replaces it
(see [User-defined constructors](#user-defined-constructors), rule 4).

### User-defined constructors

*Since 0.0.2.* A struct can declare further constructors: associated functions named `init` in an inherent
`impl` of the type, returning `Self`, with any visibility and optionally an error clause (*preview:* enums
declare them the same way, see [Enums](enums.md#constructors)):

```text
init_decl = { attribute } [ "pub" ] "Self" "init" "(" [ params ] ")" [ error_clause ] block ;
```

```oof
@copy
struct Point(i32 x, i32 y)

impl Point {
    pub Self init(i32 xy) { Self(xy, xy) }                 // a point on the diagonal
    pub Self init(u1 unit) { if unit { Self(1, 1) } else { Self(0, 0) } }
}

d := Point(7)          // calls init(i32)
e := Point(true)       // calls init(u1)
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
4. *Since 0.0.7 (D140).* An `init` whose parameter types are the field types, in order, *replaces* the field-wise
   constructor: every call `T(..)` — with positional or named arguments, `new T(..)`, also in the type's own
   module — calls that `init`, so it can validate or normalise its arguments. Inside the impls of the type,
   `Self(..)` still denotes the field-wise constructor, which the `init` uses to build the value. A call `T(..)`
   inside that `init` would call it again; the compiler warns and suggests `Self(..)`. (Before 0.0.7 such an
   `init` was a compile error.)

   ```oof
   @copy
   pub struct Vec2(i32 x, i32 y)          // private fields

   impl Vec2 {
       pub Self init(i32 x, i32 y) { Self(abs(x), abs(y)) }   // replaces the field-wise constructor
   }

   v := Vec2(-1, 2)        // in any module: calls init, v is Vec2(1, 2)
   ```
5. A constructor with an error clause (`Self init(..) !E`) is fallible. Like every call of a fallible function,
   `T(args)` must then be handled with `!`, `!!` or `catch` (see [Error handling](../errors.md)). Since nothing has
   been constructed when it fails, failure needs no cleanup beyond the values `init` itself created.
6. `init` is only reachable through its type. `T::init(..)`, the function value `T::init`, and the method call
   `p.init(..)` are compile errors.
7. `new T(args)` with an `init` evaluates the call and moves its result into the new allocation (see
   [Construction](../ownership/lifecycle.md#construction)).

```oof
@copy
enum AmountErr(NEGATIVE_CENTS)

pub struct Account(i64 cents)   // private field: only `init` builds an account elsewhere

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

*Since 0.0.14* (D224). A constructor with exactly one parameter can be marked `@implicit`. It then also defines an
implicit conversion from the parameter type to the struct type where the target type is known (see [Implicit
constructors](../types/conversions.md#implicit-constructors) for the rules):

```oof
@copy
struct Celsius(f64 degrees)
impl Celsius {
    @implicit pub Self init(f64 c) { Self(c) }
}

Celsius t = 36.6      // calls init(f64)
t2 := Celsius(37.0)   // the explicit call works as well
```

Conversions are never chained, and several fitting implicit constructors are an error, not a choice.

## Attributes

### `@affine` (removed)

*0.0.5–0.0.6.* Made a struct without `@copy` affine everywhere. Since 0.0.7 structs and enums are affine unless
declared `@linear`; `@affine` is a compile error with a fix that deletes it.

### `@impl`

`@impl(Trait, ...)` asks the compiler to implement the listed traits for the struct (see
[Traits](traits.md#compiler-implemented-traits)). Currently the compiler can implement `Clone` and (*since 0.0.7*)
`Fmt`, which formats the struct as `Point(x: 1, y: -2)` (see [Formatting](../expr/format.md)), and `Eq`, which
compares the fields in order with `==`, `Hash` (*since 0.0.8*), and `Ord` (*since 0.0.16*), which orders the values
lexicographically by their fields in declaration order (`<`, `.max`; see
[Compiler-implemented traits](traits.md#compiler-implemented-traits)). A field of a sequence type, text included,
implements `Eq` and `Ord` when its elements do (*since 0.0.16*). For `Fmt` every field must be formattable (*preview*: raw pointers too, as
their address), an optional or owner of a formattable type, or a link: owned objects are written completely, links only as `&Node` (*D156*), so a doubly
linked `struct Node(u32 v, ?*mut Node next, ?&mut Node prev)` can declare `@impl(Fmt)` (see
[Links and owners in a derived `Fmt`](../expr/format.md#links-and-owners-in-a-derived-fmt)). Enums take `@impl` as well ([Enums](enums.md#sum-types)).
`@impl(Clone)` synthesizes a field-wise clone, `Self .clone()` returning `Self(f1.clone(), ..., fn.clone())`. It is
allowed only if every field type is a copy type or implements `Clone`; otherwise the compiler reports each
offending field. An owner `*T` and a growable array `[T]` are `Clone` if `T` is (cloning allocates new storage).
A copy struct implements `Copy` and `Clone` already, so `@impl(Copy)` and `@impl(Clone)` on it are redundant, and
the compiler warns.

```oof
@impl(Clone)
struct Tree(i32 value, ?*Tree left, ?*Tree right, [i32] tags)

struct Handle(i32 fd)
@impl(Clone)
struct Pair(Handle a, Handle b)   // error: field `a` of type `Handle` does not implement `Clone`
```

A struct that declares `@impl(Clone)` cannot also implement `Clone` with an `impl` block.

**Generic structs.** On a generic struct, `@impl(Tr)` implements `Tr` for the instances whose fields implement it:
`@impl(Fmt) struct Box[T](T x)` covers `Box[i32]`, but not `Box[S]` for an `S` without `Fmt`. Using such an instance
where `Tr` is needed (`{b}`, `b == c`, `b.clone()`, a bound `T: Eq`, the key of a map) is an error that names the
reason, `` `@impl(Fmt)` of `Box` covers only the instances whose fields implement `Fmt`; field `x` of `Box[S]` has
type `S`, which does not ``, with labels at the `@impl` argument and the field; the fix is to implement `Tr` for `S`.
A field whose type cannot implement `Tr` for *any* type arguments makes the request useless and is an error at the
declaration (*preview*), labelling the field and the `@impl` argument: an owning raw pointer `#own T` is never
`Clone` (a copy of the pointer would be a second owner), so `@impl(Clone)` on `struct Vector[T](#own T buf, ..)` is
rejected, and the hint shows the impl to write by hand instead (see [Generic impls](../types/generics.md#generic-impls)):

```oof
@impl(Fmt) @linear                       // fine: a raw pointer is written as its address
struct Vector[T](#own T buf, usize cap, usize len)
// io::println(v) writes `Vector(buf: 0x55d0082b5310, cap: 8, len: 4)`

impl Clone for Vector[T: Clone] {        // instead of `@impl(Clone)`: allocate a new buffer, clone the elements
    Self .clone() { .. }
}
```

*Since 0.0.7.* `@impl(Clone)` is an error for a struct with a field that holds a link or a slice (`&T`, `&mut T`,
`[]T`), also inside an optional, an array or an inline struct or enum. A field-wise copy of a link still points into
the original value — a cloned list node's `prev` would link into the old list — and copying a `&mut` link out of
the read-only `&Self` of `clone` would give write access to what it links. The error is reported at `Clone` in the
attribute and labels every such field; a type that needs `Clone` implements it by hand, rebuilding its links.

```oof
@impl(Clone)                              // error: `Clone` cannot be implemented for `Node`: it has fields that
struct Node(u32 value, ?*mut Node next, ?&mut Node prev)   //  hold links (`prev`)
```

## Methods and destructors

Methods, associated functions, and implementations of traits are declared in `impl` blocks. See
[Traits and implementations](traits.md). Destructors are described in
[Object lifecycle](../ownership/lifecycle.md#destructors); a copy struct cannot have one (rule 6).
