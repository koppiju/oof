# Structs

A struct combines several values, its *fields*, into one type:

```oof
use std.io

@copy
struct Point(i32 x, i32 y)

struct Player([char] name, Point position)

impl Player {
    u0 mut.move_by(i32 dx, i32 dy) {
        this.position.x += dx
        this.position.y += dy
    }
}

u8 main() {
    // fields are given in the order of the declaration
    mut p := Player("Ada", Point(0, 0))
    p.move_by(2, 3)
    io::println(f"{p.name} is at {p.position.x}, {p.position.y}")
    0
}
```

```text
Ada is at 2, 3
```

```ebnf
struct_decl = { attribute } [ "pub" ] "struct" identifier [ generic_params ]
              "(" [ field { "," field } [ "," ] ] ")" ;
field       = { attribute } [ "pub" ] ( type | nested_type ) identifier [ ":" condition ] [ "=" expression ] ;
nested_type = ( "struct" | "enum" ) identifier "(" .. ")" ;      (* like the declarations of structs and enums *)
```

Functions of a struct, such as `move_by`, are written in an [`impl` block](traits.md). Structs with type parameters are
described under [Generics](../types/generics.md#generic-structs).

## Choosing the kind

There are three kinds of structs. They differ in what happens when a value is passed on, and when it is no longer
needed:

| | `@copy struct` | `@affine struct` | `@linear struct` |
|---|---|---|---|
| passing a value on | copies it | moves it: the old variable cannot be used any more | moves it |
| going out of scope | nothing happens | the value is destroyed: its memory is freed, its [destructor](../ownership/lifecycle.md#destructors) runs | is an error: the value must be used up |
| what the fields can be | copy types only | everything that may be destroyed implicitly | everything |
| typical use | points, colors, small records | lists, buffers, trees | file handles, tickets, open requests |

- **`struct`** without an attribute is the usual choice. It is a copy type if all its fields can be copied and it has no
  destructor, and otherwise *affine*: a value can be used up once, or simply be forgotten.
- **`@copy struct`** is for plain data. Copying it copies its bits, so it cannot own memory. The attribute makes sure that
  the struct can be copied, also after a later change.
- **`@affine struct`** is for values that must not be copied although their fields could be, such as a ticket with a
  number.
- **`@linear struct`** is for values that nobody may forget. The compiler checks that every value is used up on
  every path (see [Linear structs](#linear-structs)).

How values are copied and moved is explained in [Copy, move and clone](../ownership/copy-move.md).

## Rules

1. The names of the fields are different, and no field has the type `u0`.
2. Fields are private to the module unless they are marked `pub` ([Visibility](visibility.md)).
3. A struct cannot contain itself, since it would be infinitely large. It can hold an owner of, or a link to, a value of
   its own type:

   ```oof,error
   struct Tree(u32 value, ?Tree child)          // error: `Tree` contains itself
   struct List(u32 value, ?*List next)          // fine: an owner of another `List`
   ```

4. The fields of a copy struct have copy types: numbers, `u1`, `char`, links, raw pointers, function types, copy
   structs and enums, and arrays, optionals and tuples of these. Owners (`*T`) and growable arrays (`[T]`) are not copy
   types:

   ```oof,error
   @copy
   struct Holder(*u32 value)                    // error: `*u32` is not a copy type
   ```

5. A copy struct cannot have a destructor: there may be many copies of a value, so none of them is its end.
6. A struct without an attribute is copied if rules 4 and 5 allow it and no field gives write access
   (`&mut T`, `[]mut T`) or is a raw pointer (`#T`, `#mut T`). `@affine` and `@linear` structs are never copied ([Copy](../ownership/copy-move.md#copy)).
   A struct has at most one of the three attributes.
7. A struct may have no fields: `struct Marker()`. Its only value is `Marker()`.

A field may have a condition that holds for every value of the struct
([Conditions on struct fields](../conditions.md#conditions-on-struct-fields)):

```oof,error
@copy
struct Span(u32 lo, u32 hi: lo <= hi)

pub u32 length(Span s) { s.hi - s.lo }          // cannot fail: `lo <= hi` is known

pub Span wrong() { Span(5, 3) }                 // error: the condition does not hold
```

## Field access

`e.f` is the field `f` of `e`. If `e` is a link or an owner of a struct, it is followed automatically, so `p.x` works
for a `Point`, a `&Point` and a `*Point` alike.

A field can be read, linked to with `&e.f`, and written if `e` may be changed:

```oof,error
@copy
struct Point(i32 x, i32 y)

u8 main() {
    mut p := Point(1, 2)
    p.x = 5
    link := &mut p.y
    *link = 6

    q := Point(3, 4)
    q.x = 0                                     // error: `q` is not declared `mut`

    if p.x + p.y + q.x == 14 { 0 } else { 1 }
}
```

`e` may be changed if it is a variable declared `mut`, a field or element of something that may be changed, or the
target of a `&mut` link or a `*mut` owner ([Mutable places](../expr/index.md#mutable-places)). A read-only link `&T` or
owner `*T` *freezes* everything that is reached through it: a field of type `&mut U` can then only be read through,
like a `&U`.

Reading a field that is not a copy type moves its value out of the struct
([Transfers](../ownership/copy-move.md#transfers)).

## Types declared inside a struct

A struct or an enum that belongs to one struct can be declared right where the struct uses it, as the type of a field:

```oof
use std.io

@impl(Fmt)
pub struct LexerErr(
    @copy
    pub enum Kind(INVALID_TOKEN, UNEXPECTED_EOF) kind,
    pub usize location,
)

impl LexerErr::Kind {
    pub u1 .is_fatal() { *this == UNEXPECTED_EOF }
}

impl LexerErr {
    pub Self at_end(usize length) { Self(Kind::UNEXPECTED_EOF, length) }
}

u8 main() {
    a := LexerErr(LexerErr::Kind::INVALID_TOKEN, 12)
    b := LexerErr(Kind::INVALID_TOKEN, 12)          // the field says which `Kind` is meant
    c := LexerErr(INVALID_TOKEN, 12)                // and which enum the variant belongs to
    LexerErr::Kind kind = LexerErr::at_end(80).kind
    io::println(f"{a} {b.kind == c.kind} {kind.is_fatal()}")
    0
}
```

```text
LexerErr(kind: INVALID_TOKEN, location: 12) true true
```

The type is an ordinary type with the name `LexerErr::Kind`. It can be used everywhere, and it can have its own `impl`
blocks.

1. **Names.** Inside `LexerErr`, that is, in its list of fields and in its `impl` blocks, `Kind` alone names the type.
   Elsewhere, `Kind` is enough where a value of this type is expected. If something else with the name `Kind` is in
   scope there, that one is meant.
2. **Visibility.** The field and its type share one `pub`. Without it, both are private to the module.
3. **Importing.** `use src.lexer::LexerErr::Kind` makes the type known as `Kind` in another module.
4. **Place.** Only the type of a field can be declared like this, not a part of it: in `[struct Item(u32 id)] items`,
   `Item` must be declared outside of the struct. Types may be nested deeper: a field of `Kind` could declare a type as
   well.
5. **Attributes** such as `@copy` stand before the declaration and before its `pub`, on the same line or on lines of
   their own.
6. **Conflicts.** The struct cannot have a function with the name of the type, and the type cannot have the name of a
   struct around it or of one of its type parameters.
7. **`@impl`** of the struct also covers the types declared inside it, at every depth. In the example, `LexerErr::Kind`
   and `LexerErr` can both be formatted. If the inner type implements a trait itself, only its own implementation is
   used. This also holds if that implementation is for some type arguments only: with an `impl Fmt for Tree[u8]::Node`,
   a `Tree[u32]::Node` cannot be formatted, although `Tree` has `@impl(Fmt)`. Its own `@impl` can add further traits. All other attributes, and `@impl` with a trait that a
   [generator](annotations.md#generators) implements, apply to the outer struct alone.

A type declared inside a generic struct has all type parameters of that struct, even those it does not use. The type
arguments stand after the name of the struct:

```oof
use std.io

struct Tree[T](struct Node(T value, usize depth) root)

impl Tree[T]::Node {
    pub usize .level() { this.depth }
}

u8 main() {
    n := Tree[u32]::Node(7, 0)
    m := Tree::Node(7u32, 1)                        // `T` is inferred
    io::println(f"{n.value + m.value} {m.level()}")
    0
}
```

```text
14 1
```

Inside of `Tree`, `Node` means `Tree[T]::Node`. `Tree[u32]::Node` and `Tree[u8]::Node` are different types.

Declare a type inside a struct if it only makes sense together with it. If several structs use the type, declare it on
its own.

## Constructors

### The field-wise constructor

Every struct has a constructor that takes one value per field. It is called by the name of the struct, with the values
in order or by name. With `new`, the value is created on the heap and the result is an owner:

```oof
use std.io

@copy
struct Point(i32 x, i32 y)

u8 main() {
    a := Point(1, 2)
    b := Point(y: 2, x: 1)                      // the same value
    c := new Point(1, 2)                        // an owner, `*mut Point`
    io::println(f"{a.x + b.x + c.x}")
    0
}
```

```text
3
```

Other modules can use this constructor only if the struct and all its fields are public
([Construction](visibility.md#construction)).

### Default values

A field can have a default value, written after `=`. It is the value of the argument if a call of the field-wise
constructor leaves it out:

```oof
use std.io

@impl(Fmt)
struct Window([]char title, u32 width = 800, u32 height = 600)

u8 main() {
    io::println(f"{Window("Editor")}")
    io::println(f"{Window("Log", height: 200)}")
    0
}
```

```text
Window(title: Editor, width: 800, height: 600)
Window(title: Log, width: 800, height: 200)
```

If all fields have default values, `Point()` creates a value. The rules are those of the
[default values of parameters](functions.md#default-values): the expression is computed for every new value, it cannot use the
other fields, and a [condition](../conditions.md#conditions-on-struct-fields) of the field stands before it.

The default values only serve this constructor. A user-defined constructor gives its own parameters default values, and
patterns still name the fields as before.

### User-defined constructors

A struct can have more constructors: functions named `init` that return `Self`, the struct's own type. They are called
by the name of the struct as well, and the arguments decide which one runs:

```oof
use std.io

@copy
struct Point(i32 x, i32 y)

impl Point {
    pub Self init(i32 both) { Self(both, both) }
    pub Self init(u1 unit) { if unit { Self(1, 1) } else { Self(0, 0) } }
}

u8 main() {
    a := Point(7)                               // init(i32)
    b := Point(true)                            // init(u1)
    c := Point(1, 2)                            // the field-wise constructor
    io::println(f"{a.x} {b.x} {c.x}")
    0
}
```

```text
7 1 1
```

```ebnf
init_decl = { attribute } [ "pub" ] "Self" "init" "(" [ params ] ")" [ error_clause ] block ;
```

1. In the `impl` blocks of the struct, `Self(..)` always means the field-wise constructor. An `init` uses it to build
   the value. There is no half-built value before that, and so no `this` in a constructor. In another module, an `impl` of
   a trait for the struct can use `Self(..)` only if the field-wise constructor is
   [visible there](visibility.md#construction) and not replaced (rule 4).
2. `T(..)` chooses among all constructors that are visible at the call, by the rules of
   [overload resolution](../expr/calls.md#overload-resolution). Names of arguments help to choose: `Point(both: 7)`.
3. All `init` of a type have different parameter types and the same visibility.
4. An `init` that takes exactly the field types *replaces* the field-wise constructor. It can check or change the values,
   and nobody can go around it, except `Self(..)` in the `impl` blocks in the module of the type:

   ```oof
   use std.io

   @copy
   struct Fraction(i32 num, i32 den)

   impl Fraction {
       pub Self init(i32 num, i32 den) {
            if den < 0 { Self(-num, -den) } else { Self(num, den) }
        }
   }

   u8 main() {
       f := Fraction(1, -2)                      // the denominator becomes positive
       io::println(f"{f.num}/{f.den}")
       0
   }
   ```

   ```text
   -1/2
   ```

   An `init` in an `impl` for some instances of a generic type replaces the constructor of these instances. Generic code
   that may be used for one of them cannot call the field-wise constructor, because it would go around the `init`:

   ```oof,error
   @copy
   struct Sorted[T: Copy](T low, T high)

   impl Sorted[i32] {
       pub Self init(i32 low, i32 high) { if low <= high { Self(low, high) } else { Self(high, low) } }
   }

   pub Sorted[u8] bytes(u8 a, u8 b) { Sorted[u8](a, b) }              // fine: `Sorted[u8]` has no `init`
   pub Sorted[T] both[T: Copy](T a, T b) { Sorted[T](a, b) }          // error: `T` may be `i32`
   ```

5. A constructor can fail. It then has an error clause, and a call is handled like that of every function that can fail
   ([Error handling](../errors.md)):

   ```oof
   use std.io

   enum AmountErr(NegativeCents)

   pub struct Account(i64 cents)

   impl Account {
       pub Self init(i64 euros, i64 cents) !AmountErr {
           if cents < 0 { oof::NegativeCents }
           Self(euros * 100 + cents)
       }
   }

   u8 main() {
       a := Account(3, 50)!!                       // panics if it fails
       b := Account(1, -1) catch Account(0, 0)!!   // handles the error
       io::println(f"{a.cents} {b.cents}")
       0
   }
   ```

   ```text
   350 0
   ```

6. `init` cannot be called by its name; `T::init(..)` is an error.

### Implicit constructors

A constructor with one parameter can be marked `@implicit`. Then a value of the parameter's type is converted without
writing the constructor, wherever the struct is expected:

```oof
use std.io

@copy
struct Celsius(f64 degrees)

impl Celsius {
    @implicit pub Self init(f64 c) { Self(c) }
}

u0 show(Celsius t) { io::println(f"{t.degrees} degrees") }

u8 main() {
    Celsius t = 36.5                             // calls init(f64)
    show(t)
    show(20.0)
    0
}
```

```text
36.5 degrees
20 degrees
```

The rules are described under [Conversions](../types/conversions.md#implicit-constructors).

## Affine structs

A struct is *affine* if it is declared `@affine`, or has no attribute and is no copy type. Its values may be destroyed
implicitly, wherever they go out of scope, are overwritten or are part of another value that is destroyed.

If the struct has no destructor of its own, destroying a value destroys its fields one after the other. So every field
must allow that. A field of a linear type does not, and neither does an owning raw pointer (`#own T`), which only the
program itself can free:

```oof,error
@linear
struct Lease(i32 id)

// error: `lease` cannot be destroyed implicitly
struct Worker(Lease lease, i32 hours)
```

Such a struct is either declared `@linear` itself or has a destructor that uses up these fields. The destructor of an
affine struct is always `@implicit pub`:

```oof
use std.io

@linear
struct Lease(i32 id)

struct Worker(Lease lease, i32 hours)

impl Worker {
    @implicit pub u0 drop(Self self) {
        lease, .. := self                        // takes the value apart
        io::println(f"returns lease {lease.id}")
        Lease::drop(lease)
    }
}

u8 main() {
    w := Worker(Lease(7), 40)
    io::println(f"{w.hours} hours")
    0
}                                                // `w` is destroyed here
```

```text
40 hours
returns lease 7
```

Such a destructor either takes the whole value apart, as here, or it takes values out of *optional* fields
(`if some(l) = self.lease { .. }`), which leaves `none` behind. It cannot move a single other field out of `self`,
because the remaining fields are destroyed after it. The details are in
[Destructors](../ownership/lifecycle.md#destructors).

The type parameters of a generic affine struct can only be replaced by affine types ([`Affine`](traits.md#affine)).

## Linear structs

The values of a struct declared `@linear` must be *used up* explicitly. The compiler checks this on every path of the
program, so a file that nobody closes, or a request that nobody answers, is a compile error:

```oof,error
@linear
struct File(i32 fd)

impl File {
    pub Self open(i32 fd) { Self(fd) }
    pub u0 close(Self self) { File::drop(self) }
}

u8 main() {
    f := File::open(3)
    g := File::open(4)                           // error: `g` is not used up
    f->close()
    0
}
```

A value is used up

- by passing it to a function that takes it by value, such as `File::close` (written `f->close()`, a
  [move call](../expr/calls.md#move-calls)),
- by moving it to somewhere else: returning it, or storing it in a field or an array,
- by taking it apart where its fields are visible: `fd, .. := f` ([Unpacking](../expr/blocks.md#unpacking)), or
- by its destructor, `File::drop(f)`.

Letting the value go out of scope, `discard`, and overwriting it are errors. The error message names the functions that
could use it up.

**The destructor.** The compiler provides `u0 drop(Self self)`, which destroys the fields. It is *explicit*, that is, it
runs only when it is called, and it is private. Outside the module, a value therefore ends only in the functions that
the module offers, such as `close`. This is the purpose of a linear type, so its destructor can never be `pub`.

**Fields of linear types.** The provided destructor cannot destroy a field that is linear itself. The struct then needs
a destructor that uses up this field:

```oof
@linear
struct Lease(i32 id)

@linear
struct Shift(Lease lease, i32 hours)

impl Shift {
    u0 drop(Self self) { Lease::drop(self.lease) }
}

@linear
struct Pool(?Lease idle)

impl Pool {
    u0 drop(Self self) {
        idle, .. := self                         // takes `self` apart
        if some(l) = idle { Lease::drop(l) }
    }
}
```

`self.lease` moves the field out. For an *optional* field this would only take the value and leave `none` behind, so
`self` would still have to be used up. That is why `Pool` takes `self` apart.

A private `@implicit` destructor is a middle way: inside its module, the values are destroyed implicitly, everywhere
else they are linear.

### Linear through a type parameter

A wrapper is often as linear as what it wraps. A buffered reader of a source that must be handed back must be used up
as well; a buffered reader of standard input need not. `@linear(R)` says exactly that: the struct is linear if the type
that stands for `R` is linear, and affine otherwise.

```oof
use std.io

@linear
struct Tape(u32 length)                          // must be handed back

@linear(R)
struct Reader[R](R source, u32 position)

impl Reader[R] {
    pub R into_source(Self self) { source, .. := self; source }
}

u8 main() {
    numbers := Reader([1, 2, 3], 0)              // may go out of scope
    tapes := Reader(Tape(60), 0)                 // must be used up
    tape := tapes->into_source()
    io::println(f"{numbers.position} {tape.length}")
    Tape::drop(tape)
    0
}
```

```text
0 60
```

1. Several parameters may be named. The struct is linear if one of them is.
2. The struct has no destructor of its own; its values are destroyed field by field.
3. The type parameters that are not named can only be replaced by affine types.
4. Where an error leaves a function and gives up such a value, the
   [error-path destructor](../errors.md#error-path-destructors) of the linear field runs, if it has one.
5. The attribute works for enums as well.

## `@impl`

`@impl(Trait, ..)` lets the compiler write the implementation of common traits, field by field:

| Trait | Gives |
|---|---|
| `Clone` | `x.clone()`, a copy that owns its own memory |
| `Fmt` | `f"{x}"`, which writes `Point(x: 1, y: 2)` |
| `Eq` | `==` and `!=` |
| `Ord` | `<`, `<=`, `>` and `>=`, comparing the fields in order |
| `Hash` | the type can be a key of a map |

```oof
use std.io

@impl(Clone, Fmt, Eq)
struct Book([char] title, u32 pages)

u8 main() {
    a := Book("Emma", 474)
    b := a.clone()
    io::println(f"{b} {a == b}")
    0
}
```

```text
Book(title: Emma, pages: 474) true
```

Every field must have the trait itself. A type [declared inside the struct](#types-declared-inside-a-struct) gets the
traits of the struct's `@impl` as well. The rules for each trait are described under
[Compiler-implemented traits](traits.md#compiler-implemented-traits). Structs that are copied have
`Copy` and `Clone` without asking.

## Layout

The fields are stored in the order of the declaration, as in the same struct in C: each field at the next offset that
is a multiple of its alignment, and the size rounded up to a multiple of the largest alignment. A struct without fields
has size 1. So C code can work on a struct through a raw pointer (see [`extern`](extern.md)).

| Field type | In C |
|---|---|
| integers, floats, `u1`, `char` | the type of the same size |
| `*T`, `&T`, `&mut T`, `#T` | `T *` |
| `?*T`, `?&T` | `T *`; null means `none` |
| slice `[]T` and `?[]T` | `struct { T *ptr; uint64_t len; }`; for `none`, `ptr` is null |
| growable array `[T]` | `struct { void *data; uint64_t len; uint64_t cap; }` |
| array `[T; N]` | `struct { T a[N]; }` |
| another struct | that struct |
| other optionals `?T` | `struct { bool some; T val; }` |
| `sync T` | `T` |

An object on the heap takes exactly the size of its type, and an owner or a link holds the address of its first field.
The counters of the [runtime checks](../hbc/runtime-checks.md#where-the-metadata-lives) are kept elsewhere. (This is
different with the compiler option `--metadata=header`.)

## Methods and destructors

Methods, associated functions and implementations of traits are declared in `impl` blocks, see
[Traits and implementations](traits.md). Destructors are described in
[Object lifecycle](../ownership/lifecycle.md#destructors).
