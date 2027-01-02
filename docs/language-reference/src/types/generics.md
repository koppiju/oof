# Generics

Generic code is written once and works for many types. A *type parameter* in square brackets stands for a type that is
chosen where the code is used:

```oof
use std.io

struct Pair[A, B](A first, B second)

T larger[T: Ord](T a, T b) {         // `T: Ord`: any type whose values have an order
    if a > b { a } else { b }
}

u8 main() {
    Pair[u32, char] p = Pair(1, 'x')
    io::println(f"{p.first} {p.second}")
    io::println(f"{larger(3, 7)} {larger('a', 'b')}")    // `T` is inferred
    io::println(f"{larger[u8](3, 7)}")                       // `T` is given
    0
}
```

```text
1 x
7 b
7
```

Structs, enums, traits, functions and [type aliases](../items/modules.md#type-aliases) can be generic.

```ebnf
generic_params = "[" generic_param { "," generic_param } [ "," ] "]" ;
generic_param  = identifier [ ":" path { "+" path } ]       // a type parameter with its bounds
               | type identifier [ ":" expression ] ;       // a const parameter with a condition
```

## Type parameters

The compiler checks generic code once, for all types at the same time. So the code can do with a value of type `T`
only what every type allows: move it, link to it, store it and return it. Everything else needs a **bound**, a
[trait](../items/traits.md) that the type must implement:

```oof,error
T sum[T](T a, T b) { a + b }              // error: not every type has a `+`
```

| Bound | Allows |
|---|---|
| none | moving, linking (`&x`, `&mut x`), storing, returning |
| `T: Copy` | using a value more than once |
| `T: Eq` | `==`, `!=` |
| `T: Ord` | `<`, `<=`, `>`, `>=` |
| `T: num`, `T: int`, ... | arithmetic ([Numeric bounds](../stdlib/numeric-bounds.md)) |
| any other trait | the functions of the trait |

Several bounds are joined with `+`: `T: Eq + Fmt`. A bound includes the
[supertraits](../items/traits.md#supertraits) of its trait, and `Copy` includes `Clone`.

## Type arguments

The types that stand for the parameters are the *type arguments*. A generic type needs all of them: `Pair[u8, u1]`.
Each must fulfil the bounds of its parameter.

**Calls.** At a call, the type arguments are usually inferred from the arguments, from left to right, and otherwise
from the type that is expected of the result. [Lambdas](../expr/lambdas.md) are looked at after all other arguments:
their parameters take the types that are known by then, and their bodies determine further type arguments. Type
arguments can also be given in brackets:

```oof
struct Stack[T]([T] items)

impl Stack[T] {
    Self empty() { Self(new [T]) }
    u0 mut.push(T x) { this.items.push(x) }
}

# u8 main() {
Stack[u8] a = Stack::empty()              // from the expected type
mut b := Stack[u8]::empty()               // given on the type
mut c := Stack::empty[u8]()               // or on the function
#     b.push(1)
#     c.push(1)
#     if a.items.len + b.items.len + c.items.len == 2 { 0 } else { 1 }
# }
```

- Inference looks only at the call itself, not at what is done with the result later.
- A method takes the type arguments of the value it is called on. A method with type parameters of its own takes them
  after its name: `v.map[u32](f)`.
- In the declaration of a local variable, all type arguments of a type may be left out: `Set s = [1, 2]`. They are
  taken from the initial value.
- A generic function can be used as a value: `larger[u8]`, or just `larger` where a function type is expected.

**Brackets: type arguments or an index?** `name[x]` is an index if `name` is a variable, and has type arguments if
`name` is a function, a type or an enum variant. A variable cannot have the name of a function ([No
shadowing](../expr/blocks.md#no-shadowing)), so there is no doubt. `v.items[i]` is an index of the field `items`; to
call a function stored there, write `(v.items[i])(e)`.

A function without the bound that it needs is an error where it is declared, and a type without the trait is one where
it is used:

```oof,error
struct Point(i32 x, i32 y)

T larger[T: Ord](T a, T b) { if a > b { a } else { b } }

// error: the bound `U: Ord` is missing
U first_or_second[U](U a, U b) { larger(a, b) }

u8 main() {
    p := larger(Point(1, 2), Point(3, 4))  // error: `Point` does not implement `Ord`
    p.x as u8
}
```

## Generic impls

The functions of a generic type are written in an `impl` that names the type parameters in its first line:

```ebnf
impl_header  = "impl" [ path "for" ] impl_type ;
impl_type    = type ;     // in its type arguments, a new name may carry bounds: identifier ":" path { "+" path }
```

```oof
use std.io

struct Box[T](T value)

impl Box[T] {                          // for every `T`
    &T .get() { &this.value }
}

impl Box[T: Ord] {                     // for every `T` with an order
    u1 .is_larger(&Self other) { this.value > other.value }
}

impl Box[u32] {                        // only for `Box[u32]`
    u32 .doubled() { this.value * 2 }
}

u8 main() {
    a := Box(21u32)
    b := Box(5u32)
    io::println(f"{a.get()} {a.is_larger(&b)} {a.doubled()}")
    0
}
```

```text
21 true 42
```

A name in the brackets that means nothing yet is a type parameter of the `impl`. A name that is known keeps its
meaning, such as `u32` above, or the name of a struct. If a new name looks like a misspelled type, the compiler warns.

A function that is defined for some type arguments only can only be called for those. Two impls that both apply to the
same type cannot define the same name: there is no choice of the "more special" one.

## Generic structs

**Copy types.** A generic struct without an attribute is a copy type for those type arguments that make all its fields copy
types: `Couple[u8, u1]` below is copied, `Couple[u8, *i32]` is moved. A `@copy` struct can only have parts that can be
copied. So its type parameters have the bound `Copy`, without writing it. In the same way, the type parameters of an ordinary struct without a destructor have the bound
[`Affine`](../items/traits.md#affine): their values can be destroyed by themselves. Only a `@linear` struct has no
such bound.

```oof,error
use std.thread

@copy
struct Pair[A, B](A first, B second)
struct Couple[A, B](A first, B second)
@linear
struct Duo[A, B](A first, B second)

# @allow(unused_variable)
u8 main() {
    Pair[u8, u1] p = Pair(1, true)
    Couple[u8, *i32] c = Couple(1, new 2)
    Duo[u8, Future[i32]] d = Duo(1, thread::spawn { 3 })
    _, f := d
    discard f->join()

    Pair[u8, *i32] q = Pair(1, new 2)                // error: `*i32` is no copy type
    0
}
```

The bound also need not be repeated where such a type appears in the header of an `impl`, in a parameter or in a result:
in `B second_of[A, B](Pair[A, B] p) { p.second }`, `A` and `B` are copy types. If the type appears only inside of a
function, write the bound: `[T: Copy]`.

**Types inside a struct.** A type [declared inside a generic struct](../items/structs.md#types-declared-inside-a-struct)
has the type parameters of the struct. It is written `Tree[u32]::Node`.

**Clone.** A generic struct declared [`@impl(Clone)`](../items/traits.md#clone) can be cloned for those type arguments
that can be cloned themselves.

### Linear type arguments

A generic type or function works with a [linear type](../ownership/lifecycle.md#destructors) as long as it never destroys a
value of that type by itself. `Duo` above hands its fields on, so `Duo[u8, Future[i32]]` is fine. If the code destroys a
value of its type parameter, the use with a linear type is an error:

```oof,error
usize count[T]([T] items) { items.len }     // destroys the array with the elements that are left in it

@linear
struct Ticket(u32 id)

u8 main() {
    discard count(new [Ticket(1)])          // error: `count[Ticket]` destroys values of the linear type `Ticket`
    0
}
```

The message names the type parameter and shows the place in the generic code. Keep such values in a growable array
instead, which [`drain`](../ownership/lifecycle.md#arrays-of-linear-elements) ends, or change the generic code so that it
hands every value on. A container that keeps the values in a block of `sal.heap` is an error as well if its `drop` frees the
block without taking values out of it (see [values in raw memory](../unsafe.md#values-in-raw-memory)).

## Const parameters

A parameter can also stand for a value that is known at compile time, such as the length of an array. It is declared
with its type, which is an integer type, `u1` or `char`:

```oof
use std.io
use std.num::{ num }

struct Matrix[T, usize R, usize C]([[T; C]; R] cells)

impl Matrix[T, R, C] {
    pub usize .rows() { R }
}

T sum[T: num, usize N](&[T; N] numbers, T zero) {
    mut total := zero
    // no check of the index: `N` is the length
    for i in 0..N { total = total + numbers[i] }
    total
}

u8 main() {
    m := Matrix[f64, 2, 3]([[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]])
    // `N` is inferred: 3
    io::println(f"{m.rows()} {m.cells[1][2]} {sum(&[1, 2, 3], 0)}")
    0
}
```

```text
2 6 6
```

- **Arguments** are literals, constants, arithmetic with them and with other const parameters (`[T; N + 1]`), and
  calls that the compiler [evaluates](../items/globals.md#compile-time-evaluation) (`Matrix[f64, size(2), 3]`). An
  argument must fit the type of the parameter, also one that a generic function computes: `f[N - 1]()` in a function
  with `usize N` is an error for its instance with `N = 0`. An argument is inferred from the length of an array
  argument, and must be given otherwise.
- **Conditions.** `usize N: N > 0` allows only values for which the condition is true. Conditions combine
  comparisons with `&&`, `||` and `!`. They are checked at compile time.
- A [precondition](../conditions.md) cannot name a const parameter. Use the length of the array instead:
  `T get[T: Copy, usize N](&[T; N] xs, usize i: i < xs.len) { xs[i] }`.

```oof,error
u8 first[usize N: N > 0]() { N as u8 }

u8 main() {
    first[3]()
    + first[0]()          // error: `0 > 0` is false
}
```

## Monomorphization

For every set of type arguments that a program uses, the compiler makes a copy of the generic code, an *instance*.
This is called *monomorphization*. So generic code runs as fast as code written for one type, and pays with a larger
program.

What this means for you:

- The [instrumentation report](../hbc/report.md#generic-code) lists the runtime checks per instance, such as
  `larger[i32]`.
- Instances with different type arguments are different types. `Stack[*Item]` does not convert to `Stack[*mut Item]`.
- Most errors are reported at the generic code itself, also if nobody uses it. An error that depends on the type is
  reported for the first instance that has it. For example, using a `T` twice is fine for numbers but not for owners:

```oof,error
(T, T) twice[T](T x) { (x, x) }     // error: use of moved value `x`

u8 main() {
    a, b := twice(1)                // a number can be copied
    c, d := twice(new 1)            // an owner cannot
    (a - b) as u8 + (*c - *d) as u8
}
```

A generic function that calls itself with ever larger types (`f[T]` calling `f[*T]`) would need infinitely many
instances and is an error.
