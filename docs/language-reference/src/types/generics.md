# Generics

Structs, enums, traits and functions can be parameterized over types. Type parameters are written in square brackets
after the name and may be constrained by traits:

```text
generic_params = "[" generic_param { "," generic_param } [ "," ] "]" ;
generic_param  = identifier [ ":" path { "+" path } ]       // type parameter with trait bounds
               | type identifier [ ":" expression ] ;       // const parameter with a condition (since 0.0.11)
```

An `impl` has no parameter list: its type parameters are the unknown names in its header, `impl Pair[T, T] { ... }`
(*since 0.0.7*, see [Generic impls](#generic-impls)). Type arguments are written in square brackets after the name of
a type, function or variant, in types and in expressions alike (`Pair[u32, u1]`, `max[u32]`; since 0.0.2, 0.0.1
wrote `max::[u32]`).

```oof
struct Pair[A, B](A first, B second)

T max[T: Ord](T a, T b) {
    if a > b { a } else { b }
}

Pair[u32, u1] p = Pair(1, true)
u32 m = max(3, 7)                // type arguments are inferred
u32 n = max[u32](3, 7)           // or given explicitly
```

## Type parameters

A type parameter is in scope in the signature and body of the item that declares it, and in all members of an
`impl` that declares it. Its name is looked up before the items of the module
(see [Name resolution](../items/modules.md#name-resolution)).

Generic code is checked once, at its definition, for all type arguments at the same time. A value of a type
parameter `T` can therefore only be used in ways that are valid for every type:

1. it can be moved, linked to (`&x`, `&mut x`), stored and returned,
2. it is a copy type only if `T` is bounded by `Copy` (explicitly, or implicitly as below),
3. its methods and associated functions are those of the traits in the bounds of `T` (`x.cmp(&y)`, `T::zero()`);
   a bound `Copy` implies `Clone`, and *since 0.0.10, preview* a bound includes the
   [supertraits](../items/traits.md#supertraits) of its traits (`T: Ranked` with `trait Ranked: Named` includes
   `T: Named`),
4. `==`, `!=` need the bound `Eq`, and `<`, `<=`, `>`, `>=` the bound `Ord`
   (see [Comparison operators](../expr/operators.md#comparison-operators)),
5. it has no fields, and no other operators apply to it, unless it has a numeric bound (`T: int`, *since 0.0.8*):
   then it has the operators, literals and `as` conversions of the number types the bound stands for
   (see [Numeric bounds](../stdlib/numeric-bounds.md)).

```oof
T sum[T](T a, T b) { a + b }     // error: `+` cannot be applied to values of type `T`
```

## Type arguments

A generic struct or enum written as a type must be given one type argument per type parameter: `Pair[u8, u1]`.
Every type argument must satisfy the bounds of its parameter.

*Since 0.0.14*, the type of a local variable declared with an initializer may name a generic type without any type
arguments: `Set s = [1, 2]`, `Map m = make_map()`. The arguments are then taken from the initializer, as `x := e`
takes the whole type: from the elements of a [collection literal](arrays.md#collection-literals) or the values of a
[collecting `for`](../expr/control-flow.md#collecting-loops) for the type's implicit constructor taking an `[E]`,
otherwise from the initializer's type, which must be the same generic type. Either all type arguments are given or none; fields,
parameters, return types and declarations without initializer need them all. When the initializer does not
determine them (an empty literal `Set s = []`), the error explains why and proposes `Set[T]`.

At a call of a generic function, constructor or associated function, the type arguments are given explicitly or
inferred:

- **Explicit:** `f[A, B](..)`, `Pair[u8, u1](..)`, `Maybe::Nothing[u32]`. For an associated function of a
  generic type, `Stack::new[i32]()`, the list covers the type's parameters first, then the function's own. The
  type's arguments can also be written on the type (*since 0.0.7*): `Stack[i32]::new()` is `Stack::new[i32]()`,
  and `Vector[u8]::map[i32](f)` gives the type's argument on the type and the function's own after its name. In an
  expression, `Name[..]` followed by `::` is always a type path, never an index. Giving the type's arguments in
  both places (`Stack[i32]::new[i32]()` for a `new` without parameters of its own) is an error: the call then has
  more type arguments than the function takes.
- **Inferred:** the parameter types of the callee are matched against the types of the arguments, from left to
  right. An argument whose parameter type is completely known when it is reached is converted to it (so that an
  untyped literal takes that type); the others determine the type arguments they mention. Type arguments that the
  arguments leave open are taken from the type the context expects of the call's result
  (`Stack[i32] s = Stack::empty()`). Inference is local to the call: later uses of the result do not contribute.
  A type argument that remains open is an error.
- **Methods** of a generic type take the type arguments of the receiver's type; `Self::f(..)` inside a generic impl
  those of `Self`.

**Type arguments or index.** `name[x]` is written like an index. Which one it is depends on what `name` denotes:
if it names a local or global variable, the brackets are an index; if it names a function, a type or a variant,
they are type arguments, and `x` must be a type. A local variable cannot take the name of a function
([no shadowing](../expr/blocks.md#no-shadowing)), so the meaning is never ambiguous. Brackets with several arguments, or with an argument that can
only be a type (`f[?u32]`, `f[[]u8]`), are always type arguments. After a method name, brackets followed by call
arguments are type arguments (`v.map[u32](f)`); otherwise they index a field (`x.items[i]`). An element of a field
that holds functions is called with parentheses: `(x.handlers[i])(e)`.

The bounds of the callee's type parameters are checked for the type arguments at every call. Inside generic code, a
type argument that is itself a type parameter satisfies a bound only if it carries that bound.

```oof
struct Point(i32 x, i32 y)
p := max(Point(1, 2), Point(3, 4))   // error: the trait bound `Point: Ord` is not satisfied

u1 lt[T: Ord](&T a, &T b) { *a < *b }
u1 f[U](&U a) { lt(a, a) }         // error: the bound `U: Ord` is missing
```

A generic function can be used as a value when its type arguments are given or follow from the expected function
pointer type: `fn i32 (i32, i32) m = max`.

## Generic impls

```text
impl_header  = "impl" [ path "for" ] impl_type ;
impl_type    = type ;     // in its type arguments, a plain name may carry bounds: identifier ":" path { "+" path }
```

An impl introduces its type parameters in its header (*since 0.0.7*): every plain name in a type-argument position
of the impl's type that does not resolve to a visible name is a type parameter of the impl, declared at its first
occurrence. Bounds are written at that occurrence:

```oof
impl Stack[T] { .. }                      // T is a parameter: no type `T` is visible
impl List[T: Eq] { .. }                   // a parameter with a bound
impl Eq for Box[T: Eq] { .. }             // a generic trait impl
impl Tr for Box[i32] { .. }               // concrete arguments stay concrete
impl Tr for Box[Point] { .. }             // ... also names of visible types
```

A name that resolves keeps its meaning, so a parameter can never shadow a type; writing bounds at such a name
(`impl Box[Point: Eq]`) is an error. By convention parameters are single capital letters or `CamelCase` names not
used by types; a new parameter whose name is close to a visible type (`Pont` next to `Point`) gets a warning with a
fix. The parameter list `impl[T] ..` of 0.0.1 to 0.0.6 is an error with a fix that moves the bounds into the
header.

The members of `impl Type[T, ..]` are generic over the impl's parameters. An inherent impl may also be written for
some instances only (*since 0.0.7*): a concrete one, `impl Node[u32] { .. }`, or a partially concrete one,
`impl Pair[T, u8] { .. }`. Its functions exist only for the instances its type covers; calling one on another
instance (`n.twice()` with `n: Node[i64]`) is an error that names the instances the function is defined for. A type
may have several inherent impls; an impl whose parameters have bounds (`impl List[T: Eq] { .. }`) adds functions
that can be called only for the instances satisfying them. A name may not be defined in two impls whose types
overlap (`impl Node[T]` and `impl Node[u32]` both cover `Node[u32]`): there is no specialization, and the error
labels both definitions. Impls of disjoint instances (`impl Node[u8]`, `impl Node[u32]`) may use the same names.

```oof
@copy
struct Node[T](T value)

impl Node[T] {
    T .get() { this.value }
}

impl Node[u32] {
    u32 .twice() { this.value * 2 }          // only for `Node[u32]`
}

u32 a = Node(21u32).twice()                  // 42
i64 b = Node(5i64).twice()                   // error: `twice` is not defined for `Node[i64]`
```

For an associated function named through its type, the type's arguments select the impl: `Node[u32]::make()`.

A generic struct declared `@impl(Clone)` is a clone type for exactly those type arguments for which all its field
types are.

## Generic structs

A copy struct is a copy type, also when it is generic. The type parameters of a generic copy struct (or copy enum)
are therefore implicitly bounded by `Copy`: `@copy struct Pair[A, B]` means `@copy struct Pair[A: Copy, B: Copy]`,
inside the struct (so a field `A first` is a copy type) and at every use. An instantiation with a type argument that
is not a copy type is a compile error, which suggests removing `@copy`. Likewise, the type parameters of an affine
struct or enum (declared without `@copy` and `@linear`) without a written destructor are implicitly bounded by
[`Affine`](../items/traits.md#affine) (*since 0.0.5*), so that its field-wise destructor can destroy every field. A
@linear
struct has no implicit bound:

```oof
@copy
struct Pair[A, B](A first, B second)
struct Couple[A, B](A first, B second)
@linear
struct Duo[A, B](A first, B second)

Pair[u8, u1] p = Pair(1, true)        // ok
Pair[u8, *i32] q = Pair(1, new 2)       // error: the trait bound `*i32: Copy` is not satisfied
Couple[u8, *i32] c = Couple(1, new 2)   // ok: an owner is affine
Couple[u8, Future[i32]] d = Couple(1, thread::spawn { 2 })   // error: the trait bound `Future[i32]: Affine` is not satisfied
Duo[u8, Future[i32]] e = Duo(1, thread::spawn { 3 })         // ok: no implicit bound (but `e` must be consumed)
```

So that generic code over such types need not repeat the bound, it is *implied* for the type parameters that appear
as type arguments of such a struct or enum in the type of an impl or in the parameter and return types of a function:

```oof
impl Pair[A, B] {                       // A and B are bounded by `Copy`
    A .left() { this.first }            // a copy of the field
}

B second_of[A, B](Pair[A, B] p) { p.second }   // A and B are bounded by `Copy`
```

Elsewhere (for example a `Pair[T, T]` built in a function body from a parameter of type `T`), the bound must be
written: `[T: Copy]`.

## Const parameters

*Since 0.0.11 (preview).* A generic parameter can stand for a compile-time *value* instead of a type: a *const
parameter*, declared with the type of its values before its name. The values are integers, `u1` or `char`. Inside the
item, a const parameter is a constant of that type: it is used in expressions (`for i in 0..N`) and as the length of
array types and repetitions (`[T; N]`, `[0.0; C]`):

```oof
struct Matrix[T, usize R, usize C]([[T; C]; R] cells)

impl Matrix[T, R, C] {
    pub usize .rows() { R }
}

T sum[T: num, usize N](&[T; N] xs, T zero) {
    mut acc := zero
    for i in 0..N { acc = acc + xs[i] }       // no bounds check: `N` is the length in every instance
    acc
}

m := Matrix[f64, 2, 3]([[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]])
s := sum(&[1, 2, 3], 0)                       // `N` is inferred from the length: `sum[i32, 3]`
```

**Arguments.** A value is given like a type argument, in the brackets after the name (`Matrix[f64, 2, 3]`,
`flag[true]()`, `letter['a']()`), or it is inferred from the length of an array argument: `&[i32; 3]` passed for
`&[T; N]` gives `N = 3`. A const parameter that no argument determines must be given explicitly ("cannot infer the
argument `N`"). A value given for a const parameter is a literal, a constant (an immutable global, `u16::BITS`), or
arithmetic `+ - * / %` (and negation) of them and of the const parameters in scope: `[T; N + 1]`,
`Buffer[u8, N * 2]`. *Since 0.0.17 (preview)* it may also be a call with constant arguments, which the compiler
[evaluates at compile time](../items/globals.md#compile-time-evaluation) (`Matrix[f64, size(2), 3]`); a call that
names a const parameter is not evaluated (the parameter is only known per instance).
Each argument must fit its parameter: a type for a type parameter, and for a const parameter a value of its kind that
lies in the range of its type (`300` is no value of a `u8 N`).

**Impls.** A name at the position of a const parameter in an impl header is a const parameter of the impl, with the
type of the struct's parameter: in `impl Matrix[T, R, C]`, `R` and `C` are `usize` values.

**Bounds.** A const parameter can have a condition after a colon, a comparison of const values combined with `&&`,
`||` and `!`: `usize N: N > 0`. It is checked wherever the arguments are values: at a use with literals (an error at
the use, labeling the condition) and, for the arguments a generic item computes (`f[N - 1]()` inside `g[usize N]`),
for each instance that monomorphization creates. An instance whose computed array length is negative (`[T; N - 1]`
with `N = 0`) is an error too.

**Instances.** Like type parameters, const parameters are compiled by monomorphization: each set of values is an
instance of its own, named with the values (`sum[i32, 3]`, `Matrix[f64, 2, 3]::rows`). Every instance sees its values
as constants, so the analyses of hybrid borrow checking and of conditions know the lengths of its arrays: indexing a
`[T; N]` with `i` from `0..N` needs no bounds check. A [condition](../conditions.md) cannot name a const parameter
yet; it compares with the length of the array instead (`T get[usize N](&[T; N] xs, usize i: i < xs.len)`). Generic items with const parameters are checked for memory
safety per instance only (not once at the definition, as described below for type parameters).

## Monomorphization

Generic items are compiled by monomorphization: each distinct instantiation that the program uses is a separate
item with its own copy of the code, checked for memory safety and compiled separately. The
[instrumentation report](../hbc/report.md) therefore lists checks per instantiation, under a name that shows the
type arguments, e.g. `max[i32]` or `Stack[*Item]::push`.

`*T` and `*mut T` are different type arguments: `Stack[*Item]` and `Stack[*mut Item]` are different types and
instances, and neither converts to the other (see [Conversions](conversions.md)).

Errors that depend on the type arguments beyond their bounds, such as using a moved value of type `T` (a copy for
some type arguments, a move for others), or moving a `T` out of a place frozen by a read-only owner (an error if `T`
stores mutable owners, see [Frozen values](indirection.md#frozen-values)), are reported for the first instantiation that
exhibits them, at the location in the generic code.

*Preview.* The memory-safety errors of generic code that do not depend on the type arguments are reported at the
generic item itself, whether or not anything instantiates it (a library, code being written), once, with the
generic types in the message (`Vector[T]`, `#own T`), and not again per instantiation:

- moves the rules forbid for every type argument, of values whose type is a move type whatever `T` is (`#own T`,
  `*T`): moving a field out of the receiver of an `@implicit` destructor, out of a place reached through an
  immutable link, or out of a field a destructor reads;
- uses of moved or uninitialized variables, when the moved value's type is a move type for every type argument
  (`self` after `buf, .. := self`, a `*T` used after it was passed on);
- linear values whose linearity does not depend on the type arguments: a variable of type `#own u8` or
  `Future[T]` that a generic function does not consume, or a field `#own T` that the `@implicit` destructor of a
  generic struct leaves behind ("the destructor of `Vector[T]` must consume field `data`").

```oof
pub struct Vector[T](#own T buf, usize cap, usize len)
impl Vector[T] {
    @implicit
    pub u0 drop(Self self) {
        buf, .. := self
        unsafe heap::dealloc(self.buf)  // error: cannot move `#own T` out of `self.buf`; error: use of moved `self`
        unsafe heap::dealloc(buf)
    }
}
```

The compiler checks each generic body once with its type parameters standing for move types and once for copy
types, and reports at the definition only what both find. Errors that hold for some type arguments only (using a
value of type `T` twice, whether a `T` must be consumed) stay errors of the instantiations that exhibit them, as
described above. The rules of hybrid borrow checking (dynamic checks, static mode) are applied per instantiation
only.

Instantiation must terminate. A generic function that, directly or indirectly, calls itself with type arguments
that grow without bound (`f[T]` calling `f[*T]`) is an error.
