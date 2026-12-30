# Calls and methods

## Function calls

```text
call         = postfix call_args ;
call_args    = "(" [ argument { "," argument } [ "," ] ] ")" ;
argument     = [ identifier ":" ] expression ;
```

The callee is one of:

- a path naming a function, an associated function (`T::f`) or a method used as a function (`T::m`),
- a path naming a struct type `T`: a call of one of its constructors, i.e. of its field-wise constructor or
  of a user-defined constructor `Self init(..)` accessible at the call (see
  [Structs](../items/structs.md#constructors)); `Self(..)` in an impl of `T` is always the field-wise constructor,
- any expression of a function pointer type `fn R (A1, …, An)` (see [Function types](../types/functions.md)).

A generic function may be given explicit type arguments: `max[u32](3, 7)`; otherwise they are inferred (see
[Type arguments](../types/generics.md#type-arguments)).

### Arguments

- Positional arguments come first and are matched to parameters in order. Named arguments `name: e` follow and
  are matched to the parameter of that name. Each parameter must receive exactly one argument; there are no
  default arguments.
- Named arguments are not available for calls through function pointers.
- Arguments are evaluated in the order in which they are written, after the callee.

```oof
p := Point(x: 1, y: 2)
draw(p, color: Color::Red, width: 3)
draw(p, width: 3, color: Color::Red)    // same call; width is evaluated before color
draw(width: 3, p)                       // error: positional argument after a named one
```

### Argument transfer

Each argument initializes the corresponding parameter of the callee, which is a local variable of the callee. This
is a transfer in the sense of [Copy, move and clone](../ownership/copy-move.md):

- **copy**: if the parameter type is a copy type, the argument value is copied; a place stays usable.
- **move**: if the parameter type is a move type, a place used as argument is moved-out (an optional place becomes
  `none`); the callee becomes responsible for destroying the value.
- **link**: if the parameter type is a link `&T` / `&mut T` (or a slice link), the argument is a link value, created
  explicitly with `&` / `&mut` or by an implicit conversion (an owner `*T` converts to a link to its target, a
  link `&a` to an array or growable array to a slice). A whole array or growable array is passed as a slice only
  with `&a` / `&mut a` (*since 0.0.9-preview*); a range index `a[lo..hi]` is a slice already. The link is copied into the parameter; it protects its
  target like any other link until the call returns (see [Lifetime protection](../hbc/lifetime.md)). Passing a link
  does not reserve access to the target: the callee and the caller's other links access it one access at a time
  (see [Links and views](../hbc/links-views.md)).

The argument must have the parameter type or be implicitly convertible to it.

A call is evaluated as follows: the callee, then the arguments from left to right, then the transfers into the
parameters; then the body of the callee executes. The result is a value expression. Temporaries created for the
arguments are destroyed at the end of the enclosing statement.

### Unsafe functions

A call to a function declared `unsafe` (including all `extern` functions), or through a pointer of type
`unsafe fn R (…)`, must be in an unsafe context. The usual way is the prefix form:

```oof
usize len = unsafe strlen("hi" as #char)
```

See [Unsafe code and FFI](../unsafe.md).

### Unused results

A call whose result type is not `u0` cannot be used as an expression statement unless the callee is
`@implicit_discardable`; use `discard f()` (see [Statements](index.md#statements)). Calls of functions that produce
errors must be handled with `!`, `!!` or `catch` (see [Error handling](../errors.md)).

## Method calls

```text
method_call = postfix "." identifier [ type_args ] call_args ;
```

`e.m(args)` calls the method `m` with *receiver* `e`.

**Lookup.** The type of `e` is dereferenced through owners and links, as often as necessary, until a type `S` is
reached that has a method named `m` — first in its inherent `impl` blocks, then in the trait implementations for `S`
of traits that are in scope. If no such type is reached, or `m` is found in several traits and not in an inherent
impl, the call is an error (call it as `Trait::m(&e, ...)` to disambiguate).

**Automatic linking of the receiver.** Inside the method, the receiver is available as `this`, a link:

- a method declared `R .m(...)` receives `this` of type `&S`; the call creates `&e'`,
- a method declared `R mut.m(...)` receives `this` of type `&mut S`; the call creates `&mut e'`, and `e'` must be a
  mutable place,

where `e'` is the place of type `S` reached by the dereferencing above. If `e` is a value expression, it is stored in a
temporary first. The receiver link is created before the arguments are evaluated and exists until the call returns.

```oof
mut c := Counter(0)
c.add(5)                   // Counter::add(&mut c, 5)
mut h := new Counter(0)
h.add(1)                   // Counter::add(&mut *h, 1)
k := new Counter(0)
k.add(1)                   // error: *k is not a mutable place
n := Counter(3).get()      // receiver is a temporary
```

The automatic link is judged like an explicit one. A link into the payload of an
[optional](../types/optionals.md#restrictions) requires that the optional keeps its value until the method returns:
`o?!.m()` is rejected if `m` may set `o` to `none`.

Methods can also be called like associated functions, passing the receiver link explicitly:
`Counter::add(&mut c, 5)`.

## Move calls

*Since 0.0.6.*

```text
move_call = postfix "->" identifier [ type_args ] call_args ;
```

`e->f(args)` calls the associated function `f` of the type `S` of `e` whose first parameter is `Self` (taken by
value), passing `e` as that first argument: `e->f(a, b)` means `S::f(e, a, b)`. Like every argument, `e` is moved
into the call, or copied if `S` is a copy type (see [Argument transfer](#argument-transfer)). Since methods never
consume their receiver, `->` is the form to call a consuming function with receiver syntax; it makes the transfer
visible where it happens.

**Lookup.** `f` is looked up among the associated functions of the inherent `impl` blocks of `S`, then of the traits
in scope implemented for `S`; only functions whose first parameter has type `Self` qualify. The type of `e` is *not*
dereferenced: `->` consumes the value before it. A future `p` is consumed by `p->join()` and `p->cancel()` (see
[Futures](../concurrency.md#futures)); explicit destructors are called the same way, `x->drop()`,
where they are visible (an `@implicit` destructor cannot be called).

**Errors.** `e->f(..)` where `f` is a method is an error with the fix to write `e.f(..)`; `e.f(..)` where `f` is an
associated function taking `Self` is an error with the fix to write `e->f(..)`. An associated function whose first
parameter is not `Self` is called as `S::f(..)`.

Move calls chain with other postfix operators, left to right: `b->build()->run().len`.

```oof
struct Tok(u32 n)
impl Tok {
    Tok next(Self self) { .. }
    u32 .peek() { this.n }
}

t := Tok(1)
n := t.peek()              // links: Tok::peek(&t)
u := t->next()->next()     // moves: Tok::next(Tok::next(t)); t is moved-out afterwards
w := thread::spawn { 40 }
x := w->join()             // Future::join(w)
```

## Associated functions

`T::f(args)` calls the associated function `f` declared in an `impl` block of type `T` (or of a trait implemented
for `T`, written `Trait::f` if ambiguous; see [Method resolution](../items/traits.md#method-resolution)). Associated functions have no receiver and are otherwise called like free
functions; those whose first parameter is `Self` can also be called with `->` (see [Move calls](#move-calls)). Constructors are called as `T(args)`; `new T(args)` constructs on the heap.

## Overload resolution

Several functions in scope may have the same name if their parameter lists differ (see [Functions](../items/functions.md)).
The same holds for methods of one type and for constructors. A call is resolved as follows:

1. *Candidates* are all functions of that name visible at the call (for methods: found by the lookup above at the
   first type that has a method of that name), whose parameters can be matched with the arguments (count and names).
2. A candidate is *viable* if every argument has the parameter type or is implicitly convertible to it.
3. For each argument, the conversion needed is ranked (better first):
   1. none (identical types, including an untyped literal that takes its default type),
   2. `&mut T` → `&T`, owner → link, array/growable array → slice link,
   3. integer and floating point widening, typing of an untyped literal to a non-default type,
   4. typing of an untyped integer literal to a floating point type (*since 0.0.9*: an integer parameter is
      preferred for it),
   5. `T` → `?T`, `none` → `?T`,
   6. a conversion that allocates (an array or a string literal to a new growable array),
   7. a call of an `@implicit` constructor (*since 0.0.9*, see [Implicit constructors](../types/conversions.md#implicit-constructors)).
4. A viable candidate is *better* than another if none of its argument conversions is worse and at least one is
   better. If there is exactly one viable candidate that is better than all others, it is called. Otherwise the call
   is ambiguous or has no match, and it is a compile error.

```oof
u0 put(u8 x)  { ... }
u0 put(u32 x) { ... }
u0 put(&Point p) { ... }

put(7u8)         // put(u8)
put(n)           // n: u16 → put(u32) (widening; u8 is not viable)
put(7)           // error: ambiguous (the literal fits u8 and u32 equally well)
print(7)         // print(i64 x) and print(f64 x): print(i64), an integer literal prefers an integer type
put(&pt)         // put(&Point)
```

When an overloaded function is used as a value (a function pointer), the expected function pointer type selects the
overload; without an expected type, it is an error.
