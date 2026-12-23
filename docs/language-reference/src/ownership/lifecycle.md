# Object lifecycle

## Construction

Every struct type `T` has a field-wise constructor `T(f1, ..., fn)` taking the fields in declaration order
(or by name: `T(x: 1, y: 2)`). Outside the module declaring `T` it can be called only if `T` and all its fields are
`pub` ([Visibility](../items/visibility.md#construction)). Further constructors are associated functions
`Self init(..)` in an `impl` block (*since 0.0.2*); they build the value with the field-wise constructor `Self(..)`
and return it ([Structs](../items/structs.md#user-defined-constructors)). A value is therefore complete as soon as it
exists: there is no partially constructed value, also not when a fallible `init` fails.

`new T(...)` allocates a heap object and returns an owner `*T`. With the field-wise constructor the value is built in
the allocation; with an `init`, the call is evaluated first and its result is moved into the allocation (a move is a
bitwise copy, and no link to the value can exist before `init` returns).

## Destruction

A value is destroyed when its owning place is

- a local variable that goes out of scope (at the end of its block, on `return`, `break` or `continue` leaving the
  block),
- assigned a new value (the old value is destroyed first),
- a field, element or allocation target of a value that is destroyed,
- explicitly consumed by `discard`.

Places that are uninitialized or moved-out at that point are skipped. Copy types have no destruction, except for the
links they hold: a local variable whose value only holds links ends after its last use, not at the end of its block
(*since 0.0.6*, see [How long a link lives](../hbc/lifetime.md#how-long-a-link-lives)).

Destroying a value of a struct or enum without `@copy` first runs its destructor, if it is run implicitly (see below),
and then destroys its fields (the payload of the variant it holds) in declaration order. Copy types have no
destruction. Destroying an owner destroys its target and frees the allocation; if the target has been (partially)
moved out, only its remaining parts are destroyed before the allocation is freed.

## Destructors

*Revised in 0.0.5 (D82b).* Every struct and enum declared without `@copy` has a destructor, an associated function
`u0 drop(Self self)` in an inherent impl: written in the source, or provided by the compiler. Whether values may be
destroyed implicitly — go out of scope, be overwritten, be `discard`ed, be destroyed as part of another value —
depends on it:

| declaration | destructor | values are destroyed implicitly |
|---|---|---|
| `@linear struct T(..)` / `@linear enum T(..)` | provided: explicit, private, field-wise | never (*linear*) |
| `struct T(..)` / `enum T(..)` | provided: implicit, public, field-wise | everywhere (*affine*) |
| `u0 drop(Self self) { .. }` | written, explicit | never (*linear*) |
| `@implicit u0 drop(Self self) { .. }` | written, implicit, private | inside the declaring module only |
| `@implicit pub u0 drop(Self self) { .. }` | written, implicit, public | everywhere |
| `@linear(R) struct T[R](..)` | none, field-wise | as the instance's fields allow: linear exactly when the argument for `R` is (*since 0.0.9*, see [Structs](../items/structs.md#linear-through-a-type-parameter)) |
| `@implicit(on_error) u0 drop(Self self) { .. }` | written, explicit, private, also run at error exits | only where an error exit inside the declaring module gives a value up (*linear* otherwise, *since 0.0.9*, see [Error-path destructors](../errors.md#error-path-destructors)) |
| `@implicit(on_error) pub u0 abort(Self self) { .. }` (any other consuming method `u0 name(Self self)` of a linear type) | the type's destructor stays as it is; this method runs at error exits | only where an error exit gives a value up, by this method (*linear* otherwise, *since 0.0.9*, see [Error-path destructors](../errors.md#error-path-destructors)) |

```oof
@linear
struct File(i32 fd)                 // linear: consumed by `File::drop(f)` or another consuming function

struct Buffer([u8] data)    // affine: destroyed field-wise where it goes out of scope

struct Socket(i32 fd)
impl Socket {
    @implicit pub u0 drop(Self self) {
        unsafe close(self.fd)       // runs whenever a socket is destroyed
    }
}
```

1. A destructor is *explicit* unless it is marked `@implicit` (*since 0.0.5*; before, destructors were implicit
   unless marked `@explicit`, which no longer exists). An explicit destructor is an ordinary consuming function: it is
   only called explicitly, `T::drop(x)` or `x->drop()` (*since 0.0.6*, see [Move calls](../expr/calls.md#move-calls)), where it is visible, and it is never run by implicit destruction. Calling it
   runs its body and then destroys the fields of `x` that the body did not move out (which must not be linear
   themselves).
2. An `@implicit` destructor runs when a value is destroyed implicitly, and it cannot be called explicitly
   (`discard x` destroys a value early), nor used as a function value (*since 0.0.9*). It makes the type affine where it is visible: inside the declaring module
   for a private one, everywhere for an `@implicit pub` one. Elsewhere the type stays linear: values must be moved
   back into the module (or into one of its consuming functions) to be destroyed.
3. An `@implicit` destructor runs on a copy of the destroyed value, whose fields are destroyed after it returns. Its
   receiver therefore cannot be `mut`, and the only fields it can move out of `self` are optional ones, which are
   *taken* (left `none`, also in the destroyed value). The fields left at its end must be affine: a field holding a
   linear value that is not taken and consumed on every path is a compile error.
4. A struct or enum declared `@linear` (*since 0.0.7*; before, every struct or enum without `@copy` and `@affine`)
   without a written destructor gets the *provided* destructor `u0 drop(Self self) {}`: explicit, private and
   field-wise. Its fields must be affine in the declaring
   module. Moving the fields out of a value of such a type (unpacking it) consumes the value as well: the provided
   destructor has nothing left to do (see [Structs](../items/structs.md#linear-structs)). *Since 0.0.6* unpacking
   consumes a value of any type without running its destructor, written or provided (see
   [Unpacking](../expr/blocks.md#unpacking)): the code that unpacks it disposes of the fields.
5. A struct or enum declared without `@copy` and `@linear` is affine: its values are destroyed implicitly everywhere
   (*since 0.0.7*; before, this needed `@affine`). Without a written destructor, the compiler provides an implicit,
   public, field-wise one (every field must be affine everywhere); a written one must be `@implicit pub` (see
   [Structs](../items/structs.md#affine-structs)). The destructor of a `@linear` type is always private: a `pub` one
   is a compile error (*since 0.0.9-preview*; before, only an `@implicit pub` one), since it would let every module
   destroy the values and the type would gain nothing over an affine one (see
   [Structs](../items/structs.md#linear-structs)).
6. A copy type has no destructor.

Linear types model resources and obligations that must be consumed explicitly. Every place where a value would be
destroyed implicitly — a variable or temporary going out of scope (also an unused call result, `discard e` and a `_`
target of unpacking), the old value of an assigned place, a field or owned object of a destroyed value — is a
compile error if the value (or a value stored in it or owned by it) is linear there, for example:

```text
error: value of linear type `Ticket` must be consumed: call `Ticket::redeem` or `Ticket::refund`
```

The error labels the declaration of the linear type, says why it is linear, and names the consuming functions
visible at that point: the type's associated functions and the free functions of its module taking a value of the
type, the functions of the current module taking one (*since 0.0.9-preview*; not the function the error is in), and
`T::drop` if it is explicit and visible. Where the value is consumed on some paths only, the error also labels the
branch on which it escapes, e.g. an `if` without `else`, with the hint to add an `else` that consumes it (*since
0.0.9-preview*). Reading a field does not consume the value, whether in the condition (`if o.id == 0 {
orders::ship(o) }`) or copied into a variable first, and moving a field out of a value of a type with a provided
destructor consumes it only on the paths that do so: the value must still be consumed on every other path (*since
0.0.9-preview*; before, a value consumed on some paths only was accepted, and destroyed implicitly on the others,
once one of its fields had been read or moved out). A fix that changes the type itself, such as removing `@linear`,
is suggested only in the type's own module. A struct or enum with a destructor is responsible for its fields: destroying it checks only the type
itself, not the types of its fields.

Two kinds of values hold no linear value even though their type could:

- an optional that is `none`: the payload taken out by a pattern (`if some(x) = o { .. }`, `while some(x) = a.pop()
  { .. }`, `match`) leaves `none` behind, and the optional is `none` on the branch where the pattern fails, so it
  may go out of scope afterwards — unless a mutable link to the optional (or to a value containing it) is created
  somewhere in the function: a value may then be stored into it through the link at any time, so it counts as
  possibly holding a value and must not go out of scope (let the callee return the value instead of storing it
  through a link);
- an empty growable array: a `[T]` of a linear `T` may be destroyed where the compiler proves it empty (see
  [Arrays of linear elements](#arrays-of-linear-elements)).

Destructors run in a fixed order. When several objects are destroyed together — all variables leaving a scope, an
object together with everything it owns — the destructors of all of them run first, *before* any of their storage
is released, in this order:

1. variables of the scope in reverse declaration order,
2. for each object: its own destructor before the destructors of the objects it owns,
3. owned fields in declaration order, elements in increasing index order.

A written destructor also runs when some fields of the object have been moved out (and not reassigned); the moved-out
fields are then skipped when the remaining fields are destroyed. A field the destructor reads can therefore never be
moved out of a value of the type: such a move is a compile error (see
[Partially moved objects](../hbc/destruction.md#partially-moved-objects)).

During this phase, the ownership structure of the objects being destroyed is frozen: destructors cannot move owners
into or out of them (except a destructor that unpacks its own receiver, see
[Partially moved objects](../hbc/destruction.md#partially-moved-objects)). Links between them stay valid until all destructors have run. The details are described in
[Destruction](../hbc/destruction.md).

### Arrays of linear elements

*Since 0.0.6* (D100; until 0.0.5 a runtime check `E`). The elements of a growable array of a linear type `T` (a
future, or a type whose destructor is explicit or not accessible where the array is destroyed) cannot be destroyed
implicitly. The array itself can: destroying an *empty* array destroys no element. So the destruction of such an
array is allowed where the compiler proves the array empty, and a compile error everywhere else — a static
obligation, the same with optimized and with full instrumentation, and never a runtime check.

```oof
mut ps := new [Future[i64]]
for i in 0..n { ps.push(thread::spawn { work(i) }) }
mut total := 0i64
for p in ps { total += p->join() }                    // consumes `ps`: empty by construction
mut qs := new [thread::spawn { 1i64 }, thread::spawn { 2i64 }]
while some(q) = qs.pop() { total += q->join() }       // `qs` is empty where `pop` returned `none`
```

The array is proven empty at its destruction if on every path to it, it was created empty (`new [T]`), consumed
by a `for` loop, emptied by a `pop` that returned `none` or tested to have length 0 (`a.len == 0` in an `if`,
`while` or `assume`, or the false branch of `a.len > 0`, `0 < a.len`, `a.len != 0`), and it has not been changed
since (no `push`, no call that is given the array; it is not shared-mutable and not reached through a dereference).
A link to the variable holding the array is allowed (*since 0.0.6*): the array may then change through the link, so
what a test showed holds only until the next call or write through a link. Otherwise the program is rejected:

```text
error: `ps` holds linear elements and may not be empty when it is destroyed
note: the compiler cannot prove it empty here: it is not known to have been emptied (by a consuming `for` loop, or
      by `pop` returning `none`) on every path
hint: consume the elements first: `for x in a { .. }` or `while some(x) = a.pop() { .. }`, or check it at run time
      with `assume a.len == 0` before the destruction
```

The error labels the declaration of the array, the `push`es that may have added the remaining elements and the
point of destruction; it says "is destroyed while it still holds an element" where an element was pushed and none
popped since. Where the compiler cannot see the emptiness (an array emptied by a function it was given to),
`assume a.len == 0` states it and checks it at run time (*since 0.0.6*, see [Assumptions](../hbc/assume.md)):

```oof
drain(&mut ps)          // pops every element
assume ps.len == 0      // checked at run time; a fact until the next call
```

Only a growable array destroyed on its own has an emptiness obligation. A struct with a field `[Future[T]]` cannot
be destroyed field-wise implicitly: an affine struct declares such a field optional and takes it out in its
`@implicit` destructor, where the array is emptied on its own ([Affine structs](../items/structs.md#affine-structs)).
