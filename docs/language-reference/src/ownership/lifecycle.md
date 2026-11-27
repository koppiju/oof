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

Places that are uninitialized or moved-out at that point are skipped. Copy types have no destruction.

Destroying a value of a struct or enum without `copy` first runs its destructor, if it is run implicitly (see below),
and then destroys its fields (the payload of the variant it holds) in declaration order. Copy types have no
destruction. Destroying an owner destroys its target and frees the allocation; if the target has been (partially)
moved out, only its remaining parts are destroyed before the allocation is freed.

## Destructors

*Revised in 0.0.5 (D82b).* Every struct and enum declared without `copy` has a destructor, an associated function
`u0 drop(Self self)` in an inherent impl: written in the source, or provided by the compiler. Whether values may be
destroyed implicitly — go out of scope, be overwritten, be `discard`ed, be destroyed as part of another value —
depends on it:

| declaration | destructor | values are destroyed implicitly |
|---|---|---|
| `struct T(..)` / `enum T(..)` | provided: explicit, private, field-wise | never (*linear*) |
| `@affine struct T(..)` / `@affine enum T(..)` | provided: implicit, public, field-wise | everywhere (*affine*) |
| `u0 drop(Self self) { .. }` | written, explicit | never (*linear*) |
| `@implicit u0 drop(Self self) { .. }` | written, implicit, private | inside the declaring module only |
| `@implicit pub u0 drop(Self self) { .. }` | written, implicit, public | everywhere |

```oof
struct File(i32 fd)                 // linear: consumed by `File::drop(f)` or another consuming function

@affine struct Buffer([u8] data)    // affine: destroyed field-wise where it goes out of scope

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
   (`discard x` destroys a value early). It makes the type affine where it is visible: inside the declaring module
   for a private one, everywhere for an `@implicit pub` one. Elsewhere the type stays linear: values must be moved
   back into the module (or into one of its consuming functions) to be destroyed.
3. An `@implicit` destructor runs on a copy of the destroyed value, whose fields are destroyed after it returns. Its
   receiver therefore cannot be `mut`, and the only fields it can move out of `self` are optional ones, which are
   *taken* (left `none`, also in the destroyed value). The fields left at its end must be affine: a field holding a
   linear value that is not taken and consumed on every path is a compile error.
4. A struct or enum declared without `copy`, without `@affine` and without a written destructor gets the *provided*
   destructor `u0 drop(Self self) {}`: explicit, private and field-wise. Its fields must be affine in the declaring
   module. Moving the fields out of a value of such a type (unpacking it) consumes the value as well: the provided
   destructor has nothing left to do (see [Structs](../items/structs.md#linear-structs)).
5. `@affine` promises implicit destruction everywhere: without a written destructor, the compiler provides an
   implicit, public, field-wise one (every field must be affine everywhere); a written one must be
   `@implicit pub` (see [Structs](../items/structs.md#affine-structs)).
6. A copy type has no destructor.

Linear types model resources and obligations that must be consumed explicitly. Every place where a value would be
destroyed implicitly — a variable or temporary going out of scope (also an unused call result, `discard e` and a `_`
target of unpacking), the old value of an assigned place, a field or owned object of a destroyed value — is a
compile error if the value (or a value stored in it or owned by it) is linear there, for example:

```text
error: value of linear type `Ticket` must be consumed: call `Ticket::redeem` or `Ticket::refund`
```

The error labels the declaration of the linear type, says why it is linear, and names the consuming functions
visible at that point: the type's associated functions taking a value of the type, and `T::drop` if it is explicit
and visible. A struct or enum with a destructor is responsible for its fields: destroying it checks only the type
itself, not the types of its fields.

Two kinds of values hold no linear value even though their type could:

- an optional that is `none`: the payload taken out by a pattern (`if some(x) = o { .. }`, `while some(x) = a.pop()
  { .. }`, `match`) leaves `none` behind, and the optional is `none` on the branch where the pattern fails, so it
  may go out of scope afterwards — unless a mutable link to the optional (or to a value containing it) is created
  somewhere in the function: a value may then be stored into it through the link at any time, so it counts as
  possibly holding a value and must not go out of scope (let the callee return the value instead of storing it
  through a link);
- an empty growable array: a `[T]` of a linear `T` may be destroyed, and its destruction is preceded by the runtime
  check `E` that it is empty ([emptiness](../hbc/runtime-checks.md#emptiness)), proven statically where the
  compiler knows the array is empty (e.g. right after `pop` returned `none`).

Destructors run in a fixed order. When several objects are destroyed together — all variables leaving a scope, an
object together with everything it owns — the destructors of all of them run first, *before* any of their storage
is released, in this order:

1. variables of the scope in reverse declaration order,
2. for each object: its own destructor before the destructors of the objects it owns,
3. owned fields in declaration order, elements in increasing index order.

A written destructor also runs when some fields of the object have been moved out (and not reassigned); the moved-out
fields are then skipped when the remaining fields are destroyed, and accessing them in the destructor is an
initialization error, checked at run time where the compiler cannot tell (see
[Partially moved objects](../hbc/destruction.md#partially-moved-objects)).

During this phase, the ownership structure of the objects being destroyed is frozen: destructors cannot move owners
into or out of them. Links between them stay valid until all destructors have run. The details are described in
[Destruction](../hbc/destruction.md).
