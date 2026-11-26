# Object lifecycle

## Construction

Every struct and class type `T` has a field-wise constructor `T(f1, ..., fn)` taking the fields in declaration order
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

Destroying a value of a class type first runs its user-defined destructor, if it has one, and then destroys its
fields in declaration order. (A struct is a copy type, so it has no destruction.) Destroying an owner destroys its target and frees the allocation; if the target has been
(partially) moved out, only its remaining parts are destroyed before the allocation is freed.

## Destructors

```oof
class File(i32 fd)

impl File {
    u0 drop(Self self) {
        unsafe close(self.fd)
    }
}
```

A destructor is an associated function `u0 drop(Self self)` of a class or of an enum with payloads (a struct
cannot have one). It is called automatically; it cannot be called
explicitly unless it is marked `@explicit`, in which case it is *only* called explicitly and the compiler requires
every value of the type to be consumed by a call to `T::drop` (or moved elsewhere) on every path. A destructor that
is not `pub` cannot be invoked outside its module, so values of such a type must be moved back into their module to
be destroyed. These rules allow modelling resources that must be consumed explicitly (linear types).

Every place where a value would be destroyed implicitly — a variable or temporary going out of scope (also an unused
call result, `discard e` and a `_` target of unpacking), the old value of an assigned place, a field or owned object
of a destroyed value — is a compile error if the value (or a value stored in it or owned by it) has such a type, for
example:

```text
error: value of linear type `Ticket` must be consumed: call `Ticket::redeem` or `Ticket::refund`
```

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

The error names the consuming functions visible at that point: the type's associated functions taking a value of the
type, and `T::drop` if it is `@explicit`. Calling an `@explicit` destructor `T::drop(x)` runs its body and then
destroys the fields of `x` that the body did not move out (which must not be linear themselves).

Destructors run in a fixed order. When several objects are destroyed together — all variables leaving a scope, an
object together with everything it owns — the destructors of all of them run first, *before* any of their storage
is released, in this order:

1. variables of the scope in reverse declaration order,
2. for each object: its own destructor before the destructors of the objects it owns,
3. owned fields in declaration order, elements in increasing index order.

A destructor also runs when some fields of the object have been moved out (and not reassigned); the moved-out
fields are then skipped when the remaining fields are destroyed, and accessing them in the destructor is an
initialization error, checked at run time where the compiler cannot tell (see
[Partially moved objects](../hbc/destruction.md#partially-moved-objects)).

During this phase, the ownership structure of the objects being destroyed is frozen: destructors cannot move owners
into or out of them. Links between them stay valid until all destructors have run. The details are described in
[Destruction](../hbc/destruction.md).
