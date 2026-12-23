# Error sets

> **Removed (D228).** Errors are ordinary enum values now ([Enum sets](enums.md#enum-sets),
> [Error types](../errors.md#error-types)). An `errset` declaration is a compile error whose fix rewrites it: an
> enumeration `errset E ( A, B )` becomes `@copy enum E( A, B )`, a union `errset U = E | F` becomes the set alias
> `use E | F as U`. The predeclared sets `all` and `empty` were removed too; `errset`, `all` and `empty` are
> ordinary identifiers. This page describes the former error sets for reference.

An *error set* is a named, finite set of *error ids*. Functions declare the error set of the errors they can
return. How errors are thrown and handled is described in [Error handling](../errors.md).

```text
errset_decl = "errset" identifier
              ( "(" identifier { "," identifier } [ "," ] ")"
              | "=" errset_ref "|" errset_ref { "|" errset_ref } terminator ) ;
errset_ref  = path ;
```

There are two forms:

- An *enumeration* declares new error ids:

  ```oof
  errset IoErr ( NotFound, Denied, BrokenPipe )
  errset ParseErr ( BAD_TOKEN, UNEXPECTED_EOF )
  ```

  The ids are listed in parentheses, like the fields of a struct and the variants of an enum (*since 0.0.6*; braces
  are a compile error with a fix that replaces them).

- A *union* declares a set that contains every error id of its operands. It declares no new ids:

  ```oof
  errset AppErr = IoErr | ParseErr
  ```

*Since 0.0.9-preview (D228)*, `errset` is sugar for the [enum sets](enums.md#enum-sets) that replace it: an
enumeration `errset IoErr(NotFound, Denied)` declares the copy enum `IoErr` without payloads whose variants are the
error ids, and a union declares a named set, the type alias of the set of its operands. The name of an error set
stands for the set of its ids, so a value of `IoErr` is stored as a [variant id](enums.md#variant-ids) like a value
of a union, and everything below holds as before. `errset` will be replaced by `@copy enum` and `use A | B as U`.

## Error ids

Each error id belongs to exactly one enumeration: the error set that declares it. Its full name is
`Set::NAME`, for example `IoErr::NotFound`. Two enumerations that both declare `NotFound` declare two different
error ids. Unions do not create ids. `AppErr` above contains the ids `IoErr::NotFound`, ..., `ParseErr::BAD_TOKEN`,
and `AppErr::NotFound` names the same id as `IoErr::NotFound`.

Error ids are written in upper case by convention. The compiler does not enforce this.

## Rules

1. An enumeration declares at least one id. Within an enumeration, ids are unique.
2. Every operand of a union must name an error set. A union operand may be a union itself. Cycles of unions are a
   compile error.
3. A union must not name `all` or `empty` as an operand. `all` absorbs every other set, and `empty` has no effect.
4. A union whose operands contain two *different* ids with the same name is allowed. The name is then ambiguous
   inside the union: `AppErr::NotFound` is an error, and the id must be written through its enumeration
   (`IoErr::NotFound`).
5. The ids of an error set have the visibility of the set. A union can be `pub` only if all its operands are
   public.

## Set semantics

Error sets are compared by their contents. `S ⊆ T` holds if every error id of `S` is an id of `T`. Two sets with
the same ids are equal, whichever way they are written. This is how the compiler checks error forwarding
(see [Error handling](../errors.md#forwarding-errors)).

```oof
errset A ( X )
errset B ( Y )
errset AB = A | B
errset BA = B | A       // AB and BA are equal
```

## Built-in error sets

Two error sets were predeclared in every module (both removed: name the error types instead of `all`, and leave out
the error clause instead of `!empty`):

| Name | Contents |
|---|---|
| `empty` | no error ids. A function declared `!empty` cannot fail and is equivalent to one without an error set clause. |
| `all` | every error id of the program. `S ⊆ all` holds for every set `S`. |

`!all` is intended for functions that forward errors from callees they do not know statically, for example
through function pointers. A caller of an `!all` function must be prepared for any error.

## Aliases

*Since 0.0.8.* A [type alias](modules.md) of an error set stands for the set everywhere an error set is named: in
error set clauses (`!Failure`), unions, `oof::Failure::ID` and paths to its ids. `pub use Inner as Failure`
re-exports a set under another name; the ids stay those of `Inner`.

## Error sets as types

The name of an error set can be used as a type. A value of type `E` is one error id of `E`. Values of error set
types are created by naming an id (`IoErr::Denied`, of the type of the enumeration that declares the id, also when it
is named through a union) or by binding a caught error
(see [Error handling](../errors.md#binding-the-error)).

- Error set types are copy types.
- Two values of error set types can be compared with `==` and `!=`. Ids are equal only if they are the same id.
- A value of type `S` converts implicitly to type `T` if `S ⊆ T`.
- The representation is an unsigned integer of implementation-defined width, and the program assigns a unique
  non-zero value to each error id. Error set types cannot be converted with `as`.
- `u0` and `empty` are different types, and no value of type `empty` exists.
- *Since 0.0.9-preview (D228)*, error sets are [enum set types](enums.md#enum-sets): they combine with each other
  and with C-like enums by `|` and `&` in any type (`!IoErr | ParseErr`, `IoErr & AppErr`), and an error id
  converts to a set containing it like an enum variant.
- *Since 0.0.7 (D154)*, every error set type implements [`Fmt`](../../../stdlib-reference/book/fmt.html), combined
  sets and `all` included: `{e}` writes the id (`Denied`), `{e:#}` the id qualified by the set that declares it
  (`IoErr::Denied`, also for a value of type `AppErr`). `@impl(Fmt)` on an error set is redundant (a warning whose fix
  removes it); `@impl` with other traits cannot be written on error sets.

```oof
IoErr e = IoErr::Denied
AppErr a = e               // ok: IoErr ⊆ AppErr
IoErr b = a                // error: AppErr is not a subset of IoErr
```

Error ids carry no payload. To return details with an error, return a value of an [enum](enums.md#sum-types) or a
struct. Alternatively, store the details where the caller can reach them and throw a plain id.
