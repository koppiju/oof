# Identifiers and keywords

```text
identifier = ( letter | "_" ) { letter | digit | "_" } ;
letter     = "a" .. "z" | "A" .. "Z" ;
digit      = "0" .. "9" ;
```

Identifiers are case sensitive. The identifier `_` alone is not a name; it is the *wildcard* used in patterns,
unpacking and to ignore values.

## Keywords

The following identifiers are reserved and cannot be used as names:

```text
as        assume    break     catch     class     context   continue  discard
else      ensure    enum      ext       extern    false     fn        for
if        impl      in        lock      loop      match     mut       new
none      oof       override  pub       return    Self      sizeof    some
static    struct    this      trait     true      typeof    unreachable
unsafe    use       while
```

`assume` is a keyword since 0.0.6 (see [Assumptions](../hbc/assume.md)), `unreachable` since 0.0.12 (preview; see
[`unreachable`](../expr/control-flow.md#unreachable)), `ensure` since 0.2.4 (preview; see
[Postconditions](../conditions.md#postconditions), and since 0.2.5 [loop invariants and the `ensure`
statement](../conditions.md#loop-invariants-and-ensure)); the optimizer hint `cix.hint::unreachable` keeps its name, as
a keyword may name a function that is called through its module. `ignore` was a keyword in the first drafts of
0.0.7; it is a function of the prelude (see [Owning raw pointers](../types/indirection.md#owning-raw-pointers)).

`static` has no meaning since 0.0.2 (it introduced global variables in 0.0.1) and `class` none since 0.0.5 (a class is
now a `struct`, see [Structs](../items/structs.md)); both stay reserved so that old code gets a clear error.

`errset` was a keyword until 0.0.9-preview (D228): errors are values of ordinary enums now (see
[Error handling](../errors.md)), and `errset` is an ordinary identifier. A declaration in the old form `errset E (
.. )` is still a compile error whose fix rewrites it ([Former error sets](../appendix/errsets.md)).

`sync`, `own` and `spawn` are *contextual* keywords (`own` only directly after `#`: `#own T`, *since 0.0.7*; `spawn`
only after `thread::` or `.` when a block or a call follows on the same line, D232). `code` starts a template only
directly before `{` on the same line, and `attr` an attribute declaration only at the start of an item before `(`
([Annotations in libraries](../items/annotations.md), *preview*); both are ordinary identifiers elsewhere. `context` is reserved: the
`context { .. }` blocks of earlier versions are an error with the fix `thread::spawn { .. }`.
`copy` and `linear` were modifiers before `struct` / `enum` until 0.0.7; the kind of a type is now an attribute
(`@copy struct Point(i32 x, i32 y)`, `@linear struct File(i32 fd)`), and both are ordinary identifiers. `empty` and
`all` denoted built-in error sets until 0.0.9-preview and are ordinary identifiers now (`List::empty()`). `sync` is a
modifier in declarations (`sync x := 0`) and a qualifier in types (`&sync T`, `&mut sync T`, `*mut sync T`, see
[Concurrency](../concurrency.md#shared-variables)), and an ordinary identifier elsewhere (`file.sync()`). It
replaced the modifier `smu` (D244), which stays reserved through 0.1.x: `smu` in these positions is an error whose fix
writes `sync` (`&smu T` becomes `&mut sync T`).

The names of the primitive types (`u0`, `u1`, `char`, `u8` … `u64`, `usize`, `i8` … `i64`, `isize`, `f32`, `f64`)
are not keywords but predeclared type names; they cannot be redeclared.

## No labels

oof has no loop labels: `break` and `continue` always apply to the innermost loop. A `'` followed by an identifier
that is not a character literal (`'outer`) is an error. To leave several nested loops at once, put them into a
function and use `return`.
