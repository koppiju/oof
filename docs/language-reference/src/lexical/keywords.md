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
else      enum      errset    extend    extern    false     fn        for
if        impl      in        lock      loop      match     mut       new       none
oof       override  pub       return    Self      sizeof    some      static
struct    this      trait     true      typeof    unsafe    use       while
```

`assume` is a keyword since 0.0.6 (see [Assumptions](../hbc/assume.md)). `ignore` was a keyword in the first drafts of
0.0.7; it is a function of the prelude (see [Owning raw pointers](../types/indirection.md#owning-raw-pointers)).

`static` has no meaning since 0.0.2 (it introduced global variables in 0.0.1) and `class` none since 0.0.5 (a class is
now a `struct`, see [Structs](../items/structs.md)); both stay reserved so that old code gets a clear error.

`smu`, `empty`, `all`, `copy`, `linear` and `own` are *contextual* keywords (`own` only directly after `#`: `#own T`,
*since 0.0.7*). `copy` and `linear` are modifiers directly before `struct` or `enum` (`copy struct Point(i32 x, i32
y)`, *since 0.0.5*; `linear struct File(i32 fd)`, *since 0.0.7*) and ordinary identifiers elsewhere. `empty` and `all` denote the builtin error sets where an
error set is expected and are ordinary identifiers elsewhere (`List::empty()`). `smu` is a modifier in declarations
(`smu x := 0`) and a qualifier in types (`&smu T`, `*smu T`, see [Concurrency](../concurrency.md)), and an ordinary
identifier elsewhere.

The names of the primitive types (`u0`, `u1`, `char`, `u8` … `u64`, `usize`, `i8` … `i64`, `isize`, `f32`, `f64`)
are not keywords but predeclared type names; they cannot be redeclared.

## No labels

oof has no loop labels: `break` and `continue` always apply to the innermost loop. A `'` followed by an identifier
that is not a character literal (`'outer`) is an error. To leave several nested loops at once, put them into a
function and use `return`.
