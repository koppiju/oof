# Identifiers and keywords

```text
identifier = ( letter | "_" ) { letter | digit | "_" } ;
letter     = "a" .. "z" | "A" .. "Z" ;
digit      = "0" .. "9" ;
```

Identifiers are case sensitive. The identifier `_` alone is not a name; it is the *wildcard* used in patterns,
`unpack` and to ignore values.

## Keywords

The following identifiers are reserved and cannot be used as names:

```text
all       as        break     catch     continue  discard   else      empty
enum      errset    extend    extern    false     fn        for       if
impl      in        loop      match     mut       new       none      oof
override  pub       return    Self      sizeof    some      static    struct
this      trait     true      typeof    unpack    unsafe    use       var
while     with
```

The names of the primitive types (`u0`, `bool`, `char`, `u8` … `u64`, `usize`, `i8` … `i64`, `isize`, `f32`, `f64`)
are not keywords but predeclared type names; they cannot be redeclared.

## Labels

```text
label = "'" identifier ;
```

Labels name loops (`'outer: while ...`) and are the targets of `break 'outer` and `continue 'outer`.
