# Literals

## Integer literals

```text
int_literal = ( dec_digits | "0x" hex_digits | "0b" bin_digits | "0o" oct_digits ) [ int_suffix ] ;
dec_digits  = digit { digit | "_" } ;
hex_digits  = hex_digit { hex_digit | "_" } ;      // 0-9, a-f, A-F
bin_digits  = ( "0" | "1" ) { "0" | "1" | "_" } ;
oct_digits  = ( "0" .. "7" ) { "0" .. "7" | "_" } ;
int_suffix  = "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" ;
```

Underscores are digit separators and have no value: `1_000_000`. Integer literals are never negative; `-5` is the
unary minus operator applied to `5`. The value of a literal must lie in the range `0 ..= u64::MAX`.

**Type.** A literal with a suffix has the type of its suffix, and its value must be representable in that type.
A literal without a suffix is *untyped*: it takes the type that its context requires (the declared type of a
variable, a parameter type, the type of the other operand of a binary operator, ...). If the context does not
determine an integer type, the literal has type `i32` if its value fits, `i64` otherwise, and `u64` if it does not
fit `i64` either. It is a compile error if the value is not representable in the type taken from the context.

```oof
u8  a = 200         // ok
u8  b = 300         // error: 300 does not fit u8
c := 7              // i32
d := 7u64           // u64
f64 e = 3           // ok: an untyped integer literal may take a floating point type
```

## Floating point literals

```text
float_literal = dec_digits "." dec_digits [ exponent ] [ float_suffix ]
              | dec_digits exponent [ float_suffix ]
              | dec_digits float_suffix ;
exponent      = ( "e" | "E" ) [ "+" | "-" ] dec_digits ;
float_suffix  = "f32" | "f64" ;
```

An unsuffixed floating point literal takes a floating point type from its context and defaults to `f64`.

## Boolean literals

`true` and `false`, of type `bool`.

## Character literals

```text
char_literal = "'" ( ascii character except "'", "\" and line feed | escape ) "'" ;
escape       = "\n" | "\r" | "\t" | "\0" | "\\" | "\'" | "\"" | "\x" hex_digit hex_digit ;
```

A character literal denotes a single byte and has type `char`.

## String literals

```text
string_literal = '"' { utf-8 character except '"', "\" and line feed | escape } '"' ;
```

A string literal denotes a sequence of bytes (the UTF-8 encoding of its content, with escapes replaced).
Its type is `&[char]`, a link to statically allocated, immutable storage that lives for the entire execution of the
program. No terminating zero byte is part of the slice; the compiler stores one after the last byte so that
string literals can be passed to C functions expecting zero-terminated strings (see [FFI](../unsafe.md)).

## The `none` literal

`none` denotes the empty value of every optional type `?T`; see [Optionals](../types/optionals.md).
