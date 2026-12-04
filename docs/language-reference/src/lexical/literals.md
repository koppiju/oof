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
For a floating point type this means *exactly* representable (*since 0.0.7*): `f32` holds every integer up to
2^24 = 16777216 and `f64` every integer up to 2^53 exactly, larger ones only if no rounding is needed. To accept the
rounding, write a float literal (`16777217.0`) or convert explicitly (`x as f32`).

```oof
u8  a = 200         // ok
u8  b = 300         // error: 300 does not fit u8
c := 7              // i32
d := 7u64           // u64
f64 e = 3           // ok: an untyped integer literal may take a floating point type
f32 g = 16777217    // error: not exactly representable in f32 (it would be rounded to 16777216)
```

## Floating point literals

```text
float_literal = dec_digits "." dec_digits [ exponent ] [ float_suffix ]
              | dec_digits exponent [ float_suffix ]
              | dec_digits float_suffix ;
exponent      = ( "e" | "E" ) [ "+" | "-" ] dec_digits ;
float_suffix  = "f32" | "f64" ;
```

An unsuffixed floating point literal takes a floating point type from its context and defaults to `f64`. It is a
compile error if its value lies beyond the largest finite value of its type (`f32 x = 1e40`, `1e40f32`); values
between are rounded to the nearest value of the type.

## Boolean literals

`true` and `false`, of type `u1`.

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

A string literal denotes a sequence of `N` bytes (the UTF-8 encoding of its content, with escapes replaced),
stored in statically allocated, immutable storage that lives for the entire execution of the program. Its type is
`&[char; N]` (*since 0.0.7*; before, `[]char`): a link to that array, one pointer at run time, whose length is
known at compile time. `"Hello"` has type `&[char; 5]`. No terminating zero byte is part of the array; the compiler
stores one after the last byte so that string literals can be passed to C functions expecting zero-terminated
strings (see [FFI](../unsafe.md)).

Where a slice `[]char` is expected (a parameter, a declared type, a field), the literal converts implicitly to it
([Conversions](../types/conversions.md)); only there is the pair of address and length built. Branches that yield
literals of different lengths meet in `[]char`:

```oof
s := "Hello"                          // &[char; 5]: no copy, no slice
io::println(s)                        // converts to []char here
[]char t = "x"                        // a slice right away
answer := if ok { "yes" } else { "no" } // []char: &[char; 3] and &[char; 2] meet in the slice type
n := s.len                            // 5, a constant
```

A variable of type `&[char; N]` only takes literals of the same length; declare it as `[]char` to assign texts of
different lengths.

## f-strings

*Since 0.0.7.*

```text
f_string  = 'f"' { utf-8 character except '"', "\", "{", "}" and line feed | escape | "{{" | "}}" | hole } '"' ;
hole      = "{" expression [ ":" format_spec ] "}" ;     // on one line; inside, `\"` stands for `"`
```

An f-string is text with *holes*: `f"x = {x}, {name:>8}"`. The text has the escapes of string literals, and `{{` /
`}}` stand for a brace. A hole holds an expression and optionally a format specification after a `:`; the hole and
with it the f-string end on the line where they start. f-strings are formatted where they are used; see
[Formatting](../expr/format.md).

The expression in a hole is ordinary code: string and char literals are written as everywhere else, with their own
quotes, and may contain braces and quotes of their own; a hole may also contain f-strings, blocks and brackets. A `:`
inside brackets, in a literal or in `::` does not start the format specification.

```oof
n := u32::parse("17")!!
io::println(f"{m.get("k")?!} {"{}"} {'"'} {f"<{n}>".to_str()} {if n > 9 { "big" } else { "small" }:>6}")
```

*Since 0.0.9*, a string literal in a hole may also be written with escaped quotes, as the text of the f-string would
spell a quote: inside a hole, `\"` stands for `"`, so `f"{u32::parse(\"17\")!!}"` and `f"{u32::parse("17")!!}"`
are the same. A string opened with `\"` ends at the next `\"`; its other escapes are those of string literals (a
quote inside it is written in the plain form, `"a\"b"`). Outside of string literals a hole has no escapes: `{{` in
a hole is two braces of code, and a string in a hole keeps its text (`f"{\"{{\"}"` writes `{{`).

A malformed f-string — a hole without its `}`, a string in a hole without its closing quote, a single `}` in the
text — is reported at the f-string, with the hole or brace and the start of the f-string marked; the rest of the
line after the f-string is read as usual.

## The `none` literal

`none` denotes the empty value of every optional type `?T`; see [Optionals](../types/optionals.md).
