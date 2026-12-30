# Literals

A literal is a value written directly in the code.

```oof
# use std.io
# u8 main() {
count := 1_000_000        // an integer
mask := 0xffu8            // an integer of type `u8`, in hexadecimal
ratio := 0.25             // a floating point number
ready := true             // a truth value
newline := '\n'           // a character
name := "Ada"             // text
greeting := f"Hi {name}".to_str()  // text with a value inside
#     io::println(f"{count} {mask} {ratio} {ready} {newline as u8} {greeting}")
#     0
# }
```

## Integer literals

```ebnf
int_literal = ( dec_digits | "0x" hex_digits | "0b" bin_digits | "0o" oct_digits ) [ int_suffix ] ;
dec_digits  = digit { digit | "_" } ;
hex_digits  = hex_digit { hex_digit | "_" } ;      // 0-9, a-f, A-F
bin_digits  = ( "0" | "1" ) { "0" | "1" | "_" } ;
oct_digits  = ( "0" .. "7" ) { "0" .. "7" | "_" } ;
int_suffix  = "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" ;
```

Integers are written in decimal, hexadecimal (`0x`), binary (`0b`) or octal (`0o`). Underscores between the digits
make long numbers readable and have no value. A literal is at most 2^64 - 1. There are no negative literals: `-5` is the
operator `-` applied to `5`.

**Type.** A suffix gives a literal its type: `7u64` is a `u64`. A literal without a suffix is *untyped*: it takes the
type that is needed where it stands, for example that of a declared variable, of a parameter, or of the other operand
of `+`. If nothing requires a type, it is an `i32` if the value fits, otherwise an `i64`, otherwise a `u64`.

The value must fit the type. An untyped integer literal can also become a floating point number, if that type can
hold the value exactly. `f32` holds every integer up to 2^24, `f64` every integer up to 2^53.

```oof,error
# @allow(unused_variable)
# u8 main() {
u8  a = 200
u8  b = 300         // error: 300 does not fit `u8`
c := 7              // `i32`
d := 7u64           // `u64`
f64 e = 3           // an integer literal for a floating point variable
f32 g = 16777217    // error: `f32` would round it to 16777216
f32 h = 16777217.0  // a floating point literal may be rounded
#     0
# }
```

## Floating point literals

```ebnf
float_literal = dec_digits "." dec_digits [ exponent ] [ float_suffix ]
              | dec_digits exponent [ float_suffix ]
              | dec_digits float_suffix ;
exponent      = ( "e" | "E" ) [ "+" | "-" ] dec_digits ;
float_suffix  = "f32" | "f64" ;
```

Examples are `1.5`, `2e3` (2000), `1.5e-3` and `1f32`. Without a suffix, the literal takes the floating point type
that is needed where it stands, or `f64`. The value is rounded to the nearest number the type can represent. A value
beyond the largest number of the type, such as `f32 x = 1e40`, is an error.

## Boolean literals

`true` and `false` are the values of the type `u1`.

## Character literals

```ebnf
char_literal = "'" ( ascii character except "'", "\" and line feed | escape ) "'" ;
escape       = "\n" | "\r" | "\t" | "\0" | "\\" | "\'" | "\"" | "\x" hex_digit hex_digit ;
```

A character literal such as `'a'` is one byte and has the type `char`. Characters outside of ASCII take several bytes,
so they are written as text: `"ä"`.

An *escape* stands for a character that cannot be written directly:

| Escape | Character |
|---|---|
| `\n`, `\r`, `\t` | line feed, carriage return, tab |
| `\0` | the zero byte |
| `\\`, `\'`, `\"` | backslash, single quote, double quote |
| `\x41` | the byte with this hexadecimal number |

## String literals

```ebnf
string_literal = '"' { utf-8 character except '"', "\" and line feed | escape } '"' ;
```

A string literal is text: a sequence of bytes in UTF-8. The bytes are part of the program and exist as long as it
runs, so using a literal copies nothing.

The type of `"Hello"` is `&[char; 5]`, a [link](../types/indirection.md#links) to an [array](../types/arrays.md) of
five bytes. Most functions take text as a [slice](../types/arrays.md#slices) `[]char`, which fits text of any length.
A string literal converts to it by itself:

```oof
use std.io

u0 greet([]char name) { io::println(name) }

u8 main() {
    greet("Ada")                         // converts to `[]char`
    mut []char title = "Dr."             // a variable for text of any length
    title = "Prof."
    greet(title)

    formal := title.len > 4
    // `[]char`, since the lengths differ
    answer := if formal { "yes" } else { "no" }
    greet(answer)
    0
}
```

```text
Ada
Prof.
yes
```

A variable declared as `s := "Hello"` has the type `&[char; 5]` and can only take other text of five bytes. Declare it
as `[]char` to assign text of any length.

After the last byte, the compiler stores a zero byte that is not part of the text. So a literal can be passed to C
functions, which expect it ([Unsafe code and FFI](../unsafe.md)).

### Raw strings

```ebnf
raw_string = "r" { "#" } '"' { utf-8 character except line feed } '"' { "#" } ;   // the same number of "#"
```

In a raw string, a backslash is an ordinary character. This suits texts with many backslashes, such as search patterns
and paths of Windows. If the text contains a `"`, write a `#` before and after the quotes. If it contains `"#`, write
two, and so on:

```oof
# use std.io
# u8 main() {
io::println(r"\d+\.\d*")                  // the same text as "\\d+\\.\\d*"
io::println(r"C:\new\table")
io::println(r#"{"path": "C:\new"}"#)
#     0
# }
```

```text
\d+\.\d*
C:\new\table
{"path": "C:\new"}
```

A raw string has the same type as every other string literal. `r` has this meaning only directly before a `"`, or before
`#` and a `"`. Everywhere else it is an ordinary name.

### Texts over several lines

```ebnf
multi_line_string = '"""' line break { line } '"""'
                  | "r" { "#" } '"""' line break { line } '"""' { "#" } ;    // the same number of "#"
```

A `"` must be closed on its line, so that a forgotten quote is reported where it is missing. A text over several lines
stands between `"""` and `"""`:

```oof
use std.io

[]char HELP = """
    usage: copy [options] <from> <to>
      -f    replace the file <to>
      -h    show "this" text
    """

u8 main() {
    io::println(HELP)
    0
}
```

```text
usage: copy [options] <from> <to>
  -f    replace the file <to>
  -h    show "this" text
```

1. The text starts on the line after the opening quotes. Nothing else may follow them on their line.
2. The closing quotes stand on a line of their own. Their indentation is removed from every line of the text, so the text
   can be indented like the code around it. A line that is indented less, or with other blanks (tabs instead of spaces), is an
   error. Only empty lines need no indentation.
3. The line break before the closing quotes does not belong to the text. For a text that ends with a line break, leave an
   empty line before them, or write `\n` at the end of the last line.
4. A line break in the text is always the single byte `\n`, even if the lines of the source file end with `\r\n`.
5. The escapes are those of other strings. A `"` needs no escape; three in a row are written as `\"""`.

With `r` before the opening quotes, a backslash is an ordinary character here too. If the text contains `"""`, write `#`
as for other raw strings:

```oof
# use std.io
# u8 main() {
io::println(r"""
    \d+  a number
    \s*  blanks
    """)
#     0
# }
```

```text
\d+  a number
\s*  blanks
```

`f"""` starts an [f-string](#f-strings) over several lines.

The closing quotes must not follow the last line of the text directly, since their indentation has a meaning:

```oof,error
# use std.io
# u8 main() {
io::println("""
    usage:
      copy <from> <to>""")    // error: the closing quotes must be the first characters of their line
#     0
# }
```

## f-strings

```ebnf
f_string  = 'f"' { f_char } '"' | 'f"""' line break { line } '"""' ;
f_char    = utf-8 character except '"', "\", "{", "}" and line feed | escape | "{{" | "}}" | hole ;
hole      = "{" expression [ ":" format_spec ] "}" ;     // on one line; inside, `\"` stands for `"`
```

An f-string is text with *holes*. A hole is an expression in braces, and its value becomes part of the text:

```oof
# use std.io
# u8 main() {
name := "Ada"
n := 42
io::println(f"{name:>6} is {n}")   // `:>6` aligns the name to the right in 6 columns
io::println(f"{{n}} is {n + 1}")   // doubled braces are plain braces
#     0
# }
```

```text
   Ada is 42
{n} is 43
```

After a `:`, a hole can say how the value is written. This and where f-strings can be used is described under
[Formatting](../expr/format.md).

**Quotes in holes.** The expression in a hole is ordinary code, and may contain text literals, brackets, blocks and
other f-strings. Text in a hole may be written with plain or with escaped quotes:

```oof
# use std.io
# u8 main() {
io::println(f"{u32::parse("17")!!} {u32::parse(\"17\")!!}")
n := 3
io::println(f"{if n > 9 { "big" } else { "small" }:>8} {f"<{n}>".to_str()}")
#     0
# }
```

```text
17 17
   small <3>
```

A `:` starts the format only outside of brackets, literals and `::`.

**Several lines.** An f-string with `"` ends on the line where it starts. With `f"""`, it follows the rules of
[texts over several lines](#texts-over-several-lines). Each hole must end on its line:

```oof
# use std.io
# u8 main() {
name := "Ada"
n := 42
io::println(f"""
    Dear {name},
      your number is {n}.
    """)
#     0
# }
```

```text
Dear Ada,
  your number is 42.
```

## The `none` literal

`none` is the empty value of every optional type `?T`; see [Optionals](../types/optionals.md).
