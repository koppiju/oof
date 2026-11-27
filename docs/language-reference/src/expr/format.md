# Formatting: f-strings

*Since 0.0.7* (D115; until 0.0.6 `io::println` took a format string with `%` placeholders and one argument per
placeholder, a form that is now an error with a fix).

An [f-string](../lexical/literals.md#f-strings) `f"x = {x}, y = {y:.2}"` formats the values of its holes into its
text. It is not a value of its own: it is formatted where it is used, without allocating, as

- the argument of `io::print` / `io::println` (written to standard output, see [std.io](../../../stdlib-reference/book/io.html)),
- the argument of `out.write(..)` in an implementation of `Fmt` (written to the formatter `out`), or
- the receiver of `.to_str()`, which collects the text in a new growable array `[char]`.

Anywhere else an f-string is an error with a fix that appends `.to_str()`. These sinks also take a single value
instead of an f-string: `io::println(x)` is `io::println(f"{x}")`.

```oof
name := "oof"
n := 42
io::println(f"{name}: {n} = 0x{n:x} = 0b{n:b}")    // oof: 42 = 0x2a = 0b101010
io::println(f"[{n:>6}] [{n:<6}] [{n:^6}] [{n:06}]") // [    42] [42    ] [  42  ] [000042]
io::println(f"{3.14159:.2} {{braces}}")             // 3.14 {braces}
[char] label = f"item {n}".to_str()
```

## Holes

A hole holds any expression, evaluated where the text is written: holes are evaluated from left to right, between
the writes of the text before them. Its value must be *formattable*:

| type | written as |
|---|---|
| integers | decimal digits (`-` for negative values) |
| `f32`, `f64` | the shortest of `%g`, e.g. `0.1`, `1e+20` |
| `u1` | `true`, `false` |
| `char` | the byte |
| `[]char`, `[char; N]` (string literals `&[char; N]` are links to one), `[char]` | the bytes of the string |
| error set types (*since 0.0.7, D154*) | the error id, `NOT_FOUND`; with `#` qualified by its set, `IoErr::NOT_FOUND` |
| types implementing [`Fmt`](../../../stdlib-reference/book/fmt.html) | as their `fmt` writes them |

Links and owners are formatted as their targets (`{r}` with `r: &Point` formats the `Point`); a value is never
moved or copied by a hole, it is read in place. Other types (optionals, arrays of numbers, enums without `Fmt`) are
errors with a hint: match the optional, implement `Fmt`, or format the parts. `@impl(Fmt)` lets the compiler
implement `Fmt` for a struct whose fields are formattable: `Point(x: 1, y: -2)`.

## Format specifications

```text
format_spec = [ [ fill ] align ] [ "#" ] [ "0" ] [ width ] [ "." precision ] [ radix ] ;
align       = "<" | ">" | "^" ;          // left, right, centered
radix       = "x" | "X" | "o" | "b" ;    // hexadecimal (lower, upper case), octal, binary
```

- `width` pads the value to at least that many bytes with `fill` (default space); numbers are aligned to the
  right, everything else to the left, unless `align` says otherwise. `0` pads numbers with zeros after the sign.
- `precision` is the number of digits after the point of a floating point number (`{x:.2}`), or the maximum length
  of a string.
- `radix` writes an integer in another base, without prefix; a negative signed integer is written as the bits of
  its type (`{-1i8:x}` is `ff`).
- `#`, the alternate form, writes an error id qualified by the error set that declares it: `{e:#}` is
  `IoErr::NOT_FOUND` where `{e}` is `NOT_FOUND`. An error id is padded and truncated like a string (`{e:<#20}`).

A specification applies to numbers, `u1`, `char`, strings and error ids; on a value written by its `fmt` it is an
error, and so is a radix on a value that is not an integer and `#` on a value that is not an error id.

## Implementing `Fmt`

```oof
struct Celsius(f64 degrees)

impl Fmt for Celsius {
    u0 .fmt(&mut Formatter out) { out.write(f"{this.degrees:.1} °C") }
}
```

`out.write(x)` writes an f-string or a single value to the formatter. A hole of a type implementing `Fmt` calls its
`fmt` with the formatter, so implementations compose; the call is an ordinary call for the analyses of hybrid
borrow checking.

> **Planned:** format values that can be stored and passed to user functions (a type for f-strings), and format
> specifications passed on to `fmt` implementations.
