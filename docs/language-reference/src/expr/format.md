# Formatting: f-strings

An f-string is text with *holes*: expressions in braces, whose values are written into the text. A colon in a hole is
followed by the format.

```oof
use std.io

u8 main() {
    name := "oof"
    n := 42
    io::println(f"{name}: {n}, twice {n * 2}")
    io::println(f"[{n:>6}] [{n:<6}] [{n:06}] {n:#x}")    // width, zeros, hexadecimal
    io::println(f"{3.14159:.2} {{braces}}")              // `{{` writes a brace
    [char] label = f"item {n}"                           // a new text
    io::println(label)
    0
}
```

```text
oof: 42, twice 84
[    42] [42    ] [000042] 0x2a
3.14 {braces}
item 42
```

How f-strings are written is described under [Literals](../lexical/literals.md#f-strings).

## Where f-strings can be used

| Use | What happens |
|---|---|
| `io::print`, `io::println`, `io::eprint`, `io::eprintln` | written directly to the output; no memory is allocated |
| `out.write(..)` in an implementation of [`Fmt`](#implementing-fmt) | written directly to `out` |
| where a `[char]` is expected | becomes a new text |
| where a `[]char` or `&[char]` is expected | becomes a new text in a [temporary](index.md#places-and-values) |
| `f"..".len`, `f"..".find('-')` | the field or method of a new text |
| `f"..".to_str()` | a new text, where no type is expected |

The functions of `io` also take a single value: `io::println(x)` is `io::println(f"{x}")`.

Everywhere else, an f-string is an error, because it does not say which text is meant:

```oof,error
# use std.io
u0 show([]char text) { io::println(text) }

# u8 main() {
n := 7
show(f"item {n}")
a := f"item {n}"              // error: no type is expected
b := f"item {n}".to_str()     // a `[char]`
[]char c = f"item {n}"        // the text lives as long as `c`
#     io::println(f"{a} {b} {c}")
#     0
# }
```

A function that builds a text returns a `[char]`, not a `[]char`: the text would be destroyed at the end of the
function.

## Holes

The holes are evaluated from left to right. They read their values in place and never move them. These values can be
written:

| Type | Written as |
|---|---|
| integers | `42`, `-7` |
| `f32`, `f64` | with as many digits as are needed to read back the same number: `0.1`, `1e+20`, `inf` |
| `u1` | `true`, `false` |
| `char`, text (`[char]`, `[]char`, literals) | the text itself |
| enums without payloads, [enum sets](../items/enums.md#enum-sets) | the name of the variant: `NotFound` |
| optionals | `none`, `some(5)` |
| arrays, growable arrays, slices | `[1, 2, 3]` |
| links, owners | their target |
| raw pointers | the address: `0x7ffc5a1e2b40` |
| types that implement [`Fmt`](#implementing-fmt), tuples | see below |

A value of any other type is an error. For your own types, let the compiler write the formatting with `@impl(Fmt)`:

```oof
# use std.io
enum Color(Red, Green)

@impl(Fmt)
struct Pen(Color color, ?u32 width)

@impl(Fmt)
enum Shape(Dot, Line(u32 length))

# u8 main() {
pen := Pen(Color::Red, 3)
io::println(f"{pen}")
io::println(f"{pen:#}")                           // `#`: with the names of the enums
io::println(f"{[Shape::Dot, Shape::Line(4)]}")
#     0
# }
```

```text
Pen(color: Red, width: some(3))
Pen(color: Color::Red, width: some(3))
[Dot, Line(length: 4)]
```

### Links and owners in a derived `Fmt`

With `@impl(Fmt)`, a field that is an owner is written with its whole target, because the target is a part of the
value. A field that is a link is only written as `&` and the type of its target. Otherwise, a list whose nodes link
back to the node before would be written forever:

```oof
use std.io

@impl(Fmt)
struct Node(u32 v, ?*mut Node next, ?&mut Node prev)

u8 main() {
    mut head := Node(1, some(new Node(2, none, none)), none)
    head.next?!.prev = &mut head
    io::println(f"{head}")
    0
}
```

```text
Node(v: 1, next: some(Node(v: 2, next: none, prev: some(&Node))), prev: none)
```

A link that stands in a hole itself is written as its target.

## Format specifications

The format of a hole follows the colon:

```ebnf
format_spec = [ [ fill ] align ] [ "#" ] [ "0" ] [ width ] [ "." precision ] [ radix ]
            | "trace" ;
align       = "<" | ">" | "^" ;
radix       = "x" | "X" | "o" | "b" ;
```

| Part | Meaning | Example | Result |
|---|---|---|---|
| width | at least this many bytes, filled up with spaces | `{42:6}` | `    42` |
| align | `<` left, `>` right, `^` centered; otherwise numbers are right-aligned and everything else left-aligned | `{42:<6}` | `42    ` |
| fill | another character than a space, before the align | `{42:*>6}` | `****42` |
| `0` | fills with zeros after the sign | `{-42:06}` | `-00042` |
| precision | digits after the point; for text, the largest length | `{3.14159:.2}`, `{"hello":.3}` | `3.14`, `hel` |
| radix | an integer in hexadecimal (`x`, `X`), octal (`o`) or binary (`b`) | `{42:x}` | `2a` |
| `#` with a radix | with the prefix `0x`, `0o` or `0b`, which counts for the width | `{42:#06x}` | `0x002a` |
| `#` alone | the *alternate form*: variants with the name of their enum | `{color:#}` | `Color::Red` |
| `trace` | where an error comes from ([Error traces](../errors.md#error-traces)) | `{e:trace}` | |

A negative number with a radix is written as its bits: `{-1i8:x}` is `ff`.

All parts can be used for numbers, `u1`, `char`, text, raw pointers and variants of enums without payloads, as far as
they make sense: a radix needs an integer. For sequences and types with a `Fmt`, only `#` is possible. It is passed on
to their elements and fields.

## Implementing `Fmt`

To write the formatting of a type yourself, implement the trait `Fmt` with the method `fmt`. It writes the value to
the formatter `out`:

```oof
use std.io

struct Celsius(f64 degrees)

impl Fmt for Celsius {
    u0 .fmt(&mut Formatter out) { out.write(f"{this.degrees:.1} °C") }
}

struct Reading([]char room, Celsius temperature)

impl Fmt for Reading {
    u0 .fmt(&mut Formatter out) {
        out.write(f"{this.room}: {this.temperature}")  // uses the `fmt` of `Celsius`
        if out.alternate() { out.write(" (measured)") }     // for `{r:#}`
    }
}

u8 main() {
    r := Reading("kitchen", Celsius(21.5))
    io::println(f"{r}")
    io::println(f"{r:#}")
    0
}
```

```text
kitchen: 21.5 °C
kitchen: 21.5 °C (measured)
```

- `out.write(x)` takes an f-string or a single value.
- `out.alternate()` tells whether the value is written with `#`.
- A hole in `fmt` does not pass the `#` on by itself. Write `{this.color:#}`, or `this.color.fmt(out)` to use the same
  form as the whole value.

See [std.fmt](../../../stdlib-reference/book/fmt.html).
