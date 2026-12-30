# std.fmt

Formatting: the trait of the values that can be written into an
[f-string](../../language-reference/book/expr/format.html), and the formatter f-strings are written to.

```oof
use std.fmt::{ Fmt, Formatter }      // both are also available through the prelude
```

The compiler turns an f-string into writes to a `Formatter`: [`io::print`](io.md) and friends write to standard
output or standard error, `.to_str()` to a new text buffer, and an implementation of `Fmt` writes its value with
`out.write(..)`.

## Items

```oof
pub struct Formatter(#mut u8 sink, u1 alt)

pub trait Fmt {
    u0 .fmt(&mut Formatter out)
    [char] .to_str() { f"{this}" }
}
```

| Item | Description |
|---|---|
| `pub struct Formatter` | Where formatted text goes. Made by the compiler and passed to `Fmt::fmt`; programs do not create one and cannot copy it, they use it through the link that `fmt` gets, until `fmt` returns. Its methods are provided by the compiler: `out.write(x)` writes a value or an f-string (`out.write(f"({this.x}, {this.y})")`), and `out.alternate()` tells whether the value is written in its alternate form. |
| `pub trait Fmt` | A value that can be written into a hole of an f-string (`{x}`) and printed with `io::println(x)`. |
| `u0 .fmt(&mut Formatter out)` | Writes the value to `out`, usually with one `out.write(f"..")`. `this` is only borrowed. |
| `[char] .to_str()` | The formatted value as a new string, owned by the caller: `Point(1, 2).to_str()`. |

**Writing never panics** (*preview*, D-2026-12-12d). `out.write(..)` does not fail and does not panic: the
formatter is a sink with a sticky error. The first failure (no memory left to grow the text of `.to_str()`, a failed
write of `io::try_print` and friends) is recorded, and every later write does nothing. When the value is written,
the caller looks at the recorded failure: `io::try_print` and friends fail with it (`!IoErr`), `.to_str()` panics with
"out of memory" (it cannot return an incomplete string), and `io::print` and friends ignore it as they ignore every
write error. Because the text is streamed, a failure after some pieces were written leaves those pieces written
(partial output). So the built-in implementations and those of `@impl(Fmt)` are free of panics, and `Fmt` stays
`u0 .fmt(&mut Formatter out)` without an error clause: a `fmt` written by hand panics only through its own code
(arithmetic, indexing, its own allocations such as a `.to_str()`), which the capability analysis reports at the call
in `@nopanic` code (`main` calls `Loud::fmt` here, which may panic).

**Who implements `Fmt`.** The numbers, `u1`, `char` and the strings `[]char`, `[N]char` and `[char]`; every enum
without payloads that is not generic and every enum set (written as the variant, `NotFound`; with `{e:#}` as
`IoErr::NotFound`; *since 0.0.9-preview*, before for error sets); every optional `?T` and owner `*T`
whose `T` implements it (`none` / `some(..)`; an owner as its target); arrays, slices and growable arrays of
elements that implement it (`[1, 2, 3]`, nested sequences nested; `#` reaches the elements, *since 0.0.8*); a struct or enum declared `@impl(Fmt)`
(written `Point(x: 1, y: -2)`, `Circle(r: 1.5)`; with `{v:#}` the variant is qualified by its enum,
`Shape::Square(side: 2)`; link fields are written shallowly as `&Node`); and any type that implements it by hand.

**Error traces** (*preview, D227*). `e.trace()` of a caught error `e` (of any type) returns a `pub struct ErrorTrace`, a copy of
the [error trace](../../language-reference/book/errors.html#error-traces) of the running thread if it belongs to
`e`. It implements `Fmt`: one site per line, oldest first (`raised at main.oof:9:29 in digit`), without a final line
break; `{e:trace}` writes the same. Programs do not create one otherwise.

**Format specifications.** `{x:>8}`, `{x:<8}`, `{x:.2}`, `{x:x}` and the like apply to numbers, `u1`, `char`,
strings and the variants of enums without payloads and enum sets. A value written by its `fmt` takes only `#`, its alternate form, and formats itself as a
whole. Inside `fmt`, the holes of `out.write(..)` choose their own form (`{x}` plain, `{x:#}` alternate);
`this.x.fmt(out)` passes the formatter and its form on.

## Example

```oof
use std.io

@impl(Fmt)
struct Point(i32 x, i32 y)

@impl(Fmt)
enum Shape(Circle(f64 r), Square(f64 side))

struct Celsius(f64 degrees)

impl Fmt for Celsius {
    u0 .fmt(&mut Formatter out) {
        if out.alternate() {
            out.write(f"{this.degrees:.3} degrees Celsius")
        } else {
            out.write(f"{this.degrees:.1} °C")
        }
    }
}

u8 main() {
    p := Point(1, -2)
    io::println(f"{p} {Shape::Circle(1.5)} {Shape::Square(2.0):#}")
    t := Celsius(21.5)
    io::println(f"{t} / {t:#}")
    [char] s = p.to_str()
    io::println(f"{s.len} characters: {s}")
    io::println(f"[{42:>6}] [{42:<6}] [{3.14159:.2}] [{255:x}]")
    0
}
```

```text
Point(x: 1, y: -2) Circle(r: 1.5) Shape::Square(side: 2)
21.5 °C / 21.500 degrees Celsius
18 characters: Point(x: 1, y: -2)
[    42] [42    ] [3.14] [ff]
```

## Planned

A `Writer` trait and formatting into a fixed `[]mut u8` buffer without allocation.
