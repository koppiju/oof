# std.fmt

How values become text. `Fmt` is the trait of all values that can be printed with `io::println(x)` or written into an
[f-string](../../language-reference/book/expr/format.html), as in `f"x = {x}"`. For your own types, `@impl(Fmt)` lets
the compiler implement it; implement it by hand to choose the text yourself.

```oof
use std.io

@impl(Fmt)
struct Point(i32 x, i32 y)

struct Celsius(f64 degrees)

impl Fmt for Celsius {
    u0 .fmt(&mut Formatter out) { out.write(f"{this.degrees:.1} °C") }
}

u8 main() {
    io::println(Point(1, -2))
    io::println(f"It is {Celsius(21.5)}.")
    [char] text = Point(3, 4).to_str()
    io::println(text.len)
    0
}
```

```text
Point(x: 1, y: -2)
It is 21.5 °C.
17
```

`Fmt` and `Formatter` are part of the [prelude](prelude.md), so they need no `use`. How to choose the width, the number
of decimals or the base of a number (`{x:>8.2}`, `{x:x}`) is described under
[format strings](../../language-reference/book/expr/format.html).

## The trait

### `Fmt` {#Fmt}

```oof,item
pub trait Fmt {
    /// Writes the value to `out`, usually with one `out.write(f"..")`. Check `out.alternate()` to support `{v:#}`;
    /// other format specifications do not apply to values written by `fmt`.
    u0 .fmt(&mut Formatter out)
    /// The formatted value as a new string, which the caller owns: `Point(1, 2).to_str()`, `f"x = {x}".to_str()`.
    [char] .to_str()
}
```

A value that can be written as text. An implementation defines `fmt`, usually with one call of `out.write`. `to_str` is
provided and returns the text as a new `[char]`.

These types implement `Fmt`:

- numbers, `u1`, `char` and text,
- arrays, slices and growable arrays whose elements do: `[1, 2, 3]`,
- optionals (`none`, `some(5)`) and owners `*T`, which are written like their value,
- enums whose variants hold no values, and error sets, by the name of the variant: `NotFound`,
- structs and enums declared `@impl(Fmt)`: `Point(x: 1, y: -2)`, `Circle(r: 1.5)`,
- the [collections](collections.md) and [ranges](range.md).

`{x:#}` asks for the *alternate form*, which an implementation can support by testing `out.alternate()`. For enums, the
alternate form includes the name of the type.

```oof
use std.io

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
    s := Shape::Square(2.0)
    io::println(f"{s} or {s:#}")
    t := Celsius(21.5)
    io::println(f"{t} or {t:#}")
    0
}
```

```text
Square(side: 2) or Shape::Square(side: 2)
21.5 °C or 21.500 degrees Celsius
```

## The formatter

### `Formatter` {#Formatter}

```oof,item
@affine
pub struct Formatter
```

The destination of the text, passed to `fmt`: standard output, standard error, or a new text. Programs do not create
one, and they cannot copy it: it is used through the link that `fmt` gets, until `fmt` returns. The compiler provides
its two methods:

- `out.write(x)` writes a value or an f-string: `out.write(f"({this.x}, {this.y})")`.
- `out.alternate()` returns whether the alternate form was asked for (`{x:#}`).

To write a field in the same form as the whole value, pass the formatter on: `this.x.fmt(out)`.

Writing never panics and returns no error. If a write fails, the formatter remembers it and ignores what follows. What
happens then depends on the function that was called: `io::print` and `io::println` ignore the failure,
[`io::try_print`](io.md) and `io::try_println` return it, and `to_str` panics if there was not enough memory for the
text. A part of the text may already have been written.

## Error traces

### `ErrorTrace` {#ErrorTrace}

```oof,item
@copy
pub struct ErrorTrace
```

The path of an error through the program: where it was raised, and every function that passed it on. `e.trace()` of a
caught error `e` returns it, and `{e:trace}` writes it into a text, one line for each place. Programs built without
error traces only say that there is none. See
[error traces](../../language-reference/book/errors.html#error-traces).
