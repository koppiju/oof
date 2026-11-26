# std.fmt

*Since 0.0.7.* Formatting: the trait of the values that can be written into an
[f-string](../../language-reference/book/expr/format.html), and the formatter f-strings are written to. `Fmt` and
`Formatter` are re-exported by the [prelude](prelude.md).

```oof
pub copy struct Formatter(#mut u8 sink)

pub trait Fmt {
    u0 .fmt(&mut Formatter out)
    [char] .to_str() { f"{this}".to_str() }
}
```

- `Formatter`: where formatted text goes, standard output or a text buffer. It is made by the compiler for
  `io::print`, `io::println` and `.to_str()`; an implementation of `Fmt` receives it and writes with
  `out.write(x)`, where `x` is an f-string or a single value: `out.write(f"({this.x}, {this.y})")`.
- `Fmt`: implemented by the numbers, `u1`, `char` and the strings `[]char`, `[N]char` and `[char]`, by
  `@impl(Fmt)` for a struct whose fields implement it (written `Point(x: 1, y: -2)`), and by hand:

```oof
@impl(Fmt) copy struct Point(i32 x, i32 y)

@affine struct Celsius(f64 degrees)

impl Fmt for Celsius {
    u0 .fmt(&mut Formatter out) { out.write(f"{this.degrees:.1} °C") }
}

io::println(f"{Point(1, -2)} at {Celsius(21.5)}")   // Point(x: 1, y: -2) at 21.5 °C
[char] s = Point(1, 2).to_str()                     // "Point(x: 1, y: 2)"
```

`to_str()` formats the value into a new growable array. Format specifications (`{x:>8}`) apply to numbers, `u1`,
`char` and strings; a `fmt` implementation formats its value as a whole.
