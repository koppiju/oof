# Formatting: f-strings

*Since 0.0.7* (D115; until 0.0.6 `io::println` took a format string with `%` placeholders and one argument per
placeholder, a form that is now an error with a fix).

An [f-string](../lexical/literals.md#f-strings) `f"x = {x}, y = {y:.2}"` formats the values of its holes into its
text. It is not a value of its own: it is formatted where it is used, without allocating, as

- the argument of `io::print` / `io::println` (written to standard output) and of `io::eprint` / `io::eprintln`
  (standard error, *since 0.0.8*), see [`std.io`](../../../stdlib-reference/book/io.html),
- the argument of `out.write(..)` in an implementation of `Fmt` (written to the formatter `out`),
- the receiver of `.to_str()`, which collects the text in a new growable array `[char]`, or
- where text is expected (*since 0.0.14*): an argument, a declaration with a type, an assignment, a return value, a
  field of a constructor, an element of a list literal, ...; the f-string is converted as with `.to_str()` (see
  [Conversions](../types/conversions.md#growable-arrays)). Text types are `[char]`, `[]char`, the read-only links
  `&[char]` and `&[]char`, and the `@implicit` `ext` types of text (`Path`), also where a generic parameter becomes
  one of them: `m.get(f"key{i}")` of a `Map[[]char, V]` (whose `get` takes `&K`). For `[char]` the new text is the
  value itself (moved into the parameter, variable or field); for a slice or a link the text is stored in a
  *temporary* that is destroyed at the end of the enclosing statement, or at the end of the variable's scope if
  the f-string initializes a declaration (`[]char s = f"x{i}"` borrows the text for the scope of `s`), like any
  value expression that is linked,
- the receiver of a method call or field access (*since 0.0.14*): `f"x{i}".len`, `f"{a}-{b}".find('-')`; the
  method is looked up on the temporary text `[char]`.

Printing and writing to a formatter take the direct path above and allocate no text; the other uses allocate it
once (`--report=allocs` lists them). Everything works without `.to_str()`, which stays for the places where no
text type is known.

Anywhere else an f-string is an error that says why: where no type is expected (`s := f".."`, the operands of `==`,
which meet in a common type), where the expected type is not text (`u32 n = f".."`), and where it is a type
parameter that the call does not fix (`show[T](T x)` called as `show(f"..")`: write `show[[char]](f"..")` or
`.to_str()`); the fix appends `.to_str()`. A function returning a slice or link (`[]char name() { f"..." }`) cannot
return the text of an f-string, which would be a temporary of the function: the error asks for the return type
`[char]`. In an overloaded call an f-string only matches the candidates that take text, so
`console::write_out(f"..")` selects `write_out([]char)` over `write_out([]u8)`. These sinks also take a single value
instead of an f-string: `io::println(x)` is `io::println(f"{x}")`.

```oof
name := "oof"
n := 42
io::println(f"{name}: {n} = 0x{n:x} = 0b{n:b}")    // oof: 42 = 0x2a = 0b101010
io::println(f"[{n:>6}] [{n:<6}] [{n:^6}] [{n:06}]") // [    42] [42    ] [  42  ] [000042]
io::println(f"{3.14159:.2} {{braces}}")             // 3.14 {braces}
[char] label = f"item {n}"                         // a new [char], like f"item {n}".to_str()
view(f"item {n}")                                  // view([]char s): a slice of the temporary text
```

## Holes

A hole holds any expression, evaluated where the text is written: holes are evaluated from left to right, between
the writes of the text before them. Its value must be *formattable*:

| type | written as |
|---|---|
| integers | decimal digits (`-` for negative values) |
| `f32`, `f64` | the `%g` form with the fewest significant digits (at least 6) that reads back as exactly the same value, e.g. `0.1`, `0.30000000000000004`, `1e+20`, `inf`; so `f64::parse(x.to_str())` is `x` for every finite `x` (*since 0.0.9*, before always 6 digits) |
| `u1` | `true`, `false` |
| `char` | the byte |
| `[]char`, `[char; N]` (string literals `&[char; N]` are links to one), `[char]` | the bytes of the string |
| enums without payloads and enum sets (*since 0.0.9-preview*, D228; before, error sets *since 0.0.7*, D154) | the variant, `NotFound`; with `#` qualified by its enum, `IoErr::NotFound` |
| raw pointers `#T`, `#mut T`, `#own T` (*preview*) | the address in lower-case hexadecimal with the prefix `0x`, `0x7ffc5a1e2b40`; null is `0x0` |
| optionals `?T` of formattable `T` (*since 0.0.7, D156*) | `none`, or `some(..)` with the payload |
| arrays `[T; N]`, slices `[]T` and growable arrays `[T]` of formattable `T` other than `char` (*since 0.0.14, D203*) | `[1, 2, 3]`, each element by its own formatting; nested sequences `[[1, 2], [3]]` |
| types implementing [`Fmt`](../../../stdlib-reference/book/fmt.html) | as their `fmt` writes them |

A raw pointer is written as its address only: formatting never reads through it, so it needs no `unsafe` and no
check, whatever the pointer points to (also an optional `?#T`: `none`, `some(0x55d0082b5310)`). Width, fill and
alignment pad it like a number (`{p:>16}`); a radix and `#` do not apply to it.

Links and owners are formatted as their targets (`{r}` with `r: &Point` formats the `Point`); a value is never
moved or copied by a hole, it is read in place. Other types (optionals or sequences of types without `Fmt`, enums
without `Fmt`) are errors with a hint: implement `Fmt`, or match the value and format its parts.

A sequence of characters is text, never a list: `[char]`, `[]char` and `[char; N]` print their bytes, and there is
no form that writes them as `['a', 'b']` (format the characters one by one for that). A sequence passes its formatter
on to its elements, so `{a:#}` writes each element in its alternate form, `[Color::Red, Color::Green]`, as a derived
`Fmt` does for fields. The other specifications (`{a:x}`, widths) do not apply to a sequence, as to any value written
by its `Fmt`: the formatter carries only the alternate form, so they are an error; format the elements for them.
`@impl(Fmt)` lets the compiler implement `Fmt` for a struct whose fields are formattable, `Point(x: 1, y: -2)`, and
for an enum, `Some(3)` (with `#` `Option::Some(3)`).

### Links and owners in a derived `Fmt`

*Since 0.0.7 (D156).* A derived `Fmt` writes the fields (payloads) of these types as follows:

- an optional `?T`: `none`, or `some(..)` with the payload written by the same rules;
- an owner `*T` / `*mut T`: its target, completely, in the same form (`#` reaches it). Owned data is part of the
  value, and ownership forms a tree, so this always ends;
- a raw pointer `#T` / `#mut T` / `#own T` (*preview*): its address, `0x55d0082b5310`, like in a hole;
- a link `&T` / `&mut T` (also inside an optional): shallowly, as `&` and the name of the target's type, `&Node`,
  in either form. The target is not written: a back link (`prev`, `parent`) would otherwise recurse forever.

```oof
@impl(Fmt)
struct Node(u32 v, ?*mut Node next, ?&mut Node prev)

// a list 1 <-> 2, `head` owns the second node, which links back to `head`
io::println(f"{head}")
// Node(v: 1, next: some(Node(v: 2, next: none, prev: some(&Node))), prev: none)
```

A field of a link type needs no `Fmt` of its target. A hole on a link value itself (`{r}`) still formats the target;
a hand-written `fmt` may follow links explicitly (`this.prev` in a hole).

## Format specifications

```text
format_spec = [ [ fill ] align ] [ "#" ] [ "0" ] [ width ] [ "." precision ] [ radix ]
            | "trace" ;                  // the error trace of a caught error (preview, D227)
align       = "<" | ">" | "^" ;          // left, right, centered
radix       = "x" | "X" | "o" | "b" ;    // hexadecimal (lower, upper case), octal, binary
```

- `width` pads the value to at least that many bytes with `fill` (default space); numbers are aligned to the
  right, everything else to the left, unless `align` says otherwise. `0` pads numbers with zeros after the sign.
- `precision` is the number of digits after the point of a floating point number (`{x:.2}`), or the maximum length
  of a string.
- `radix` writes an integer in another base, without prefix; a negative signed integer is written as the bits of
  its type (`{-1i8:x}` is `ff`). With `#` (*since 0.0.12, preview*) the prefix `0x`, `0o` or `0b` comes first
  (`{255u8:#x}` is `0xff`, `{255u8:#X}` is `0xFF`, `{5:#b}` is `0b101`); `0` pads with zeros after the prefix and the
  width includes it (`{42:#06x}` is `0x002a`).
- `#`, the alternate form, writes a name qualified by where it is declared: a variant of an enum by the enum (`{e:#}`
  is `IoErr::NotFound` where `{e}` is `NotFound`), also for an enum with a derived `Fmt`
  (`{c:#}` is `Color::Red` where `{c}` is `Red`; a generic enum is named without its type arguments,
  `Option::Some(3)`). A derived `Fmt` writes the payload in the alternate form too, so it reaches nested values:
  `{v:#}` writes `Option::Some(Color::Red)`, also through the fields of a struct with a derived `Fmt`. The variant
  of an enum without payloads that is not generic, or of an enum set, is padded and truncated like a string
  (`{e:<#20}`, `{c:>8}`), unless `Fmt` is implemented for it by hand.

`{e:trace}` (*preview, D227*) writes the [error trace](../errors.md#error-traces) of the caught error `e` instead of
its value, like `{e.trace()}`; it applies to the error bound by `catch e { .. }`, whatever its type, and to every
value of an enum set type or of an enum without payloads; a type that declares a method `trace` of its own keeps
it.

A specification applies to numbers, `u1`, `char`, strings, raw pointers (no radix and no `#`) and the
variants of such enums and sets. On a value
written by its `fmt` only `#` applies (any other specification is an error); a radix on a value that is not an
integer and `#` on a number without a radix, `u1`, `char` or string are errors too.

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

*Since 0.0.7 (D154).* `out.alternate()` tells whether the value is written in the alternate form (`{v:#}`, or a
payload of a derived `Fmt` under `#`). The holes of `out.write(..)` decide on the alternate form themselves: `{x}`
is written plainly, `{x:#}` in the alternate form, whatever `out` says (as in Rust's `write!`); `this.x.fmt(out)`
passes the formatter, and with it its alternate form, on:

```oof
impl Fmt for Tag {
    u0 .fmt(&mut Formatter out) {
        if out.alternate() { out.write("tag ") }
        this.color.fmt(out)         // `Color::Red` under `{t:#}`, else `Red`
    }
}
```

> **Planned:** format values that can be stored and passed to user functions (a type for f-strings), and the other
> format specifications passed on to `fmt` implementations.
