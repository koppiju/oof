# std.str

Text: searching, trimming and splitting. Characters are bytes (`char`); text is a growable `[char]` or a
view `[]char`.

```oof
use std.str
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.str` is needed only to name its items through the module (`str::x`).

The operations are *methods of `[]char`*, declared by this module with an
[inherent impl of a built-in type](../../language-reference/book/items/traits.html#the-orphan-rule), which only the
standard library may write. They apply to string literals, slices and growable arrays alike: an array or growable
array has the methods of the slice of its elements. So `"a,b".split(',')`, `line.trim()` and
`name.starts_with("x")` all work.

Text is compared with the operators: `a == b` and `a < b` compare byte by byte. Building text (copying, joining,
replacing, changing case) is [`std.string`](string.md). Unicode is not handled: a `char` is a byte, and multi-byte
UTF-8 sequences are treated as several characters.

None of the methods fails or panics. Only `split` and `lines` allocate; the trimming methods return slices of
their receiver, which live as long as the text they were taken from.

## Methods of `[]char`

```oof
impl []char { .. }
```

| Method | Description |
|---|---|
| `pub ?usize .find([]char needle)` | The first index at which `needle` occurs, or `none`; an empty `needle` occurs at 0. |
| `pub ?usize .find_char(char c)` | The first index of the byte `c`, or `none`. |
| `pub ?usize .rfind_char(char c)` | The last index of the byte `c`, or `none`. |
| `pub u1 .contains([]char needle)` | Whether `needle` occurs in the text. |
| `pub []char .trim_start()` | The text without leading white space (see `is_space`). A slice of the text: it lives as long as the text. |
| `pub []char .trim_end()` | The text without trailing white space. A slice of the text. |
| `pub []char .trim()` | The text without leading and trailing white space. A slice of the text, nothing is copied: `"  a b ".trim()` is `"a b"`. |
| `pub [[char]] .split(char sep)` | The parts between the occurrences of the byte `sep`, as new strings: `"a,,b"` gives `"a"`, `""`, `"b"`; `""` gives one empty part. |
| `pub [[char]] .lines()` | The lines without their line breaks (`\n` or `\r\n`), as new strings. A line break at the end starts no further line; `""` has no lines. |

`starts_with` and `ends_with` of text are those of every slice ([`std.slice`](slice.md)), which this module loads.
Numbers are parsed with `u32::parse(s)` of [`std.num`](num.md).

## Methods of `char`

| Method | Description |
|---|---|
| `pub u1 .is_space()` | Whether the character is a space, tab, line feed, carriage return, vertical tab or form feed. |
| `pub u1 .is_digit()` | Whether the character is an ASCII digit `0`-`9`. |

## Example

```oof
use std.io

u8 main() {
    line := "  name = Ada Lovelace  "
    t := line.trim()
    io::println(f"[{t}] {t.starts_with("name")} {t.find("=") else 0} {t.contains("Ada")}")
    for part in "a,,b".split(',') { io::print(f"<{part}>") }
    io::println("")
    for l in "one\r\ntwo\n\nthree\n".lines() { io::print(f"<{l}>") }
    io::println("")
    n := i64::parse(" 42 ".trim()) catch { 0 }
    io::println(f"{n} {'7'.is_digit()} {' '.is_space()} {"abc" < "abd"}")
    0
}
```

```text
[name = Ada Lovelace] true 5 true
<a><><b>
<one><two><><three>
42 true true true
```
