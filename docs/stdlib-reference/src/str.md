# std.str

Text: searching, trimming, splitting and parsing. Characters are bytes (`char`); text is a growable `[char]` or a
view `[]char`.

```oof
use std.str
```

The operations are *methods of `[]char`*, declared by this module with an
[inherent impl of a built-in type](../../language-reference/book/items/traits.html#the-orphan-rule), which only the
standard library may write. They apply to string literals, slices and growable arrays alike: an array or growable
array has the methods of the slice of its elements. So `"a,b".split(',')`, `line.trim()` and
`name.starts_with("x")` all work. The methods exist in a program that uses this module; the `use std.str` of any
module of the program brings them in.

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
| `pub u1 .starts_with([]char prefix)` | Whether the text starts with `prefix`; true for an empty `prefix`. |
| `pub u1 .ends_with([]char suffix)` | Whether the text ends with `suffix`; true for an empty `suffix`. |
| `pub ?usize .find([]char needle)` | The first index at which `needle` occurs, or `none`; an empty `needle` occurs at 0. |
| `pub ?usize .find_char(char c)` | The first index of the byte `c`, or `none`. |
| `pub ?usize .rfind_char(char c)` | The last index of the byte `c`, or `none`. |
| `pub u1 .contains([]char needle)` | Whether `needle` occurs in the text. |
| `pub []char .trim_start()` | The text without leading white space (see `is_space`): a slice of it. |
| `pub []char .trim_end()` | The text without trailing white space: a slice of it. |
| `pub []char .trim()` | The text without leading and trailing white space: a slice of it, nothing is copied. |
| `pub [[char]] .split(char sep)` | The parts between the occurrences of the byte `sep`, as new strings: `"a,,b"` gives `"a"`, `""`, `"b"`; `""` gives one empty part. |
| `pub [[char]] .lines()` | The lines without their line breaks (`\n` or `\r\n`), as new strings; a line break at the end starts no further line, and `""` has no lines. |
| `pub u64 .parse_u64() !ParseErr` | The decimal number the text is: digits with an optional `+`, nothing else (no spaces). `std.num::parse[u64]`. |
| `pub i64 .parse_i64() !ParseErr` | The decimal number the text is, with an optional sign (`-12`, `+7`, `42`). `std.num::parse[i64]`. |

The parse methods fail with `ParseErr` (re-exported from [`std.num`](num.md#digits-and-parsing):
`pub use std.num::{ParseErr}`): `EMPTY` without a digit, `INVALID_DIGIT` for any other character, `OVERFLOW` for a
number out of range. Trim the text first if it may have spaces around it.

## Functions

| Function | Description |
|---|---|
| `pub u1 is_space(char c)` | Whether `c` is a space, tab, line feed, carriage return, vertical tab or form feed. |
| `pub u1 is_digit(char c)` | Whether `c` is an ASCII digit `0`–`9`. |

## Example

```oof
use std.io
use std.str

u8 main() {
    line := "  name = Ada Lovelace  "
    t := line.trim()
    io::println(f"[{t}] {t.starts_with("name")} {t.find("=") ?? 0} {t.contains("Ada")}")
    for part in "a,,b".split(',') { io::print(f"<{part}>") }
    io::println("")
    for l in "one\r\ntwo\n\nthree\n".lines() { io::print(f"<{l}>") }
    io::println("")
    n := " 42 ".trim().parse_i64() catch { 0 }
    bad := "4x2".parse_u64() catch e {
        io::println(f"error: {e}")
        0
    }
    io::println(f"{n} {bad} {str::is_digit('7')} {"abc" < "abd"}")
    0
}
```

```text
[name = Ada Lovelace] true 5 true
<a><><b>
<one><two><><three>
error: INVALID_DIGIT
42 0 true true
```
