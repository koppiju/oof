# std.string

Building text: copying, concatenating, changing case, replacing, repeating and joining. Every operation returns a
new growable `[char]`, owned by the caller.

```oof
use std.string
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.string` is needed only to name its items through the module (`string::x`).

Like those of [`std.str`](str.md), the operations are methods of built-in types, declared by this module: methods
of `[]char` (which string literals, slices and growable arrays have) and of lists of text. An f-string becomes text
where `[char]` is expected (`[char] s = f"x = {x}"`), or with `.to_str()`; searching, trimming and splitting are in
`std.str`.

Nothing here fails; every method allocates its result (and running out of memory ends the program like every
allocation). The receiver and the arguments are only read.

## Methods of `[]char`

```oof
impl []char { .. }
```

| Method | Description |
|---|---|
| `pub [char] .copy()` | A copy of the text as a new growable array: `"ada".copy()`. |
| `pub [char] .concat([]char other)` | The text followed by `other`, as a new string. |
| `pub [char] .to_upper()` | A copy with the ASCII letters in upper case; other bytes unchanged. |
| `pub [char] .to_lower()` | A copy with the ASCII letters in lower case; other bytes unchanged. |
| `pub [char] .replace([]char from, []char to)` | A copy with every occurrence of `from` replaced by `to`, from left to right without overlaps; a plain copy if `from` is empty. |
| `pub [char] .repeat(usize n)` | The text repeated `n` times. |

## Joining lists of text

```oof
impl [][char] { .. }
impl [][]char { .. }
```

| Method | Description |
|---|---|
| `pub [char] .join([]char sep)` | Of a list of `[char]` (a `[][char]`, or a `[[char]]` such as the result of `split`): the parts with `sep` between each two of them; `""` for no parts. |
| `pub [char] .join([]char sep)` | Of a list of slices `[][]char`: the same. |

## Example

```oof
use std.io

u8 main() {
    parts := "x y z".split(' ')
    io::println(parts.join(", "))
    io::println(f"{"MiXed".to_upper()} {"MiXed".to_lower()} {"ab".repeat(3)}")
    io::println(f"{"a-b-c".replace("-", " + ")} {"foo".concat("bar")}")
    mut s := "growable".copy()
    s.push('!')
    io::println(s)
    0
}
```

```text
x, y, z
MIXED mixed ababab
a + b + c foobar
growable!
```
