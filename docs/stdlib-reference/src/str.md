# std.str

Searching, trimming and splitting text.

```oof
use std.io

u8 main() {
    line := "  name = Ada Lovelace  "
    io::println(line.trim())
    io::println(line.contains("Ada"))
    io::println(line.find("=") else 0)

    for part in "red,green,blue".split(',') { io::println(part) }
    0
}
```

```text
name = Ada Lovelace
true
7
red
green
blue
```

The methods need no `use`. They are declared for `[]char`, a view of text, and work for string literals and for
growable text (`[char]`) too. In oof, a `char` is one byte. Text in UTF-8 is allowed, but a character outside ASCII
takes several bytes, and positions and lengths count bytes.

None of the methods fails or panics, and only `split` and `lines` allocate memory. More methods for text:

- `starts_with`, `ends_with`, `get` and others are methods of every slice, see [`std.slice`](slice.md).
- Methods that create a new text (`to_upper`, `replace`, `join`, ...) are in [`std.string`](string.md).
- Numbers are read from text with `u32::parse(s)`, see [`std.num`](num.md#int-parse).
- `a == b` and `a < b` compare text byte by byte, see [`std.cmp`](cmp.md).

## Searching

### `contains` {#contains}

```oof,item
@pure pub u1 .contains([]char needle)
```

Whether `needle` occurs in the text.

### `find` {#find}

```oof,item
@pure pub ?usize .find([]char needle)
```

The position at which `needle` occurs first, or `none`. An empty `needle` occurs at 0.

### `find_char`, `rfind_char` {#find_char}

```oof,item
@pure pub ?usize .find_char(char c)
@pure pub ?usize .rfind_char(char c)
```

The position of the first and of the last `c` in the text, or `none`.

## Trimming

### `trim`, `trim_start`, `trim_end` {#trim}

```oof,item
@pure pub []char .trim()
@pure pub []char .trim_start()
@pure pub []char .trim_end()
```

The text without white space at both ends, at the start or at the end. White space is what
[`is_space`](#char-is_space) accepts. The result is a slice of the original text; nothing is copied, so it can only be
used as long as that text exists.

## Splitting

### `split` {#split}

```oof,item
@pure pub [[char]] .split(char sep)
```

The parts between the occurrences of `sep`, as new texts. Separators next to each other give an empty part: `"a,,b"`
becomes `a`, an empty text and `b`. An empty text gives one empty part.

### `lines` {#lines}

```oof,item
@pure pub [[char]] .lines()
```

The lines of the text, as new texts without their line breaks (`\n` or `\r\n`). A line break at the end does not start
another line, and an empty text has no lines.

```oof
use std.io

u8 main() {
    for line in "one\r\ntwo\n\nthree\n".lines() { io::println(f"<{line}>") }
    0
}
```

```text
<one>
<two>
<>
<three>
```

## Kinds of characters

### `is_space` {#char-is_space}

```oof,item
@pure pub u1 .is_space()
```

Whether the character is a space, a tab, a line feed, a carriage return, a vertical tab or a form feed.

### `is_digit` {#char-is_digit}

```oof,item
@pure pub u1 .is_digit()
```

Whether the character is one of `0` to `9`.
