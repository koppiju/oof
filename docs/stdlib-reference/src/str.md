# std.str

Searching, trimming, splitting, joining and changing text.

```oof
use std.io

u8 main() {
    line := "  name = Ada Lovelace  "
    io::println(line.trim())
    io::println(line.contains("Ada"))
    io::println(line.position("=") else 0)

    words := "red,green,blue".split(',')
    io::println(words.join(" + "))
    io::println("Ada".to_upper())

    mut s := "hello".copy()     // text that can grow
    s.push('!')
    io::println(s)
    0
}
```

```text
name = Ada Lovelace
true
7
red + green + blue
ADA
hello!
```

The methods need no `use`. They are declared for `[]char`, a view of text, and work for string literals and for
growable text (`[char]`) too. In oof, a `char` is one byte. Text in UTF-8 is allowed, but a character outside ASCII
takes several bytes, and positions and lengths count bytes.

The methods only read their receiver and their arguments, and none of them fails.

- The methods for [searching](#searching) and [trimming](#trimming) do not allocate memory. They return a position, a
  truth value or a part of the text.
- The methods for [splitting](#splitting) and for [new text](#new-text) allocate memory for the texts that they return.

To put values into a text, use an [f-string](../../language-reference/book/expr/format.html): `[char] s = f"x = {x}"`.
More methods for text:

- `starts_with`, `ends_with`, `get` and others are methods of every slice, see [`std.array`](array.md).
- Numbers are read from text with `u32::parse(s)`, see [`std.num`](num.md#int-parse).
- `a == b` and `a < b` compare text byte by byte, see [`std.cmp`](cmp.md).

## Searching {#searching}

### `contains` {#contains}

```oof,item
@pure pub u1 .contains([]char needle)
```

Whether `needle` occurs in the text.

### `position` {#position}

```oof,item
@pure pub ?usize .position([]char needle)
```

The position at which `needle` occurs first, or `none`. An empty `needle` occurs at 0. For a single `char`, there are also
the methods of every slice: `line.index_of(&'=')` returns the first position and `line.last_index_of(&'=')` the last one,
see [`std.array`](array.md#index_of).

## Trimming {#trimming}

### `trim`, `trim_start`, `trim_end` {#trim}

```oof,item
@pure pub []char .trim() ensure trim.len <= this.len
@pure pub []char .trim_start() ensure trim_start.len <= this.len
@pure pub []char .trim_end() ensure trim_end.len <= this.len
```

The text without white space at both ends, at the start or at the end. White space is what
[`is_space`](#char-is_space) accepts. The result is a slice of the original text; nothing is copied, so it can only be
used as long as that text exists.

## Splitting {#splitting}

### `split` {#split}

```oof,item
@pure pub [[char]] .split(char sep) ensure split.len > 0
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

## New text {#new-text}

### `copy` {#copy}

```oof,item
pub [char] .copy() ensure copy.len == this.len
```

A copy of the text that can be changed and grown.

### `concat` {#concat}

```oof,item
pub [char] .concat([]char other) ensure concat.len >= this.len
```

The text followed by `other`: `"foo".concat("bar")` is `"foobar"`.

### `to_upper`, `to_lower` {#to_upper}

```oof,item
@pure pub [char] .to_upper() ensure to_upper.len == this.len
@pure pub [char] .to_lower() ensure to_lower.len == this.len
```

The text with its ASCII letters in upper or in lower case. All other characters, such as `ä`, stay as they are.

### `replace` {#replace}

```oof,item
pub [char] .replace([]char from, []char to)
```

The text with every occurrence of `from` replaced by `to`. The search goes from left to right and continues after each
occurrence, so `"aaa".replace("aa", "b")` is `"ba"`. If `from` is empty, nothing is replaced.

### `repeat` {#repeat}

```oof,item
pub [char] .repeat(usize n)
```

The text `n` times in a row.

### `join` {#join}

```oof,item
pub [char] .join([]char sep)
pub [char] .join([]char sep)
```

The texts of the list with `sep` between them; an empty list gives an empty text. The first form is for lists of
growable text such as the result of `split`, the second for lists of slices.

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
