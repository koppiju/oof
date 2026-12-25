# std.string

Creating new text from existing text: copying, joining, replacing, and changing between upper and lower case.

```oof
use std.io

u8 main() {
    io::println("Ada".to_upper())
    io::println("a-b-c".replace("-", " + "))
    io::println("ab".repeat(3))

    words := "red green blue".split(' ')
    io::println(words.join(", "))

    mut s := "hello".copy()     // text that can grow
    s.push('!')
    io::println(s)
    0
}
```

```text
ADA
a + b + c
ababab
red, green, blue
hello!
```

The methods need no `use`. They work for string literals, slices of text (`[]char`) and growable text (`[char]`). Each
one only reads its receiver and its arguments and returns a new `[char]`.

To put values into a text, use an [f-string](../../language-reference/book/expr/format.html):
`[char] s = f"x = {x}"`. Searching and splitting are in [`std.str`](str.md).

## Methods of text

### `copy` {#copy}

```oof,item
pub [char] .copy()
```

A copy of the text that can be changed and grown.

### `concat` {#concat}

```oof,item
pub [char] .concat([]char other)
```

The text followed by `other`: `"foo".concat("bar")` is `"foobar"`.

### `to_upper`, `to_lower` {#to_upper}

```oof,item
@pure pub [char] .to_upper()
@pure pub [char] .to_lower()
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

## Methods of lists of text

### `join` {#join}

```oof,item
pub [char] .join([]char sep)
pub [char] .join([]char sep)
```

The texts of the list with `sep` between them; an empty list gives an empty text. The first form is for lists of
growable text such as the result of `split`, the second for lists of slices.
