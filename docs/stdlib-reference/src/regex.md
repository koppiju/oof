# std.regex

Regular expressions: a *pattern* describes a set of texts, such as `\d+` for one or more digits. This module tests whether
a text matches a pattern, finds matches, takes them apart, replaces them and splits texts at them.

```oof
use std.io
use std.regex::Regex

u8 main() {
    date := Regex(r"(?<year>\d{4})-(\d\d)-(\d\d)")
    text := "from 2027-01-15 to 2027-02-01"

    for m in date.find_all(text) { io::println(f"{m.text} at {m.start}") }

    if some(c) = date.captures(text) {
        if some(year) = c.named("year") { io::println(year.text) }
        if some(month) = c.get(2) { io::println(month.text) }
    }

    io::println(date.replace_all(text, "$3.$2.$year"))
    0
}
```

```text
2027-01-15 at 5
2027-02-01 at 19
2027
01
from 15.01.2027 to 01.02.2027
```

Patterns are best written as [raw texts](../../language-reference/book/lexical/literals.html#raw-strings) `r".."`, in which
a backslash is an ordinary character.

If the pattern is a constant, the compiler checks it. A mistake is an error before the program runs:

```oof,error
use std.regex::Regex

u8 main() {
    re := Regex("(a|b")     // error: the precondition `Regex::is_valid("(a|b")` of `init` is false
    if re.matches("a") { 0 } else { 1 }
}
```

A search always takes time proportional to the length of the text and the size of the pattern. There are no patterns and
texts that make it take exponentially long, so a program can search with patterns that its users write.

## Patterns {#patterns}

| Pattern | Matches |
|---|---|
| `a` | this character. The characters `\ . + * ? ( ) [ { ^ $` and `\|` have a meaning; write `\.` for a dot |
| `.` | any byte except a line feed |
| `[abc]`, `[a-z0-9]`, `[^,]` | one byte of a class: one of these, one in the ranges, any but these |
| `\d`, `\w`, `\s` | a digit; a letter, a digit or `_`; a space, tab or line break. Also inside of `[..]` |
| `\D`, `\W`, `\S` | any byte that `\d`, `\w` or `\s` does not match |
| `\n`, `\r`, `\t`, `\f`, `\v`, `\0`, `\x41` | this byte |
| `ab` | `a`, then `b` |
| `a\|b` | `a` or `b`; if both are possible, `a` |
| `a*`, `a+`, `a?` | `a` any number of times, at least once, at most once |
| `a{3}`, `a{3,}`, `a{3,5}` | `a` exactly 3 times, at least 3 times, 3 to 5 times |
| `a*?`, `a+?`, `a??`, `a{3,5}?` | the same, but as few times as possible instead of as many |
| `(a)`, `(?<name>a)` | `a` as a group, whose match can be read; also written `(?P<name>a)` |
| `(?:a)` | `a` as a group that only holds things together |
| `^`, `$` | the start and the end of the text |
| `\b`, `\B` | the start or the end of a word; any other place |
| `\A`, `\z` | the start and the end of the text, also with the flag `m` |
| `(?i)`, `(?m)`, `(?s)` | turns on a flag up to the end of the group, `(?i:a)` only for `a`, and `(?-i)` turns it off |

- The flag `i` lets the letters `a` to `z` match in both cases, `m` lets `^` and `$` match at the start and the end of every
  line, and `s` lets `.` match line feeds.
- Of the matches that start first, the pattern chooses the preferred one, as in Perl and Python, not the longest: `a|ab`
  finds `a` in `ab`.
- Characters are bytes, as everywhere in the library. `\w`, `\d`, `\s`, `\b` and the flag `i` know ASCII only. A character such as `é`
  consists of several bytes. In a pattern it stands for all of them, also in `é+`, but it cannot be in a class: write
  `(?:é|ü)` instead of `[éü]`. A `.` matches one byte of it.
- Backreferences (`\1`) and lookaround (`(?=a)`) are not supported by the search in linear time.

**Differences from Python's `re`.** `$` does not match in front of a line feed at the end of the text. A `{` that starts no
repetition is an error. After a match, `find_all` skips a match of no characters at the same position, as Go does.

## Creating a pattern

### `Regex` {#Regex}

```oof,item
@impl(Clone)
pub struct Regex
```

A regular expression, prepared for searching. Creating one takes longer than a search in a short text, so create it once and
not in a loop. The iterators of `find_all` and `captures_all`, and the `Captures`, link to the `Regex`, so it must be stored in a
variable.

### `Regex(pattern)` {#init}

```oof,item
pub Self init([]char pattern: Regex::is_valid(pattern))
```

The regular expression `pattern`. The compiler evaluates the condition if the pattern is a
[constant](../../language-reference/book/conditions.html#constant-arguments). For a pattern that is only known at run time,
use `Regex::parse`.

### `Regex::parse` {#parse}

```oof,item
pub Self parse([]char pattern) !RegexErr
```

The regular expression `pattern`, or why it is not one:

```oof
use std.io
use std.regex::Regex

u8 main() {
    for pattern in [r"\d+"[..], "a(b", "*"] {
        re := Regex::parse(pattern) catch e {
            io::println(f"{pattern}: {e}")
            continue
        }
        io::println(re.matches("42"))
    }
    0
}
```

```text
true
a(b: the group opened at position 1 is not closed: a ")" is missing
*: nothing that could be repeated stands in front of position 0; write "\*" for the character
```

### `Regex::is_valid` {#is_valid}

```oof,item
@pure pub u1 is_valid([]char pattern)
```

Whether `pattern` is a regular expression.

### `RegexErr` {#RegexErr}

```oof,item
@copy
pub enum RegexErr(
    /// A group `(..` without its `)`.
    UnclosedGroup(usize at),
    /// A `)` without its `(`.
    UnopenedGroup(usize at),
    /// A `(?` that starts none of the groups `(?:..)`, `(?<name>..)`, `(?P<name>..)`, `(?i)` and `(?i:..)`.
    UnknownGroup(usize at),
    /// Two groups of the same name.
    DuplicateName(usize at),
    /// A class `[..` without its `]`.
    UnclosedClass(usize at),
    /// A range in a class that does not go up from one character to another, such as `z-a` or `a-\d`.
    InvalidRange(usize at),
    /// A character outside ASCII in a class, which matches single bytes, or a class name such as `[:alpha:]`.
    InvalidClass(usize at),
    /// A `*`, `+`, `?` or `{..}` with nothing in front of it that it could repeat.
    NothingToRepeat(usize at),
    /// A `{` that starts none of `{n}`, `{n,}` and `{n,m}`, or `{n,m}` with `n > m`.
    InvalidRepeat(usize at),
    /// A `\` in front of a letter without a meaning, or at the end.
    UnknownEscape(usize at),
    /// A reference to a group, such as `\1`, which is not supported.
    BackReference(usize at),
    /// A lookahead or lookbehind such as `(?=..)`, which is not supported.
    LookAround(usize at),
    /// The pattern needs too much memory: repetitions such as `a{1000000}` stand for that many copies.
    TooLarge(usize at),
)
```

What is wrong with a pattern. It formats as an explanation that names the position.

A pattern is `TooLarge` if it stands for more than 10,000 single steps, such as `[a-z]{20000}`, or has more than 200
groups.

### `position` {#regexerr-position}

```oof,item
@pure pub usize .position()
```

The position of the mistake in the pattern, counted in bytes from 0.

## Searching

### `matches` {#matches}

```oof,item
@pure pub u1 .matches([]char text)
```

Whether *all* of the text matches. `find` looks for a match inside of a text.

### `find` {#find}

```oof,item
@pure pub ?Match .find([]char text)
```

The first match in the text, or `none`.

### `find_all` {#find_all}

```oof,item
pub Matches .find_all([]char text)
```

An iterator over all matches from left to right, which do not overlap. A pattern such as `a*` also matches no characters; such a
match does not count right after another match.

Each match is found by a search of its own. If a pattern has to read far behind every match to see that there is no preferred one
(`a.*b|a` in a long text of `a`s), all searches together can take time proportional to the square of the length.

### `Match` {#Match}

```oof,item
@copy
pub struct Match(
    /// The characters that match.
    pub []char text,
    /// The position of the first one in the text that was searched.
    pub usize start,
    /// The position after the last one.
    pub usize end,
)
```

A part of a text that matches. `text` is a slice of the text that was searched, so it must not outlive it.

### `Matches` {#Matches}

```oof,item
pub struct Matches
```

The iterator that `find_all` returns.

## Groups

### `captures` {#captures}

```oof,item
pub ?Captures .captures([]char text)
```

The first match in the text with what its groups match, or `none`.

### `captures_all` {#captures_all}

```oof,item
pub AllCaptures .captures_all([]char text)
```

An iterator over the matches that `find_all` finds, with their groups. If the groups are not needed, `find_all` is faster.

```oof
use std.io
use std.regex::Regex

u8 main() {
    pair := Regex(r"(\w+)=(\w*)")
    for c in pair.captures_all("host=oof port=80") {
        if some(key) = c.get(1) { io::println(key.text) }
    }
    0
}
```

```text
host
port
```

### `Captures` {#Captures}

```oof,item
pub struct Captures
```

A match with its groups. The groups are counted by their opening parentheses from 1 on.

### `get` {#captures-get}

```oof,item
@pure pub ?Match .get(usize i)
```

What the group `i` matches; `c.get(0)` is the whole match. The result is `none` if there is no such group, or if it takes no
part in the match, such as the second group of `(a)|(b)` in `"a"`. A group in a repetition has its last match.

### `named` {#captures-named}

```oof,item
@pure pub ?Match .named([]char name)
```

What the group `(?<name>..)` matches, or `none` as for `get`.

### `len` {#captures-len}

```oof,item
@pure pub usize .len()
```

The number of groups of the pattern plus 1 for the whole match, so that `c.get(i)` has a group for every `i < c.len()`.

### `AllCaptures` {#AllCaptures}

```oof,item
pub struct AllCaptures
```

The iterator that `captures_all` returns.

## Replacing and splitting

### `replace_all` {#replace_all}

```oof,item
pub [char] .replace_all([]char text, []char with)
```

A copy of the text in which `with` stands in place of every match. In `with`, these have a meaning:

| In `with` | Stands for |
|---|---|
| `$1`, `${1}` | what the group 1 matches; nothing if it takes no part |
| `$year`, `${year}` | what the group with this name matches |
| `$0` | the whole match |
| `$$` | a `$` |

The braces separate a reference from letters after it: `${1}st`. A `$` without a group of the pattern after it stands for itself.

### `split` {#split}

```oof,item
pub [[char]] .split([]char text) ensure split.len > 0
```

Copies of the parts between the matches. Without a match, the whole text is the only part. A match at the start or the end of
the text gives an empty part there.

```oof
use std.io
use std.regex::Regex

u8 main() {
    io::println(Regex(r"\s*,\s*").split("red, green ,blue"))
    0
}
```

```text
[red, green, blue]
```
