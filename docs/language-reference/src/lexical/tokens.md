# Source text and tokens

Source files are encoded in UTF-8. Characters outside of ASCII, such as `ä`, may appear in comments and in text
literals, but not in names.

The text is split into tokens from left to right. There are four kinds: [identifiers](keywords.md),
[keywords](keywords.md#keywords), [literals](literals.md) and punctuation. At each position the longest possible token
is taken: `a!!b` is `a`, `!!`, `b`.

Spaces, tabs, line breaks and comments separate tokens and have no other meaning, with one exception: a line break can
end a statement or an item ([Statement termination](../expr/blocks.md#statement-termination)).

## Punctuation

```ebnf
punctuation =
    "+"  | "-"  | "*"  | "/"  | "%"  | "&"  | "|"  | "^"  | "~"   | "!"
  | "="  | "<"  | ">"  | "."  | ","  | ";"  | ":"  | "@"  | "#"   | "?"
  | "("  | ")"  | "["  | "]"  | "{"  | "}"
  | "==" | "!=" | "<=" | ">=" | "&&" | "||" | "<<" | ">>"
  | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
  | "+%" | "-%" | "*%" | "+|" | "-|" | "+%=" | "-%=" | "*%=" | "+|=" | "-|="
  | "::" | ":=" | ".." | "..=" | "=>" | "->" | "!!" | "?!" | "?." | "?->" ;
```

What the operators do is described under [Operators](../expr/operators.md).

Two of these tokens need care:

- `+|` is one token, so `a +|b` is a [saturating addition](../expr/operators.md#wrapping-and-saturating-arithmetic).
- `?.` and `?->` belong to [optional chaining](../expr/operators.md#optional-chaining) and are written without a space
  inside. A `?` after an expression that starts none of `?.`, `?->` and `?!` is an error. `?.` is not a token before
  another `.`.
