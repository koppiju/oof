# Source text and tokens

Source files are encoded in UTF-8. Outside of comments, character literals and string literals only ASCII
characters may appear.

The source text is split into a sequence of tokens from left to right; at each position the longest possible token is
taken. Whitespace (space, horizontal tab, carriage return, line feed) and comments separate tokens and are otherwise
ignored, with one exception: a line break can end a statement or an item (see
[Statement termination](../expr/blocks.md#statement-termination)). The lexer therefore records for every token
whether a line break precedes it.

There are five kinds of tokens: identifiers, keywords, literals, punctuation and the end of input. There are no
label tokens: oof has no loop labels (see [No labels](keywords.md#no-labels)).

## Punctuation

```text
+   -   *   /   %   &   |   ^   ~   !   =   <   >   .   ,   ;   :   @   #   ?
(   )   [   ]   {   }
==  !=  <=  >=  &&  ||  <<  >>  +=  -=  *=  /=  %=  &=  |=  ^=  <<= >>=
::  :=  ..  ..= =>  ->  !!  ??  ?!  ?.  ?->
+%  -%  *%  +|  -|  +%= -%= *%= +|= -|=
```

The wrapping and saturating operators (`+%`, `+|`, …, *since 0.0.8*) are tokens of their own: `a +|b` is `a`, `+|`,
`b`.

`->` (the [move call](../expr/calls.md#move-calls)) is a token since 0.0.6: `a->b` is no longer `a - >b`.

`?.` and `?->` ([optional chaining](../expr/operators.md#optional-chaining), *since 0.0.9*) are tokens, except
that `?.` is not one before another `.`: `e?..b` is `e`, `?`, `..`, `b`. A `?` after an operand that starts none of
`?.`, `?->`, `?!` is an error: oof has no postfix `?` (`e? .m` and `e?.m` would differ only by the space); the hint
suggests `e else return none` or `e?.m`.

`??` is a token only so that the removed operator `a ?? b` can be reported with a fix to
[`a else b`](../expr/operators.md#else) (*since 0.0.9*).

Because of the longest-match rule, `a!!b` is lexed as `a`, `!!`, `b`. Where a sequence of two `>` must close two
nested type argument lists (as in `Map[K, Vec[V]]`) no ambiguity arises, because type arguments use square brackets.
