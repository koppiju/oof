# Source text and tokens

Source files are encoded in UTF-8. Outside of comments, character literals and string literals only ASCII
characters may appear.

The source text is split into a sequence of tokens from left to right; at each position the longest possible token is
taken. Whitespace (space, horizontal tab, carriage return, line feed) and comments separate tokens and are otherwise
ignored. Line breaks have no syntactic meaning.

There are five kinds of tokens: identifiers, keywords, literals, punctuation and the end of input.

## Punctuation

```text
+   -   *   /   %   &   |   ^   ~   !   =   <   >   .   ,   ;   :   @   #   ?
(   )   [   ]   {   }
==  !=  <=  >=  &&  ||  <<  >>  +=  -=  *=  /=  %=  &=  |=  ^=  <<= >>=
::  ..  ..= =>  !!  ??
```

Because of the longest-match rule, `a!!b` is lexed as `a`, `!!`, `b`. Where a sequence of two `>` must close two
nested type argument lists (as in `Map[K, Vec[V]]`) no ambiguity arises, because type arguments use square brackets.
