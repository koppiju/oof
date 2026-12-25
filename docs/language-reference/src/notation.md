# Notation

## Examples

Code blocks show oof code. Most of them are parts of a program:

```oof
# use std.io
# u8 main() {
mut count := 1
count += 1
io::println(f"{count}")
#     0
# }
```

```text
2
```

A block of plain text directly below an example is what the program prints. The lines around the example that every
program needs, such as `use std.io` and the function `main`, are left out. The button "Show hidden lines" at the top
right of a block shows the whole program, which can be compiled as it is.

Comments in the examples point out what happens at a line. They stand at its end or on the line above:

| Comment | Meaning |
|---|---|
| `// error: ...` | The compiler rejects this line. The other lines are fine. |
| `// warning: ...` | The compiler warns about this line. |
| `// panics: ...` | The program compiles, but stops with an error message when it gets here (a [panic](errors.md#panics)). |

## Grammar

The syntax is described by rules in a variant of EBNF. A rule gives a name to a form of code:

```ebnf
list = "[" [ expression { "," expression } ] "]" ;
```

This rule says that a `list` is an opening bracket, then optionally an expression followed by any number of further
expressions with commas between them, and a closing bracket.

| Notation | Meaning |
|---|---|
| `"x"` | the text `x` as it is written in the program |
| `a b` | `a` followed by `b` |
| `a \| b` | `a` or `b` |
| `[ a ]` | `a` or nothing |
| `{ a }` | `a` any number of times, also not at all |
| `( a )` | grouping |
| `// ...`, `(* ... *)` | a comment |

The [grammar](appendix/grammar.md) in the appendix collects the rules of all pages.
