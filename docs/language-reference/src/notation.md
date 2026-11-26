# Notation

Grammar productions are given in a variant of EBNF:

| Notation | Meaning |
|---|---|
| `"x"` | the literal token `x` |
| `a b` | `a` followed by `b` |
| `a \| b` | `a` or `b` |
| `[ a ]` | optional `a` |
| `{ a }` | zero or more repetitions of `a` |
| `( a )` | grouping |

Code examples are written in oof unless stated otherwise. Comments of the form `// error: ...` mark code that is
rejected by the compiler; `// check: ...` marks an operation for which the compiler inserts a runtime check.
