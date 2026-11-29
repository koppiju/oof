# Assumptions: `assume`

*Since 0.0.6* (D104). Hybrid borrow checking turns some properties into **static obligations**: the compiler must
prove them, or the program is rejected (for example the emptiness of an array of linear elements, see
[Arrays of linear elements](../ownership/lifecycle.md#arrays-of-linear-elements)). Other properties are checked at
run time where the compiler cannot prove them. The `assume` statement is the program's way to say "I know this
holds; check it at run time, and rely on it":

```oof
drain(&mut workers)
assume workers.len == 0     // checked at run time; afterwards a fact for the compiler
```

## Semantics

```text
assume <condition>
```

1. The condition is a `bool` expression **without side effects**. It is evaluated at run time.
2. If it is false, the program panics, naming the condition:
   `panic: runtime check S0001 in main failed: the assumed condition `workers.len == 0` does not hold`.
3. Afterwards the condition is a **fact** for the static analyses: they treat the code after the `assume` like the
   `true` branch of `if condition { .. }`. The fact holds until the first action that *might* invalidate it — an
   assignment to a variable it uses, a write through a link that may reach one, a call that may change what it
   reads.

An `assume` is the dynamic counterpart of a test: `if c { .. }` establishes the same fact statically on the branch
where it holds, and handles the other case; `assume c` establishes it for the rest of the code and panics otherwise.

### The condition

The condition may read variables, fields, elements (`a[i]`) and lengths (`a.len`), compare and combine values with
the operators (`&&`, `||`, `!`, comparisons, arithmetic). It must not

- call a function (the compiler cannot know that it has no side effects; call it before the `assume` and assume a
  condition on its result),
- assign, create a link, allocate,
- contain control flow other than `&&` and `||` (`if`, `match`, blocks, loops),
- move a value: a variable of a move type can only be used as a place (`x.len`, `x.field`).

```text
error: the condition of `assume` must be free of side effects, but it calls a function, which may have side effects
note: `assume` checks its condition at run time and the compiler relies on it afterwards; evaluating it must not
      change the program
hint: call the function before the `assume`, store its result in a variable and assume a condition on the variable
```

## In the report

An `assume` whose condition the compiler cannot prove is a runtime check: it appears in the
[instrumentation report](report.md) as an entry of kind **check (assumed)** with the code `S`, the category of what
it assumes (`condition` for a plain condition) and the reason *assumed*:

```text
main (workers.oof:12)
  S0001  check (assumed) condition       workers.oof:15:5
         `workers.len == 0`
         reason:  assumed — the program assumes `workers.len == 0`
```

The summary counts these checks among all checks: `3 entries (3 checks (1 assumed), 0 bookkeeping, 0 unsafe)`.
Every runtime check of a program is therefore either inserted by the compiler (and reported with the reason why it
could not be proven) or written in the source as an `assume` (and reported as assumed).

An `assume` whose condition the compiler proves generates no check, and a warning asks to remove it, so that a
program does not keep assumptions the compiler has learned to prove:

```text
warning: this `assume` always holds: `true`
note: the compiler proves the condition, so the `assume` generates no check
hint: remove the `assume`
```

The compiler proves an assumption if its condition is a constant `true` after its analyses (for the memory
predicates: if the analysis proves the check the predicate stands for).
