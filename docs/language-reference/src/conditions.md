# Conditions

*Since 0.0.8* (D86, D148). A **condition** is a `u1` expression the compiler proves statically. Parameters carry
conditions as *preconditions*, variables and struct fields as *invariants*:

```oof
f32 div(f32 a, f32 b: b != 0) { a / b }      // every call establishes `b != 0`, or checks it

u8 main() {
    u32 x: x > 10 = 20                       // every value of `x` is greater than 10
    mut y: y > 3 = 4
    y += 2                                   // proven: 4 + 2 > 3
    io::println(f"{div(1.0, 2.0)}")          // proven: the literal is not 0
    0
}
```

Where the compiler cannot prove the precondition of a call, it checks it at run time before the call and lists the
check in the instrumentation report, like a bounds check it cannot remove ([checked
preconditions](#checked-preconditions), *since 0.2.10, preview*); [static mode](hbc/static-mode.md) makes such a call
an error. Every other condition — of a variable, a field, a postcondition, a loop invariant, `ensure` — must be
proven, or the program is rejected; a program that wants a check there writes [`assume`](hbc/assume.md), which is
checked at run time and listed in the report. Conditions are thus a way to move checks out of a function to its
callers, where they are often known to hold (the caller tested the value already), and to name the remaining ones.

## The fragment

```text
condition  = comparison | term | "!" condition | condition "&&" condition | condition "||" condition | "(" condition ")" ;
comparison = term ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) term ;
term       = literal | name { "." field } [ ".len" ] | "*" term
           | term ( "+" | "-" | "*" | "/" | "%" ) term | "(" term ")"     // arithmetic: preconditions only, since 0.0.9
           | path "(" [ arg { "," arg } ] ")" | place "." name "(" [ arg { "," arg } ] ")" ;  // @pure calls, since 0.2.1
arg        = term | "&" place ;                                           // no arithmetic in arguments
```

A condition compares *terms*: literals and the values of places — a name, followed by fields, dereferences (links
and owners are dereferenced automatically) and at the end `.len` of an array, slice or growable array. Both operands
of a comparison have the same primitive type (an integer type, a float type, `u1` or `char`); a literal takes the
type of the other operand (an integer literal also converts to a float type if it is exact there). `u1` terms are
conditions themselves. Ordering comparisons of `u1` values are errors.

A term may also call a [`@pure` function](items/capabilities.md#pure-functions-pure) (see
[below](#calls-of-pure-functions)). Everything else — calls of other functions, indexing, memory predicates, bit
operations, wrapping and saturating arithmetic, and any arithmetic in the condition of a variable — is outside the
fragment and an error with a hint: such a value can be computed before the call and passed as a parameter, or tested
inside the function. A condition is therefore free of side effects by construction.

### Calls of pure functions

*Since 0.2.1 (preview), D213.* A condition may call a function without side effects, whose result depends only on
its arguments and on what they reach: one declared `@pure`, or one without the attribute that has a body, is not
generic, takes no mutable link and has no side effects itself or through what it calls (the compiler shows that
after type checking and reports a call of a function that has side effects, with the chain of calls down to the
side effect; see [`@pure`](items/capabilities.md#pure-functions-pure)):

```oof
@pure
u1 is_sorted([]u32 xs) {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] { return false }
    }
    true
}

u32 smallest([]u32 xs: is_sorted(xs) && xs.len > 0) { xs[0] }

u32 first([]u32 xs) {
    if xs.len > 0 && is_sorted(xs) { smallest(xs) } else { 0 }   // shown by the test
}
```

The arguments are terms without arithmetic (places, literals, calls) or shared links to places (`has(xs, &k)`);
a method's receiver is passed as a link (`p.ordered()`, `a.eq(b)`). They are passed as they are: their types must be
the parameter types, without conversions; a generic function is instantiated with the types of the arguments. The
callee may not have preconditions of its own and may not fail. The condition of a function type cannot call
functions; the condition of a variable may, but passes no value holding links (a write through another link could
change the result without a write to the variable).

The compiler never runs the function to prove a condition. A call is a value that it names by the function and the
values of the arguments, and it knows such a value from

- a call of the same function in the code before, also in a test (`if is_sorted(xs)`, `ok := is_sorted(xs)`) or an
  `assume`, or a precondition of the caller; a test of the negated call counts too (*since 0.2.1*: after
  `if !is_sorted(xs) { return 0 }`, `is_sorted(xs)` holds);
- calls with arguments that are the same values (after `ys := xs`, `is_sorted(ys)` is `is_sorted(xs)`; two links to
  the same place are the same argument, and so are two slices of a whole array or growable array: after
  `if valid(&ticket)`, `admit(&ticket)` with the precondition `valid(ticket)` of its slice parameter is proven,
  although each `&ticket` makes a new slice; a part such as `ticket[1..]` is another argument). *Limit:* the last use
  of a link parameter passed as a slice (`admit(t)` of `&[u8; 4] t`) ends the link before the call, and with it the
  fact; a copy of the link (`s := t`) has the same limit.

A call with constant arguments is not evaluated: `x = 4` does not show `even(x)`.

A fact about a call ends when what the call reads may change:

- a change of an argument, as for every value (`n += 1` ends `even(n)`; a write to `p.a` ends `p.ordered()`);
- for a call whose arguments reach memory through links, slices, owners or growable arrays, also every write that
  may reach that memory: a write through a link, a call of a function that may have side effects, a `push` or
  `pop`, the destruction of a value that owns memory and lock operations. A write to a local variable that no link
  reaches, and calls of pure functions that take no mutable link (declared `@pure` or not), keep it.

```oof
u32 gap(&Pair p: p.ordered()) { p.b - p.a }

u32 f(&mut Pair p) {
    if p.ordered() {
        p.a = 10
        return gap(p)     // checked at run time: `p.ordered()` is not known to hold here
    }
    0
}
```

### Arithmetic in preconditions

*Since 0.0.9* (Q101). The terms of a precondition (also of a function type's) may compute with integers: `+`, `-`,
`*`, `/` and `%` with the usual precedence. Both operands have the same integer type, which is the type of the result
(a literal takes the type of the other operand); floats, `u1` and `char` have no arithmetic in conditions. The
motivating case is a flat matrix:

```oof
u0 fill([]mut f64 m: n * n <= m.len, usize n) {
    for i in 0..n {
        for j in 0..n { m[i * n + j] = 0.0 }     // no bounds check and no overflow check
    }
}
```

**The arithmetic must be defined.** A precondition with arithmetic holds only if every operation in it has a result
that fits into its type and divides by no zero — evaluated like checked arithmetic, a precondition that would panic
does not hold — *and* the comparison holds. `n * n <= m.len` therefore also says that `n * n` fits into `usize`.
In return the function computes its preconditions' arithmetic without checks (it learns them as facts at its start,
see below), and arithmetic of literals that is not defined (`a < 200 * 2` for a `u8 a`, `a < 1 / 0`) is an error
where it is written.

At a call, the compiler knows the value of an arithmetic term

- as a constant, if its operands are known constants (`fill(&m, 3)` with an array of 9 elements);
- as an offset of a known value, `x + 1` or `x - 1` (with constants), if the result is shown to fit into the type:
  `i + 1 < xs.len` follows from a test `if i + 1 < xs.len` and from `i < xs.len - 1`; for `usize n`, `n - 1 < 10`
  needs `n > 0` as well;
- as a value computed before on every path to the call: a test `if n * n <= m.len { .. }`, an
  `assume n * n <= m.len` or the caller's own precondition computed `n * n` with operands that are the same values
  (also through copies). Checked arithmetic panics instead of giving a wrong result, so that value is exact and fits.

Up to 0.2.5 these were the only ways: products of *other* values were not related (`(n - 1) * n <= m.len` did not
follow from `n * n <= m.len`). *Since 0.2.6 (preview)* an obligation that these rules leave open goes to
[the solver](#the-solver), which multiplies, divides and compares bounded values exactly. A call whose arithmetic
precondition is still not known is checked at run time before the call, like any [unproven
precondition](#checked-preconditions): one check per call, and the function's loops are then free of checks.

Which names a condition may use depends on where it is written:

| Condition of | may read |
|---|---|
| a parameter of a function or method | all parameters (earlier and later ones), `this`, globals that are not `sync` |
| a parameter of a function type | the type's named parameters and literals (a type cannot depend on a variable) |
| a variable (local or global) | the variable itself (not through links), literals, immutable globals |

## Preconditions

A parameter declared `T name: cond` has a precondition. At every call — also through a function pointer whose type
has the condition — the condition must be shown with the arguments for the parameters. The compiler knows, at each
point of a function:

- the results of tests on every path before it (`if`, `while`, `match` on integers, both operands of `&&` and `||`,
  and `assume`): after `if b != 0 { .. }` the branch knows `b != 0`, after `while i < xs.len { .. }` the code after
  the loop knows `i >= xs.len`; a test stored in a `u1` variable counts as the test itself
  (`ok := x != 0 && y != 0; if ok { .. }`, also negated: `bad := x == 0; if !bad { .. }`);
- copies (`y := x`), lengths (of arrays: their constant length), whole slices (`xs[..].len` is `xs.len`) and
  checked arithmetic with constants (`n - 1` is exactly one less than `n`; it would panic otherwise);
- casts between integer types (*since 0.2.8, preview*) that keep the value: a widening cast always
  (`k as u64` of a `u32 k`, `x as i64` of an `i32 x`, `b as u8` of a `u1 b`), a narrowing or sign-changing one
  where the facts bound the value to the target's range (after `n <= 1000`, `n as u32` of a `usize n` is `n`; after
  `x > 100`, `x as u64` of an `i32 x` is `x`). Such a cast wraps a value outside the range (`256 as u8` is 0, `-1 as
  u64` is the largest `u64`), so without these bounds nothing is known about its result: after `k > 0`,
  `t / (k as u8)` keeps its check. Casts from and to floats give no fact;
- the bounds of loop counters (since 0.0.9, in the preview): a counter that a loop only increments keeps its start
  as a lower bound, so the body of `for d in lo..hi` knows `lo <= d < hi` (also with `..=`, and for a `while` loop
  with `i += 1`); `for d in 2..n { x / d }` divides without a check. A counter that the loop decreases or assigns
  anew, and a start that the loop changes, give no bound;
- the bounds of sums, differences and products of values with known bounds (since 0.0.9, in the preview): in
  `for i in 0..16u64 { g((i + 1) * 5000) }` the argument is at most 80000, so `g(u64 x: x <= 100000)` needs no
  test. Only constant bounds carry over; products of two unknown values stay unrelated (see above);
- the function's own preconditions and the conditions of the variables it reads;
- the results of the standard functions `max`, `min`, `clamp` and `saturating_pow` on integers (since 0.0.9):
  `n.max(1)` is at least 1 and at least `n`, `a.min(b)` at most both, `x.clamp(2, 9)` between 2 and 9, and a power
  of a nonzero base is not 0. The same results remove division checks (`t / n.max(1)`) and overflow checks
  (`m - k.min(m)`);
- the range of the values a function returns (since 0.0.9, in the preview): the compiler computes, for every
  function returning an integer, the range of the values it returns on all paths (`u32 two() { 2 }` returns 2,
  `n % 7` is below 7), with the ranges of the functions it calls, so `day_name(two())` needs no test. The range
  is the same for every call: a result that depends on an argument (`u32 id(u32 x) { x }`) is any value of its type,
  and so is the result of a recursion the compiler cannot bound. One dependence on an argument is known: a function
  that returns an element of a slice parameter (`u32 slot([]u32 slots, usize i) { slots[i] }`, also through
  variables that only hold such elements) returns, for a constant array passed to it (see below), a value in the
  range of that array's elements;
- the elements of a constant array (since 0.0.9, in the preview): an array variable that is only ever assigned
  literals of constants, with no element assigned and no `mut` link or `[]mut` slice taken of it, holds values in
  the range of those constants; so does every shared slice or link of it (`slots := [3u32, 5, 6]`: `slots[0]` is 3,
  and `s` of `for s in slots` and of `for s in slots[1..]` is between 3 and 6). A parameter slice says nothing about
  its elements;
- for a `context` block: the facts about the values it captures by value at its start.

A fact holds until an action that *might* change a value it mentions: an assignment to (a part of) the variable, a
write through a link that may reach it, a call that may write it, a lock operation for shared-mutable storage.

Whether a call may write a value behind a link (`ts.pointer` for a parameter `&mut Ts ts`) or in a global, the
compiler infers from the callee (since 0.0.9, in the preview): its *write summary* collects the types of the values
it, the functions it calls and the destructors they run may write through links or in globals. The fact survives the
call if no such type overlaps the value (is its type, contains it, or is part of it) or a link on the way to it. A
lookup in a map, a `clone` or a function that only reads keeps `ts.pointer < ts.tokens.len`; a call given `ts`
that writes `pointer`, or any function that writes some `usize` through a link or global, ends it. A call through a
function pointer, a context start or foreign code without known effects ends every such fact, and so does every
call for a variable whose address is taken. A user `fmt` that an f-string runs is an ordinary call with its own
summary.

```oof
u32 parse(&mut Ts ts, &Map[u32, [char]] names, u32 key) {
    while ts.pointer < ts.tokens.len {
        op := parse_operator(ts, names.get(&key)?!.clone())   // `get` and `clone` write no `usize`
        ..
    }
}
```

```oof
u32 countdown(u32 n: n > 0) {
    if n > 1 { countdown(n - 1) } else { n }      // n > 1, so n - 1 > 0
}
```

A call whose precondition never holds is an error (*the precondition `0 != 0` of `div` never holds here*); a call
whose precondition the compiler cannot show gets a runtime check, described next.

### Checked preconditions

*Since 0.2.10, preview* (D-2026-12-22l). Up to 0.2.9 a call whose precondition the compiler could not show was an
error. Now the compiler checks the precondition at run time, right before the call, and the program panics if it
does not hold. The panic names the call's location and the condition, written with the call's arguments:

```oof
u32 div(u32 a, u32 b: b != 0) { a / b }

u32 g(u32 x) {
    div(10, x)          // check C0001: `x != 0` is not known to hold here
}
```

```text
panic: runtime check C0001 in g failed: the precondition `x != 0` of `div` does not hold
  at a.oof:4:5
```

The check is an entry of the [instrumentation report](hbc/report.md) of category *precondition* (code `C`), like a
bounds check the compiler cannot remove: its message names the condition, it says why the condition is not proven
(the inputs for which it fails, where [the solver](#the-solver) finds some), and it offers the ways to remove it:

- **guard the call** with `if x != 0 { .. }` (editors offer the fix where the call is a statement of its own);
- **add the condition to the caller's own preconditions** (`u32 g(u32 x: x != 0)`): its callers then establish it,
  or are checked in turn;
- **require proofs**: in [static mode](hbc/static-mode.md) (`@static` on the function or module, `--static` for the
  program) and in strict mode, the check is an error, the one of 0.2.9: *the precondition `x != 0` of `div` is not
  known to hold here*, with a note that without static mode it would be a reported check.

Nothing else changes. A call whose precondition the compiler proves has no check and costs nothing, and the function
always relies on its preconditions as facts: either the compiler proved them, or the check stopped the program
before the call. Calls through a [function pointer](#function-types) whose type has conditions are checked the same
way, at the call. The check evaluates the condition as the program would: `&&` and `||` evaluate their right
operand only where needed, `@pure` functions in it are called, and its arithmetic is checked (an overflow panics,
reported like any other [arithmetic check](hbc/report.md#arithmetic-checks)).

A check may panic, so a [`@nopanic`](items/capabilities.md) function cannot contain one: the error lists the check
among the function's panic sites, with the same hints. `--report=panics` lists the checks among the sites that may
panic, and the [test runs of preconditions](items/capabilities.md#test-runs-of-preconditions) count a checked call
like any other site that may panic.

Only preconditions are checked implicitly: postconditions, loop invariants, the conditions of variables and fields,
and `ensure` stay static, since the code that must establish them is the function's own. `assume` remains the way to
check one of them at run time.

A precondition that admits inputs for which the function panics is too weak. *Since 0.2.2, preview* (D212),
`--report=panics` runs pure functions with integer parameters for inputs their preconditions admit and shows such an
input under the site where it panics, with the tighter bound when the failing inputs are exactly the largest or the
smallest ones (`fib(94)` overflows although it meets `n <= 100`: `n <= 93` would exclude it). It is a test, not a
proof: see [test runs of preconditions](items/capabilities.md#test-runs-of-preconditions).

Inside the function each precondition is a fact from its start. The analyses use it to remove checks: a bounds check
of `xs[i]` with `i: i < xs.len`, the check of a division by `b` with `b: b != 0` (for signed integers also `-1` must
be excluded, `b: b > 0`). The arithmetic of a precondition is computed once at the start, without checks; the
bounds analysis recognizes later computations of the same value and bounds row-major indices by products: with
`n * n <= m.len`, an unsigned `i * n + j` with `i < n` and `j < n` is below `n * n`, so `m[i * n + j]` needs no
bounds check and neither `i * n` nor the sum can overflow.

### Facts in other checks

The facts that prove conditions also remove runtime checks of the function. The check of a division or remainder goes
in every function where the facts show the divisor not to be 0 (and for signed integers not -1, or the dividend not
the smallest value). *Since 0.2.0, preview*, so do the overflow and bounds checks that the range and bounds analyses
leave ([arithmetic checks](hbc/report.md#arithmetic-checks)): a sum, difference or product cannot overflow where the
bounds of its operands keep the result in the range of its type, a difference also where the order of its operands
does (`a - b` of unsigned values with `b <= a` known), and an index is in bounds where `i < len` follows. These are
decided only in functions with facts that the other analyses do not have: a precondition, a variable with a condition,
a read of a field or a global with a condition, a call of a `@pure` function or of one with a postcondition. The other
functions keep what the range and bounds analyses decide, which know the same tests and arithmetic. A check that
these facts leave open goes to the [solver](#the-solver) (*since 0.2.6, preview*).

```oof
@copy struct Span(usize lo, usize hi: lo < hi)

usize width(&Span s) { s.hi - s.lo }             // no overflow check: `lo < hi` holds for every span
u32 last([]u32 xs, Span s: s.hi <= xs.len) {
    xs[s.hi - 1]                                 // no checks: `0 <= lo < hi <= xs.len`
}
```

### Preconditions that bound recursion

A precondition that bounds a parameter also bounds the depth of a recursion that counts it down
([the stack](hbc/stack.md#recursion-with-a-proven-depth)): `u32 depth(&Tree t, u32 fuel: fuel <= 64)` nests at most
65 activations. *Since 0.2.3, preview:* a precondition on the length of a sequence behind a link parameter bounds a
recursion whose functions pass the link on and consume a cursor into the sequence
([measures over fields](hbc/stack.md#measures-over-fields)): with `u32 expr(&mut Stream s: s.toks.len <= 1000)`, a
recursive descent parser over `s.toks` nests at most 1001 rounds of its functions. The measure itself
(`s.toks.len - s.at`) is inferred; only its bound is written.

### Function types

Preconditions are part of a function's type: `div` above has the type `fn f32 (f32 a, f32 b: b != 0)`. The parameter
names of a function type only name its conditions; two types that differ only in the names are the same type.

A function without a precondition converts to a function type with one, never the reverse: a call through the
pointer establishes the type's conditions, which is all a function that requires less needs. In general a function
of type `F` converts to `G` if every conjunct of `F`'s conditions is one of `G`'s (and the types are equal
otherwise). A lambda checked against a function type with conditions has them as facts in its body:

```oof
fn u32 (u32 a, u32 b: b != 0) quotient = (a, b) => a / b     // no division check
```

### Traits and generics

A trait member's parameters may have preconditions, and so may the parameters of each implementation, independently
of the trait's: weaker, stronger or other ones (*since 0.2.10, preview*, D-2026-12-22l; before, an implementation
could only weaken them). Every call of an implementation is checked against the implementation's own conditions,
at the call: a direct call and `x[k]` name the implementation, and in generic code a call through a bound names it
once monomorphization has instantiated the function. Where the caller proves the condition, the call has no check;
otherwise it has a [checked precondition](#checked-preconditions), reported like any other, and the implementation
relies on its conditions as facts. Generic code cannot see an implementation's conditions, so a call through a
bound in an instance whose implementation has them gets the check of that instance (`second[Row]` below); in
[static mode](hbc/static-mode.md) it is an error there.

```oof
trait Pick {
    u32 .pick(usize k)
}

struct Row([u32; 3] xs)

impl Pick for Row {
    u32 .pick(usize k: k < 3) { this.xs[k] }      // no bounds check: `k < 3` holds
}

u32 first(&Row r) { r.pick(2) }                    // proven
u32 second[C: Pick](&C c, usize k) { c.pick(k) }   // check C0001 in `second[Row]`: `k < 3` is not known
```

A precondition of the library may also call a generic function without `@pure` whose purity depends on its type
arguments: `Map.index` requires `this.contains(key)`, which hashes the key with the key type's `Hash`. Where an
instance of such a call has side effects (a `Hash` that prints), that instance has no precondition: nothing checks
it at the calls, and the function's body does not rely on it (it keeps its own tests).

This is sound because no call reaches an implementation without naming it: the compiler has no dynamic dispatch
through traits, a function pointer to a function with conditions has them in its type (above), and the functions
the compiler calls implicitly (destructors, formatting, comparisons) take no parameters with conditions or are
called like any other function.

## Postconditions

*Since 0.2.4 (preview), D214.* A function may promise a condition about its result after its signature:

```oof
u32 max(u32 a, u32 b) ensure max >= a && max >= b {
    if a > b { a } else { b }
}

u32 percent(u32 part, u32 whole: whole > 0) { part * 100 / whole }

u32 ratio(u32 part, u32 whole) {
    percent(part, max(whole, 1))      // known after the call: the result is at least 1
}
```

The condition after `ensure` is a condition like a precondition (the same fragment, also with arithmetic and calls
of `@pure` functions) that may also use the **result**, written as the name of the function (`max`, and for a
method its name without the receiver). The parameters mean their values at the start of the call: a `mut` parameter
of a copy type is copied for the postcondition when the call starts, and a `mut` parameter of a type that is moved
cannot be used. What a parameter links to is read at the return (`ensure this.len > 0` speaks of the object after
the call).

**At every normal return** — the end of the body and every `return`, but not a return with an error (`oof`, `!!`,
`?!`) — the postcondition must hold; the compiler proves it from the same facts as a precondition, and a return where
it does not is an error:

```text
error: the postcondition `max >= a && max >= b` of `max` is not known to hold
  --> the postcondition, and the return ("returns `a` here")
hint: compute the result into a variable first, establish the condition on it (a test `if ..` or `assume ..`, with
      the variable in place of `max`) and then return it
```

The error is at the postcondition; the return that does not establish it is a label. Where the solver finds
inputs for which it fails (see [the solver](#the-solver)), the error says so and shows them:

```oof
u8 add(u8 a: a > 10 && a < 20, u8 b: b > 10 && b < 20) ensure add > 22 {
    a + b
}
```

```text
error: the postcondition `add > 22` of `add` does not hold
  --> `add > 22`, and the return ("returns `a + b` here")
note: for a = 11, b = 11 (allowed by the preconditions) the result is 22
hint: weaken the postcondition, or strengthen the preconditions so that every input they admit gives a result
      that satisfies it
```

`assume` is not offered there: it would only fail at run time.

A function that runs destructors (of its own variables or parameters) runs them after the return was checked; they
may change what links reach, so its postcondition is proven without the facts about such values.

**After a call** of a function with a postcondition that cannot fail, the postcondition is a fact about the result
and the arguments: after `m := max(x, 100)`, `m >= 100` is known. An argument the callee may change — a variable
it also gets a mutable link to (`f(x, &mut x)`), a field of such a variable, a global — is left out: the
postcondition speaks of its value at the call.

*Since 0.2.8, preview:* callers also learn the **arithmetic** of a postcondition: the proof at the returns showed
that every sum, difference or product in it fits its type, so it holds as exact integer arithmetic over the values at
the call. With constant arguments it is folded (after `left := reserve(8, 3)` of a `reserve` that ensures
`reserve == free - count`, `left == 5` is known), a sum or difference with a constant is an offset
(`take + count == free` gives `take == free - 3` for `count = 3`), and `result == a op b` is known as the operation
(after `l := reserve(f, c)`, `l + c == f` and `l <= f` follow). The compiler also derives, without the solver, what a
defined sum or difference says about its operands: `d = a - b` with `b >= 0` is at most `a` (so a defined unsigned
difference never exceeds its minuend), `d + b` is `a` again, and `d = a + b` lies within the bounds of `b` from `a`.
A comparison by order of an operation of two variables (`r < free - count`), nested operations (`r == a - b - c`) and
products compared with variables are left to the solver. Callers learn the arithmetic of a postcondition written
with `assume` in the same way: its check computes with overflow checks, so its arithmetic is defined where it passes.

A fallible function's postcondition describes its
successful results, but its callers learn nothing from it yet; neither do calls through function pointers (a
function type has no postcondition). A function without a body (in a trait or `extern` block) cannot have one.

## Loop invariants and `ensure`

*Since 0.2.5, preview* (D215). Conditions can also be stated inside a body, where the compiler proves them from what
it knows at that point. The statement **`ensure c`** proves `c` where it stands and makes it a fact for the code
after it; it is the static partner of [`assume`](hbc/assume.md): it is never checked at run time, and a program in
which the compiler cannot show it is rejected.

```oof
u32 steps(u32 n: n > 0) {
    mut i := 0u32
    while i < n ensure i <= n {        // a loop invariant
        i += 1
    }
    ensure i == n                      // the invariant and the failed test of `while`
    100 / i                            // no check for division by zero: `i == n` and `n > 0`
}
```

A **loop invariant** follows the head of a `loop`, `while` or `for` loop: `loop ensure inv { .. }`,
`while c ensure inv { .. }`, `for x in e ensure inv { .. }`. The compiler proves it

- **when the loop starts**, from what is known before the loop, and
- **on every path into the next iteration**: at the end of the body and at every `continue` of the loop (also in
  nested blocks and inner loops, which belong to the iteration).

It is then a fact at the head of every iteration — at the start of the body, after the test of `while` — and after
the loop when the loop ends there (a `while` test that fails, a `for` loop without further elements). After a
`break`, the code after the loop knows only what holds at that `break`, which need not include the invariant. Paths
that leave the function (`return`, errors, panics) need not establish it.

The condition is in the fragment of [preconditions](#preconditions) (comparisons, fields, lengths, arithmetic,
calls of `@pure` functions) and reads the variables visible before the loop, including fields reached through links:
`loop ensure g.level > 0` for a parameter `&mut Gauge g`. Whatever the body changes — directly, through a link, by a
call that takes `&mut`, by a move — must be shown to keep the invariant; a write the compiler cannot relate to it
ends what it knew, so the next iteration's obligation fails. In a `for` loop over a **range**, the invariant may
name the loop variable, which means the value of the iteration about to start: at the end of an iteration, the next
value. `for i in 0..n ensure seen <= i` thus holds when `seen` grows by at most one per iteration. The variables
that each iteration binds anew — the element of a `for` loop over a collection, the bindings of a pattern in
`while some(x) = ..` and the body's own variables — have no value at the head and cannot be named.

A failed obligation is an error that names the invariant, says which path fails and points to the declaration:

```text
error: the loop invariant `parts > 0` never holds at this `continue`, where the next iteration starts
  --> the invariant, and the `continue` ("this `continue` starts the next iteration")
note: the compiler assumes the invariant at the head of the loop and proves it again where an iteration ends ..
hint: restore the invariant before the `continue`, or weaken it
```

The other analyses (bounds and overflow checks) learn the invariant at the head of the loop where it compares
variables directly (no fields through links, no calls): `for i in 0..m ensure k < xs.len { .. xs[k] .. }` needs no
bounds check. The invariants the compiler infers by itself for these analyses keep working without annotations; an
invariant is needed only where the inferred ones are not enough.

### Relations across branches and loops

*Since 0.2.8, preview.* Where paths meet — after an `if`, at the head of a loop — the compiler keeps every order
between two values (`a <= b + k`, also against constants) that **each** path implies, even where no path states it
directly. And when a variable is overwritten, the orders that ran through its old value are kept between the
values around it:

```oof
u32 best_of([]u32 xs) {
    mut best := 1u32
    for x in xs {
        if x > best { best = x }       // `x > best > 0` gives `x > 0`, which the new `best` takes over
        ensure best > 0                // holds on both paths
    }
    best
}

usize search([]u32 a, u32 key) {
    mut lo := 0usize
    mut hi := a.len
    while lo < hi decreases hi - lo {  // `lo <= hi <= a.len` holds at the head: inferred
        mid := lo + (hi - lo) / 2      // `lo <= mid < hi`
        if a[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    lo
}
```

The search runs without any check: `a[mid]` is in bounds (`mid < hi <= a.len`), `hi - lo` cannot overflow
(`lo <= hi` at the head and at the end of every iteration), and its [measure](items/capabilities.md#measures-decreases)
decreases, which the compiler shows on each of the two paths into the end of the iteration (`lo` grows on one,
`hi` shrinks on the other).

At the head of a loop the compiler keeps the orders that hold when the loop starts and that every iteration
preserves: it infers such invariants among the values it tracks by itself. An order that every iteration weakens
(`i <= 1`, then `i <= 2`, ..) is not an invariant and is dropped. This costs time, so the compiler does it only in
functions whose conditions, `ensure` statements or checks it decides from facts (those with conditions, measures or
facts only conditions give).

### Sums kept through updates

*Since 0.2.8, preview.* An update `x += e` or `x -= e` (by a constant, or by a value the update leaves unchanged)
keeps what was known about sums and differences of the old `x`: the old value is the new one minus `e`, so
`t == issued + left` before `left -= 1` is `t == issued + left + 1` after it (Hoare's assignment rule). The compiler
keeps such **linear equations** (up to four values with integer coefficients) through updates, joins and loops, and
uses them where a condition adds or subtracts two values. The textbook invariants of counting loops are proven
without the solver:

```oof
u32 print_batch(u32 count: count <= 100) {
    mut left := count
    mut issued := 0u32
    while left > 0 ensure issued + left == count {
        left -= 1                      // issued + left == count - 1
        issued += 1                    // issued + left == count again
    }
    ensure issued == count             // the invariant with `left == 0` (the test failed, `left` is unsigned)
    issued
}

u32 sell([]u32 requests) {
    mut free := 100u32
    mut sold := 0u32
    for n in requests ensure free + sold == 100 {
        if n <= free { free -= n; sold += n }    // the same `n` moves from `free` to `sold`
    }
    sold
}
```

An equation ends when a value in it may change otherwise: an assignment that is no such update (`x = y - x`), a
write through a link, a call that may write. A wrong invariant stays an error (`issued += 2` above: *never holds at
the end of an iteration*), as does an update on only one path. Where all but two values of an equation are known
constants (also by their bounds, as `left` after the loop above), it gives their difference. Like the relations
across branches, this happens only in functions whose conditions or checks the compiler decides from facts.

## `assume` in place of `ensure`

*Since 0.2.5, preview* (D-2026-12-21j). `ensure` always needs a proof. Where the program cannot give one yet, every
position of `ensure` also takes [`assume`](hbc/assume.md), its dynamic form: the same condition, checked at run time
instead of proven, and known afterwards exactly as with `ensure`.

```oof
u32 day_of_year(Date d) assume day_of_year >= 1 && day_of_year <= 366 {
    ..                                 // checked at every return
}

u32 per_day(u32 total, Date d) {
    total / day_of_year(d)             // no division check: the result is at least 1
}

u32 scan(u32 n, u32 step0) {
    mut step := step0
    while step < n assume step > 0 {   // checked when the loop starts and before every further iteration
        step *= 2
    }
    n / step                           // no division check: `step > 0` is known after the loop
}
```

- **The statement** `assume c` is checked where it stands ([Assumptions](hbc/assume.md)).
- **A postcondition** `R f(..) assume c { .. }` is checked at every normal return, where `ensure` would be proven:
  the end of the body (after every expression in tail position) and every `return`, not a return with an error.
  It reads the same values: the result under the function's name, the parameters with their values at the start
  of the call. Callers know it after the call as for `ensure`, except for the conjuncts that read through links,
  read globals or call functions: the check runs before the destructors at the return, which may still change
  those.
- **A loop invariant** `while c assume inv { .. }` (also after `loop` and `for` heads) is checked at the head of
  the loop: when the loop starts and before every further iteration, before the test of `while`. A `for` over a
  range with an included end (`0..=n`) that ends after its last value leaves without passing the head, so `inv` is
  checked on that exit as well. Inside the loop and after it, the code knows `inv` (and after a `while` that ends by
  its test, the negated test), except after a `break`, which leaves without a check.

The condition is the same as for `ensure`: in the fragment of conditions, and free of side effects. Each conjunct of
`a && b` is a check of its own. The checks are runtime checks of kind `S`, like that of the statement: they panic
with `runtime check S0001 in f failed: the assumed condition `..` does not hold`, the report lists them as **check
(assumed)** (with `--report=all`), and [static mode](hbc/static-mode.md) forbids them.

The compiler tries to prove every `assume`, in every position. One it proves needs no check: it generates none and
gets a warning that suggests `ensure` instead (with the fix that replaces the keyword), or removing it:

```text
warning: this `assume` always holds: `f < 20`
note: the compiler proves the condition, so the `assume` generates no check
hint: replace `assume` by `ensure`: the compiler proves the condition and keeps proving it as the code changes
hint: remove the `assume`
```

The other way round, the error of an `ensure` the compiler cannot prove — a statement, a postcondition or a loop
invariant — offers to replace `ensure` by `assume`: a runtime check that the report lists.

## Conditions on variables

A variable declared `T x: cond = init` (also `mut x: cond = init`, `sync T x: cond = init` and globals) has an
invariant: every initialization and every assignment, also to a part of the variable (`r.hi = r.hi + 2`), must
establish the condition, and every read of the variable may use it as a fact — also after calls, for globals: every
write anywhere established it. A write that breaks the condition is an error (*the condition `y > 3` of `y` never
holds after this assignment*); one the compiler cannot show asks to compute the value into a variable without a
condition first, establish the condition on it (a test or `assume`) and assign it then.

For the condition to be checked on every write, **every write must be visible**:

- a mutable link to (a part of) the variable is an error: `&mut x`, a `mut.` method called on it, a mutable slice of
  it, `with`. Copy the value into a variable without a condition, change that one and assign it back — the
  assignment checks the condition;
- a `lock` of the whole variable is allowed: every write through its binding is checked (for `sync` variables this is
  the only way to write them). A mutable link to the binding's target is an error as well;
- a `context` that writes a captured variable writes it through a link that carries the condition: its writes are
  checked inside the task.

The condition of a variable never reads through a link: the target of a link can change through other links,
without a write to the variable.

## Conditions on struct fields

*Since 0.2.0, preview* (D240). A field of a struct may carry a condition, written after its name like the condition
of a variable. The condition may read the field itself and the other fields of the struct value (and constants); it
is an **invariant of every value of the struct**:

```oof
@copy struct Point(u32 x: x > 10 && x < 100, u32 y: y > 10 && y < 100, u32 z: z > x && z > y && z < 100)

struct Buf([u8] data, usize n: n <= data.len)     // a move type: conditions may read lengths
```

- **Constructions** establish every condition of the struct: `Point(20, 30, 40)` is proven, `Point(20, 30, 25)` is
  an error (*the condition `z > x && z > y && z < 100` of the field `Point.z` never holds here*).
- **Writes** of a field (also of a part of it, through a link to the struct value, of an element `ps[i].x`, and in a
  `lock` block of a `sync` value) establish every condition that reads the field — for a nested struct value those
  of every struct value the field lies in (`o.inner.v = 1` establishes the conditions of `o.inner` and those of `o`
  that read `inner`). `p.x += 1` must show `p.x + 1 < 100` and `p.z > p.x + 1`; the conditions of `p` are facts
  there, so a test `if p.x + 1 < p.z && p.x < 98` before suffices.
- **Reads** use the conditions as facts: `1000 / p.y` needs no check for division by zero, and `p.x` may be passed to
  a parameter declared `u32 k: k > 0`. A copy of a field keeps them (`h := ps[i].y` is known to be greater than 10).
  The overflow and bounds checks use them too ([facts in other checks](#facts-in-other-checks)): `p.z - p.x` cannot
  overflow, and with `struct B(usize n: n > 0 && n <= 64)` the index `a[b.n - 1]` of an array of 64 elements needs
  neither its overflow nor its bounds check.

Fields whose conditions relate them often change together. They are written together, as a whole value
(`p = Point(50, 55, 60)`, checked as a construction), or with a [joint assignment](expr/operators.md#joint-assignment):

```oof
u0 swap_xy(&mut Point p) {
    p.x, p.y = p.y, p.x             // the conditions are established for both writes together
}
```

A joint assignment that writes a field with a condition writes only such fields, of one struct value, named the same
way (`p.x, p.y`, not `p.x, q.y`), each once, and at most one value of a move type; nothing runs between its writes.
It writes neither the struct value itself nor what it is reached by (`p, p.x`, `l, l.x` for a link `l`, `i, ps[i].x`).

As for variables, **every write must be visible**: a mutable link to a field that a condition reads is an error
(`&mut p.x`, a `mut.` method on it such as `b.data.push(1)`, a mutable slice of it, a `lock .. as mut` of it). Link the
whole struct value instead and write the field through the link (`l.x = ..`), or assign the field a new value
(`b.data, b.n = more, k`). A field condition never reads through a link or an owner, since the target can change
without a write of the field. The obligation of a field write reads the fields its conditions relate it to, so a
struct value is initialized field by field only where those are initialized already (`mut Span s` then `s.lo = 0` is
an error while `s.hi` holds no value); assign it as a whole instead.

The conditions hold for every value of the struct, so code that is generic over the struct, derived implementations
(`@impl(Clone)`: a clone keeps numbers and lengths) and copies need no checks. Unsafe code that writes a struct
value through a raw pointer must keep its conditions: a value that breaks them is not a valid value of its type
(see [Unsafe code](unsafe.md)).

## The solver

*Since 0.2.6, preview* (D216). The compiler proves conditions in two tiers. The first is the fast fact engine
described above: copies, orders and differences with constants, values computed before. An obligation it can
neither prove nor refute goes to the second tier, the SMT solver [z3](https://github.com/Z3Prover/z3), together with
everything the first tier knows at that point. The solver relates products, quotients and remainders of bounded
values, and conditions joined with `||` or `!`:

```oof
u32 area(u32 w, u32 h: w * h <= 10000) { w * h }

u32 tile(u32 w, u32 h) {
    if w <= 100 && h <= 100 { return area(w, h) }    // proven by the solver: 100 * 100 <= 10000
    0
}
```

**Exact machine integers.** The solver reasons about the integers as the program computes them: every value lies
in the range of its type (its width and signedness), and the arithmetic of a condition is defined only where the
checked operation would not panic, with division truncating toward zero (see
[Arithmetic in preconditions](#arithmetic-in-preconditions)); `MIN / -1` and `MIN % -1` are undefined. Checked
arithmetic never wraps, so these are exactly the values of the machine (a value the program computed without a
check, as the condition of a parameter evaluated at entry, is exact only where its arithmetic was defined); the solver handles them as integers with ranges rather than as bit-vectors, which lets
it relate products and quotients far more cheaply. A condition that holds for unbounded integers but not for the
type is not proven:

```oof
u8 twice(u8 x: x * 2 >= x) { x }

u8 f(u8 y) {
    twice(y)                                  // checked: does not hold for y = 128 (256 does not fit into u8)
}
u8 g(u8 y) {
    if y < 128 { return twice(y) }            // proven: y * 2 fits
    0
}
```

**Pure calls.** A call of a `@pure` function is an unknown function of its arguments: the solver knows nothing
about its result except what the facts say, and that calls with the same arguments give the same result.

**Checks.** The overflow, division and bounds checks that the facts leave open in a function with facts of
conditions (see [Facts in other checks](#facts-in-other-checks)) go to the solver as well: an operation's check is
removed where its arithmetic is defined for all values the facts allow, a bounds check where the index is below the
length. Only checks whose operands some fact mentions are sent, and only in the program's own modules:

```oof
@copy struct W(usize lo, usize hi: lo < hi && hi <= 8)

u8 mid([u8; 8] a, W w) {
    a[w.lo + (w.hi - w.lo) / 2]               // proven by the solver: no overflow, index at most 6
}
u8 top([u8; 8] a, W w) {
    a[w.hi - w.lo]                            // bounds check stays: 8 for lo = 0, hi = 8
}
```

**Verdicts.** An obligation is proven if the facts and the negated condition cannot hold together, and refuted
(an error: the condition never holds there) if the facts and the condition cannot. Otherwise the solver looks for
inputs for which it fails (*since 0.2.4, preview*): a model of the facts without the condition gives values of the
function's parameters, and these are kept only if the facts with these values alone refute the condition — a value
the facts leave open (the result of a call they know nothing about) could have been chosen by the model and is no
proof. The parameters must keep their values (no `mut` parameters), the preconditions of the function must be
described by the facts exactly (no calls, no arithmetic in them), and the obligation must lie on every path through
the function, so that the inputs really reach it; it is then an error that *does not hold*, with the inputs and the
values they determine (*for a = 11, b = 11 (allowed by the preconditions) the result is 22*, *it fails for x = 0*),
and hints to change the code or the condition rather than to `assume` it. For the precondition of a call, the inputs
are the reason the report gives for its [runtime check](#checked-preconditions) instead (an error in static mode).
Everything else is *not known to hold*:
the solver found no such inputs (an obligation on one of several paths, a value the inputs do not determine), or it
ran out of its resource limit.

**Floats.** No obligation is proven from floats: in the queries of proofs a comparison of floats is an unknown
proposition, and float arithmetic gives no facts. The search for inputs (*since 0.2.8, preview*) does take floats,
with their IEEE 754 semantics: every operation rounds to the nearest value, so a quotient of two nonzero floats can
underflow to 0, a product can overflow to infinity, and infinities and NaN are inputs like any other. The search tries
special values first (the smallest subnormal, the largest value, the infinities, NaN, between ordinary ones) and then
asks the solver; the values are written exactly, in the fewest digits that read back as them:

```oof
f32 div(f32 a: a != 0, f32 b: b != 0) ensure div != 0 {   // error: does not hold
    a / b                                                // (for a = 1e-45, b = 2.0 the result is 0.0)
}
```

A precondition that negates a float order (`!(x < 1.0)`, which NaN also satisfies) is no fact, so a function with
one shows no inputs. Every error of a condition that compares floats has a note on why float arithmetic breaks
such conditions.

**Determinism.** The limit is z3's resource limit (`rlimit`), counted in the solver's own steps, not a time limit:
whether a program compiles never depends on how busy the machine is. The default is 1 000 000 steps (a fraction of a
second for the hardest queries); `--solver-rlimit=<n>` changes it and `--solver=none` turns the tier off (compiler
reference: options). Each query runs on its own, and its verdict is cached.

**Trust.** A proof by the solver relies on z3 (and on the translation of the facts into its language), not only
on the compiler's own reasoning. The [instrumentation report](hbc/report.md#proven-by-the-solver) therefore lists
every condition and every runtime check the solver proved, as a class of its own; what the first tier proves is not
listed.

**Cost.** The solver only runs for obligations the first tier does not decide, which a compiling program rarely
has; a program whose conditions are all proven by the facts pays nothing for it. Of the runtime checks, only those
left open in functions with facts of conditions are sent, each query once (the verdicts are cached).

## Limits (0.0.9)

- Postconditions (0.2.4, preview) give callers facts only for comparisons without arithmetic, only for functions
  that cannot fail, and only for direct calls.
- A loop invariant (0.2.5, preview) that names the variable of a `for` loop over an inclusive range (`0..=n`) is not
  known after the loop; the invariants of loops over collections and iterators cannot name the element. The
  conditions analysis relates values by orders with constant offsets (`a <= b + k`): a relation that needs a sum of
  variables (`x + y <= n`) or a product is kept only where a condition states it, and the relations kept at a join
  are those between at most 24 values that both paths mention.

- Calls of `@pure` functions (0.2.1, preview) are never evaluated by the compiler, also not for constant arguments;
  a call is known only from a call of the same function with the same argument values before it. Their arguments
  have no arithmetic, and a call through a function pointer is no term. A call whose result is a link (or holds
  one) is never known: links to equal values may still lead to different places.

- Arithmetic is allowed in preconditions only, on integers, and is known at calls only as constants, offsets with
  constants and values computed before (see above); conditions of variables compare values.
- The fact engine knows differences with constants only: `a - b > 0` cannot be shown from `a > b`, and
  `(n - 1) * n` is not related to `n * n` there. *Since 0.2.6* the [solver](#the-solver) decides such obligations
  from the same facts; it learns nothing about values the facts do not track (bitwise operations, wrapping and
  saturating arithmetic, floats).
- Facts about values reached through index projections (`xs[i] > 0`) are not tracked. The conditions of fields
  in elements (`ps[i].x`) are known where the field is read, and about its copies, but tests of such fields are not.
- In generic code, obligations are checked per instance (see above), and the trait's own conditions are not
  checked against calls in generic bodies separately.
