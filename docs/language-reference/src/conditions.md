# Conditions

A **condition** states what must be true about values: a divisor is not 0, an index lies inside an array. The compiler
proves it while it compiles, so the program does not have to test it when it runs. Conditions are written after a
colon, behind the name they speak about:

```oof
use std.io

u32 div(u32 a, u32 b: b != 0) { a / b }     // `div` may only be called with `b != 0`

u8 main() {
    u32 parts: parts > 0 = 4                 // `parts` is always greater than 0
    io::println(f"{div(100, parts)}")        // proven: `parts > 0`, so it is not 0
    0
}
```

```text
25
```

Because every caller guarantees `b != 0`, the division in `div` needs no check. That is what conditions are good for:
they move a check out of a function to its callers, who often know the answer already.

There are several kinds:

| Condition of | Written | Says |
|---|---|---|
| a parameter | `u32 b: b != 0` | what a caller must guarantee ([preconditions](#preconditions)) |
| a result | `u32 max(..) ensure max >= a` | what the function guarantees ([postconditions](#postconditions)) |
| a loop | `while c ensure i <= n { .. }` | what is true in every iteration ([loop invariants](#loop-invariants-and-ensure)) |
| a point in the code | `ensure i == n` | what is true there |
| a variable | `u32 x: x > 10 = 20` | what is true of its value [at any time](#conditions-on-variables) |
| a field of a struct | `struct S(u32 n: n < 8)` | what is true of [every value of the struct](#conditions-on-struct-fields) |

What happens if the compiler cannot prove a condition depends on the kind:

- For a **precondition**, the program checks it before the call and panics if it is false. The check is listed in the
  [instrumentation report](hbc/report.md); in [static mode](hbc/static-mode.md) for `contract` it is an error.
- **All others** must be proven, otherwise the program does not compile. To check such a condition while the program
  runs, write [`assume`](#assume-in-place-of-ensure) instead of `ensure`.

## Preconditions

A parameter declared `T name: cond` has a precondition. In the function, the condition is known to be true. At a call,
it must be true for the arguments:

```oof
u32 countdown(u32 n: n > 0) {
    if n > 1 { countdown(n - 1) } else { n }      // proven: `n > 1`, so `n - 1 > 0`
}

u8 last([]u8 xs: xs.len > 0) {
    xs[xs.len - 1]                                // needs no check
}
```

Such a call may go through a [function pointer](#function-types), too. If the condition is certainly false, the call
is a compile error:

```oof,error
u32 div(u32 a, u32 b: b != 0) { a / b }

u32 broken() { div(1, 0) }        // error: 0 is 0
```

```text
error: the precondition `0 != 0` of `div` never holds here
```

### Checked preconditions

If the compiler cannot tell, the program tests the condition right before the call:

```oof,panic
u32 div(u32 a, u32 b: b != 0) { a / b }

u32 share(u32 x) {
    div(10, x)          // checked: `x != 0` is not known here
}

u8 main() {
    share(0) as u8
}
```

```text
panic: runtime check C0001 in share failed: the precondition `x != 0` of `div` does not hold
```

This check is called `C` in the [instrumentation report](hbc/report.md), which also says why the condition is not
proven. There are three ways to get rid of it:

- **Test before the call:** `if x != 0 { div(10, x) }`.
- **Pass the condition on:** `u32 share(u32 x: x != 0)`. Now the callers of `share` must guarantee it.
- **Require proofs** with [static mode](hbc/static-mode.md): `@static(contract)`, or `@static` for all checks. Then the
  check is an error, so none can slip in.

A [`@nopanic`](items/capabilities.md) function cannot contain such a check, since the check may panic.

### Constant arguments {#constant-arguments}

If all values that a condition reads are constants, the compiler does not need facts: it computes the condition while it
compiles, also one that calls a function with loops. So a wrong constant is found before the program runs, and a right one
costs nothing when it runs:

```oof,static
@pure
u1 is_number([]char text) {
    for c in text { if c < '0' || c > '9' { return false } }
    text.len > 0
}

u0 set_port([]char text: is_number(text)) {}

[]char STANDARD = "8080"

u0 example() {
    set_port("443")            // computed: true, so nothing is checked
    set_port(STANDARD)
    text := "80"
    set_port(text)
}
```

```oof,error
# @pure
# u1 is_number([]char text) {
#     for c in text { if c < '0' || c > '9' { return false } }
#     text.len > 0
# }
# u0 set_port([]char text: is_number(text)) {}
u0 example() { set_port("80a") }        // error
```

```text
error: the precondition `is_number("80a")` of `set_port` is false
```

Constants are literals, arrays and slices of constants, variables that are assigned only once and hold a constant, and
global variables that cannot change and whose value is written as constants. The computation follows the
rules of the program that runs: integers have the same sizes, and an overflow panics.

If the computation panics, takes more than 10,000,000 steps, or needs what does not exist while compiling (an
`extern` function or `unsafe` code of the program), nothing is decided: the program checks the condition when it runs, and
the report names the reason. All conditions of a program together may take 200,000,000 steps.

The same holds for a condition whose result may differ between machines: one that uses a function of the C math library such
as `sin`, `pow` or `ln`, or writes a floating point number as text. The other operations on floating point numbers (`+`, `/`,
`sqrt`, `fma`, `floor`, comparisons) give the same result everywhere, so the compiler computes with them.

A false condition is a compile error only if its call is reached whenever the function around it runs. Behind a branch, an
early `return` or a `!`, and in a loop, it stays a check, because the program may keep itself from the call. It also stays one
after something that may not return: a call of `process::exit`, a panic that the program writes (`oof "too large"!!`), a loop
that is not proven to end, a call through a function pointer or of an `extern` function of the program, and a call of a
function that does one of these:

```oof
# @pure
# u1 is_number([]char text) {
#     for c in text { if c < '0' || c > '9' { return false } }
#     text.len > 0
# }
# u0 set_port([]char text: is_number(text)) {}
[]char PORT = ""

u0 example() {
    if is_number(PORT) { set_port(PORT) }   // no error: the call never runs
}
```

It also stays a check in a lambda, in a task and in an instance of a generic function (`f[3]()` with `u0 f[u32 N]()`), which
may never run.

This holds for preconditions. The conditions of results, loops, variables and fields are only proven from facts.

### What the compiler knows

The compiler collects *facts* on the way to a call and looks whether the condition follows from them. Facts come from

- **tests**: in the branch of `if b != 0 { .. }`, after a loop `while i < xs.len { .. }` (then `i >= xs.len`), in the
  arms of a `match` on integers, and after an `assume`. A test may be stored in a variable first
  (`ok := x != 0; if ok { .. }`);
- **conditions**: the function's own preconditions, and the conditions of the variables and fields it reads;
- **assignments**: after `y := x`, both are equal, and after `m := n - 1`, `m` is one less than `n`;
- **lengths**: a slice of a whole array is as long as the array;
- **casts between integer types**, if they keep the value: always for a cast to a larger type, and otherwise if the
  value is known to fit;
- **loop counters**: in `for d in lo..hi`, `lo <= d` and `d < hi`;
- **ranges**: the sum, difference and product of values with known limits has known limits. This also holds for the
  result of a function (`u32 two() { 2 }`), for the elements of an array of constants, and for `min`, `max` and
  `clamp`.

```oof,static
u32 div(u32 a, u32 b: b != 0) { a / b }

u32 examples(u32 t, u32 n) {
    mut sum := 0u32
    for d in 1..10u32 { sum = sum.max(div(t, d)) }    // `d >= 1`
    divisors := [3u32, 5, 6]
    // the elements are between 3 and 6
    for d in divisors { sum = sum.max(div(t, d)) }
    sum.max(div(t, n.max(1)))                         // `n.max(1)` is at least 1
}
```

A fact ends when a value it speaks about may change: by an assignment, by a write through a link that may lead to the
value, or by a call that may write it. For calls, the compiler looks into the called function and what it calls: a
function that writes no `usize` through a link keeps every fact about lengths and positions.

```oof
struct Tokens([u32] list, usize at)

u32 next(&mut Tokens ts: ts.at < ts.list.len) {
    t := ts.list[ts.at]
    ts.at += 1
    t
}

usize count(&Tokens ts) { ts.list.len }              // writes nothing

u32 sum(&mut Tokens ts) {
    mut total := 0u32
    while ts.at < ts.list.len {
        discard count(ts)                     // keeps the fact `ts.at < ts.list.len`
        total +|= next(ts)                    // proven; now `ts.at` has changed
    }
    total
}
```

### Facts in other checks

Facts also remove the checks of ordinary operations. A division needs no check if the divisor cannot be 0. A sum,
difference or product needs no overflow check if the limits of its operands show that the result fits. An index needs
no check if it is known to be less than the length:

```oof,static
u32 last_of([]u32 xs, usize lo, usize hi: lo < hi && hi <= xs.len) {
    width := hi - lo                             // cannot overflow: `lo < hi`
    if width > 3 { xs[hi - 4] } else { xs[lo] }  // both indexes are inside `xs`
}
```

### Preconditions that bound recursion

A precondition can limit how deep a recursion goes, and with it how much stack a program needs. With
`u32 depth(&Tree t, u32 fuel: fuel <= 64)`, a function that calls itself with `fuel - 1` nests at most 65 times. The
length of a sequence works as well. See [The stack](hbc/stack.md#recursion-with-a-proven-depth).

## What a condition may say {#the-fragment}

```ebnf
condition  = comparison | term | "!" condition | condition "&&" condition | condition "||" condition
           | "(" condition ")" ;
comparison = term ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) term ;
term       = literal | type "::" constant | name { "." field } [ ".len" ] | "*" term
           | term ( "+" | "-" | "*" | "/" | "%" ) term | "(" term ")"
           | path "(" [ arg { "," arg } ] ")" | place "." name "(" [ arg { "," arg } ] ")" ;
arg        = term | "&" place ;
```

A condition compares literals, constants (`u8::MAX`), variables, their fields and lengths, joined with `&&`, `||` and
`!`. Both sides of a comparison have the same number type, `char` or `u1`; a literal takes the type of the other side.

It may also calculate ([below](#arithmetic-in-preconditions)) and call functions without side effects
([below](#calls-of-pure-functions)). Everything else is an error, for example indexing, bit operations and wrapping
arithmetic. Compute such a value before the call and pass it as a parameter.

Which names a condition may use depends on where it stands:

| Condition of | May read |
|---|---|
| a parameter | all parameters, also later ones, `this`, and globals that are not `sync` |
| a parameter of a function type | the named parameters of the type |
| a variable | what lies in the variable itself, and immutable globals (not `@tls`) |
| a field | what lies in the fields of the same value, and immutable globals (not `@tls`) |

### Arithmetic in preconditions

Preconditions may calculate with integers: `+`, `-`, `*`, `/` and `%`. A typical case is a square matrix that is
stored in one array:

```oof,static
u0 fill([]mut f64 m: n * n <= m.len, usize n) {
    for i in 0..n {
        for j in 0..n { m[i * n + j] = 0.0 }    // no bounds check, no overflow check
    }
}
```

Both operands have the same integer type, and so has the result. The arithmetic must be *defined*: a condition whose
calculation would overflow or divide by zero is false. So `n * n <= m.len` also says that `n * n` fits into a `usize`.

The conditions of postconditions, loop invariants, `ensure` and `assume` may calculate in the same way. The conditions
of variables and fields may not: they only compare values and call pure functions.

### Calls of pure functions

A condition may call a function that has no side effects and whose result depends only on its arguments. Most often it
is declared [`@pure`](items/capabilities.md#pure-functions-pure), but any function will do for which the compiler can
show this:

```oof,static
@pure
u1 is_sorted([]u32 xs) {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] { return false }
    }
    true
}

u32 smallest([]u32 xs: xs.len > 0 && is_sorted(xs)) { xs[0] }

u32 smallest_or_zero([]u32 xs) {
    if xs.len > 0 && is_sorted(xs) { smallest(xs) } else { 0 }  // proven by the test
}
```

The compiler runs the function only if all arguments are [constants](#constant-arguments). Otherwise it only knows what a
test, an `assume` or a precondition said about a call with the *same arguments*. So `x % 4 == 0` does not prove `even(x)`,
but `if even(x) { .. }` does.

Such a fact ends when something changes that the function reads: an argument, or memory that the arguments lead to.

```oof
struct Pair(u32 a, u32 b)
impl Pair { @pure u1 .ordered() { this.a <= this.b } }

u32 gap(&Pair p: p.ordered()) { p.b - p.a }

u32 widen(&mut Pair p) {
    if !p.ordered() { return 0 }
    before := gap(p)              // proven
    p.a = 0
    before.max(gap(p))            // checked at run time: `p.a` has changed
}
```

The arguments are values, or links to variables (`&k`), without arithmetic. The called function cannot fail and has no
preconditions of its own.

## Function types

Preconditions belong to the type of a function: `div` above has the type `fn u32 (u32 a, u32 b: b != 0)`. The names
of the parameters are only there for the conditions.

A function without a precondition can be used where a type with one is expected, because it needs less than its callers
guarantee. The other way round is an error. In a lambda, the conditions of the expected type are known:

```oof,error
u32 div(u32 a, u32 b: b != 0) { a / b }
u32 add(u32 a, u32 b) { a +| b }

u8 main() {
    fn u32 (u32 a, u32 b: b != 0) f = add                        // fine
    fn u32 (u32 a, u32 b: b != 0) g = (a, b) => a / b  // no check: `b != 0` is known
    fn u32 (u32, u32) h = div                    // error: `h` could be called with 0
    (f(1, 2) +| g(1, 2) +| h(1, 2)) as u8
}
```

## Traits and generics

The functions of a trait may have preconditions, and so may each implementation, independently of the trait. What
counts at a call is the condition of the implementation that is called:

```oof
trait Pick {
    u32 .pick(usize k)
}

struct Row([u32; 3] xs)

impl Pick for Row {
    u32 .pick(usize k: k < 3) { this.xs[k] }        // no bounds check
}

u32 third(&Row r) { r.pick(2) }                      // proven
u32 pick_from[C: Pick](&C c, usize k) { c.pick(k) }  // checked when `C` is `Row`

u8 main() {
    r := Row([4, 5, 6])
    (third(&r) - pick_from(&r, 1)) as u8 - 1
}
```

In generic code, the caller does not see the condition of the implementation. The compiler checks each instance on its
own (here `pick_from[Row]`), and reports a check for the instances that need one.

## Postconditions

A function can also guarantee something about its result. The condition stands behind `ensure` after the signature, and
the name of the function stands for the result:

```oof,static
u32 max(u32 a, u32 b) ensure max >= a && max >= b {
    if a > b { a } else { b }
}

u32 ratio(u32 part, u32 whole) {
    part / max(whole, 1)              // no check: the result of `max` is at least 1
}
```

The postcondition must be true at every normal end of the function: at the end of the body and at every `return`, but
not where the function fails with an error. The compiler proves it there, and a caller may rely on it.

- The parameters stand for their values at the start of the call. What a link leads to is read at the end:
  `ensure this.len > 0` speaks about the object after the call. There is one exception: in a method of a slice type
  `[]T`, `this.len` is the length at the start, as for a parameter `[]T s`. The method works on the slice that it is
  called with, also if a function that it calls assigns another slice to the caller's variable.
- If the function fails with an error, callers learn nothing. Currently, they also learn nothing from the success of a
  function that *can* fail, and nothing from a call through a function pointer.
- A function without a body cannot have a postcondition.

If the postcondition is wrong, the compiler tries to show an input that proves it:

```oof,error
// error: 11 + 11 is 22
u8 add(u8 a: a > 10 && a < 20, u8 b: b > 10 && b < 20) ensure add > 22 {
    a + b
}
```

```text
error: the postcondition `add > 22` of `add` does not hold
note: counterexample: for `a = 11`, `b = 11` the result is 22, and `22 > 22` is false
```

## Loop invariants and `ensure`

The statement **`ensure c`** makes the compiler prove `c` at that point. From there on, `c` is a known fact. It costs
nothing at run time.

A **loop invariant** is a condition that is true at the start of every iteration. It stands between the head of the
loop and its body:

```oof,static
u32 steps(u32 n: n > 0) {
    mut i := 0u32
    while i < n ensure i <= n {        // the invariant
        i += 1
    }
    ensure i == n    // the loop has ended, so `i >= n`; with the invariant: `i == n`
    100 / i          // no check: `i == n` and `n > 0`
}
```

The compiler proves an invariant twice: when the loop starts, and wherever the next iteration begins (at the end of
the body and at each `continue`). It is then known at the start of the body and after the loop. After a `break`, only
what was known at the `break` is known.

All three loops can have an invariant: `loop ensure c { .. }`, `while x ensure c { .. }` and
`for x in e ensure c { .. }`. It may name the variables that exist before the loop. In a `for` loop over a range it may
also name the loop variable, which then stands for the value of the iteration about to start:

```oof
u32 count_even(u32 n) {
    mut seen := 0u32
    for i in 0..n ensure seen <= i {
        if i % 2 == 1 { continue }
        seen += 1
    }
    seen
}
```

If the proof fails, the error says on which path:

```oof,error
u0 halve(u32 n) {
    mut parts := n + 1
    while parts < 100 ensure parts > 0 {       // error: not true at the `continue`
        if parts == 7 { parts = 0; continue }
        parts += 1
    }
}
```

```text
error: the loop invariant `parts > 0` never holds at this `continue`, where the next iteration starts
```

Most loops need no invariant, because the compiler finds many of them itself. Write one where a proof fails without it.

### Relations across branches and loops

After an `if`, and at the start of each iteration of a loop, the compiler knows what is true on *every* path that leads
there. This works for comparisons of two values such as `a <= b + 1`, also if no path says it literally:

```oof,static
u32 best_of([]u32 xs) {
    mut best := 1u32
    for x in xs {
        if x > best { best = x }       // on this path, `best` has become larger ...
        ensure best > 0                // ... so this is true on both paths
    }
    best
}

usize search([]u32 a, u32 key) {
    mut lo := 0usize
    mut hi := a.len
    while lo < hi decreases hi - lo {
        mid := lo + (hi - lo) / 2
        if a[mid] < key { lo = mid + 1 } else { hi = mid }
    }
    lo
}
```

The binary search has no runtime check at all: the compiler finds out that `lo <= hi <= a.len` is always true. (With
[`decreases`](items/capabilities.md#measures-decreases), it also proves that the loop ends.)

Because this takes compile time, it only happens in functions that use conditions, `ensure` or `decreases`.

### Sums kept through updates

The compiler can also follow sums. If `issued + left == count` is true, and `left` becomes one smaller and `issued` one
larger, the equation is still true:

```oof,static_memory
u32 print_batch(u32 count: count <= 100) {
    mut left := count
    mut issued := 0u32
    while left > 0 ensure issued + left == count {
        left -= 1
        issued += 1
    }
    ensure issued == count             // since `left == 0`
    issued
}

u32 sell([]u32 requests) {
    mut free := 100u32
    mut sold := 0u32
    for n in requests ensure free + sold == 100 {
        if n <= free { free -= n; sold += n }
    }
    sold
}
```

This works for equations of up to four values, and for updates of the form `x += e` and `x -= e`. Any other
change of a value ends the equation.

## `assume` in place of `ensure`

`ensure` always needs a proof. Where the compiler cannot give one, write `assume` in the same place. The program then
checks the condition when it runs, and the code after it may rely on it:

```oof
@copy
struct Date(u32 month, u32 day)

u32 day_of_year(Date d) assume day_of_year >= 1 && day_of_year <= 366 {
    d.month * 30 +| d.day - 30               // checked at every return
}

u32 per_day(u32 total, Date d) {
    total / day_of_year(d)                   // no check: the result is at least 1
}

u32 double_until(u32 n, u32 start) {
    mut step := start
    while step < n assume step > 0 {         // checked before every iteration
        step *= 2
    }
    n / step                                 // no check: `step > 0`
}
```

A failed check panics with `runtime check S0001 in f failed: the assumed condition .. does not hold`. Because the
program itself asks for these checks, the report shows them only with `--report=all`. [Static mode](hbc/static-mode.md)
does not allow them.

If the compiler can prove the condition after all, it generates no check and suggests `ensure`:

```oof,warning
pub u32 next(u32 f: f < 10) {
    assume f < 20          // warning: always true
    f + 1
}
```

```text
warning: this `assume` always holds: `f < 20`
```

`assume` can state more than conditions; see [Assumptions](hbc/assume.md).

## Conditions on variables

A variable declared `T x: cond = init` keeps its condition for its whole life. Every assignment must fulfil it, and
every read may rely on it. This works for `mut` and `sync` variables and for globals:

```oof,error
u8 main() {
    mut u32 y: y > 3 = 4
    y += 2                      // fine: 6 > 3
    y = 1                       // error: 1 is not greater than 3
    100 / y as u8
}
```

```text
error: the condition `y > 3` of `y` never holds after this assignment
```

The condition of a variable may read only what lies *in the variable itself*: numbers, fields, the length of an array.
It cannot look through a link or an owner, or at the elements of a growable array `[T]`. Others can change what lies
there without a write to the variable, for example through a link that is older than the variable:

```oof,error
struct Pos(usize at)

u8 main() {
    pos := new Pos(0)
    old := &mut *pos
    *mut Pos p: p.at < 2 = pos      // error: `p.at` does not lie in `p`
    old.at = 99                     // no write to `p`
    0
}
```

```text
error: the condition of a variable cannot read through a link or an owner
```

So a value passed to a [`@pure` function](#calls-of-pure-functions) in such a condition must hold everything itself, like
a number, an array `[T; N]` or a struct of them. Its type decides this, not what the function does. Put a condition on
what lies behind an owner on a field of that type (`struct Pos(usize at: at < 2)`), where every write is checked, or on a
parameter: a precondition is checked at every call and may look through links and owners.

Such a condition cannot read a `@tls` global either, because every thread has its own: the value could satisfy the
condition on one thread and break it on another.

The compiler must see every change of the variable. Therefore no mutable link to it can be created: not with `&mut x`,
not with a method that changes it, not with a mutable slice. Copy the value into a variable without a condition,
change it there and assign it back. `lock x as mut v { .. }` is allowed, and assignments to `v` are checked, also in a
lambda that captures `v`. A `lock` of a part that the condition reads (`lock v.at as mut a` inside the block) is an error:
nothing would check the assignments to `a`.

Taking the value of an optional leaves `none`, which is a change too. With `?Key k: size(&k) > 0`, `if some(x) = k { .. }`
is an error if the condition is not known to hold for `none`. Match a link instead (`if some(x) = &k { .. }`), which leaves
the value in place.

The same holds for a `sync` variable with a condition: `&mut x`, a link of the type `&mut sync T`, is an error, because
whoever locks the link does not know the condition. `&x`, which only lends the variable for reading, is allowed.

## Conditions on struct fields

A field may have a condition as well. It may also speak about the other fields. Every value of the struct fulfils the
conditions of all its fields:

```oof,static
@copy
struct Span(usize lo, usize hi: lo < hi)

usize width(Span s) { s.hi - s.lo }                        // no check: `lo < hi`
u32 last([]u32 xs, Span s: s.hi <= xs.len) { xs[s.hi - 1] }  // no check

u0 grow(&mut Span s) {
    if s.hi < 100 { s.hi += 1 }                        // the condition is still true
}
```

- **Creating** a value must fulfil the conditions: `Span(1, 5)` is fine, `Span(5, 1)` is an error.
- **Writing** a field must keep all conditions that speak about it. Taking the value of an optional field writes `none`.
  Not checked yet: a change further inside a field that a condition passes to a function (`s.p.a = 9` with
  `P p: top(&p) < 4`).
- **Reading** a field may rely on them.

Fields that depend on each other often change together. Assign the whole value (`s = Span(3, 4)`), or write several
fields at once with a [joint assignment](expr/operators.md#joint-assignment):

```oof
@copy
struct Span(usize lo, usize hi: lo < hi)

u0 move_by(&mut Span s, usize n: n < 100) {
    if s.hi < 1000 {
        s.lo, s.hi = s.lo + n, s.hi + n        // checked for both writes together
    }
}
```

As for variables, the compiler must see every change. A mutable link to a field with a condition is an error
(`&mut s.hi`, or `b.data.push(1)` if a condition speaks about `b.data`). Link to the whole struct instead and write
the field through that link.

A condition of a field reads only what lies in the value itself, like that of a [variable](#conditions-on-variables).
[Unsafe code](unsafe.md) that writes a struct value must keep its conditions.

## The solver

The compiler proves most conditions with a simple and fast method: it compares facts such as `a <= b + 1`. What this
method cannot decide goes to a second one, the solver [z3](https://github.com/Z3Prover/z3). It can work with products,
quotients and combinations of conditions:

```oof,static_memory
u32 area(u32 w, u32 h: w * h <= 10000) { w * h }

u32 tile(u32 w, u32 h) {
    if w <= 100 && h <= 100 { return area(w, h) }    // proven by the solver
    0
}
```

**Machine numbers.** The solver works with the numbers that the program really has. A value lies in the range of its
type, and a calculation that would overflow does not count as true:

```oof
u8 half_of_double(u8 x: x * 2 >= x) { x }

u8 f(u8 y) { half_of_double(y) }         // checked: 128 * 2 does not fit into a `u8`
u8 g(u8 y) {
    if y < 128 { half_of_double(y) } else { 0 }        // proven
}
```

**Checks.** In functions with conditions, the solver also tries to remove overflow, division and bounds checks:

```oof
@copy
struct Window(usize lo, usize hi: lo < hi && hi <= 8)

u8 middle([u8; 8] a, Window w) { a[w.lo + (w.hi - w.lo) / 2] }   // no check
u8 behind([u8; 8] a, Window w) { a[w.hi - w.lo] }           // checked: 8 is possible
```

**Counterexamples.** If a condition is not proven, the compiler looks for inputs that break it: the solver proposes some,
and the compiler runs the function with them and with other likely values. If a run breaks the condition, the error shows
its inputs directly below the code (as a note with `--diagnostics=plain`):

```oof,error
u32 square(u32 x: x <= 10) ensure square < 100 {     // error: 10 * 10 is not below 100
    x * x
}
```

```text
error: the postcondition `square < 100` of `square` does not hold
note: counterexample: for `x = 10` the result is 100, and `100 < 100` is false
```

The preconditions allow the inputs of every counterexample. For a precondition at a call, the example is in the report
instead.

If the error has no counterexample, the condition may still be false for some input:

- The compiler tries at most a few thousand inputs, and each run may take only a limited number of steps.
- It runs only functions without side effects whose parameters are numbers, `u1`, `char` or slices of them. For other
  functions, it shows the inputs of the solver, and only if the function has no loops and no calls.

**Floating point numbers.** Conditions may compare them, but the solver proves nothing from calculations with them. It
still looks for counterexamples, with the exact rules of IEEE 754, where rounding and very small numbers cause surprises:

```oof,error
// error: the result may be rounded to 0
f32 div(f32 a: a != 0, f32 b: b != 0) ensure div != 0 {
    a / b
}
```

**The same result every time.** The solver stops after a fixed number of steps, not after a time. So a program does not
compile on one day and fail on another because the machine is busy. `--solver-rlimit=<n>` changes the number of steps
(1,000,000 by default), and `--solver=none` turns the solver off.

**Trust.** These proofs depend on z3 being correct. The
[instrumentation report](hbc/report.md#proven-by-the-solver) therefore lists everything that only the solver proved.

## Limits {#limits-009}

If the compiler does not prove something that you know is true, it may be one of these cases:

- Elements of arrays: a test such as `xs[i] > 0` gives no fact. Copy the element into a variable and test that.
- Bit operations, wrapping and saturating arithmetic: nothing is known about their results beyond their limits.
- Functions in conditions are never evaluated, not even for constants.
- Relations with more than two variables, such as `x + y <= n`, are only followed through a loop if a condition states
  them, or if they are equations (see [Sums kept through updates](#sums-kept-through-updates)).
- An invariant that names the variable of a loop over `0..=n` is not known after the loop. An invariant cannot name the
  element of a loop over an array.
- A loop `while i != n ensure i <= n { i += 1 }` is not proven, but `while i < n ..` is. Compare with `<` rather than
  with `!=` where a proof depends on it.

In all these cases, a test before the call, or an `assume`, gives the compiler the fact that it misses.
