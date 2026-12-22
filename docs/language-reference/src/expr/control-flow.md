# Control flow

## Conditions

```text
if_expr   = "if" condition body { "else" "if" condition body } [ "else" ( body | expression ) ] ;
body      = block | "=>" expression ;
condition = expression
          | pattern "=" expression ;
```

A condition is either an expression of type `u1` (no implicit conversion to `u1` exists) or a *pattern
condition* `p = e`. Because an assignment has type `u0` and can never be a condition, an `=` at the top level of a
condition always introduces a pattern condition.

The condition is evaluated; if it holds, the following block is executed, otherwise the next `else if` condition is
tried, and finally the `else` branch, if any. Each block is its own scope.

The branches after the conditions are always blocks. The last branch, after `else`, may also be an expression
without braces (*since 0.0.9-preview*, D-2026-12-13d): `else return x`, `else break`, `else oof::Missing`,
`else 0`. The expression extends as far as an expression does, `if c { 1 } else 2 + 3` takes `2 + 3`, and ends with
the statement, at a line break or `;` (like the value after [`catch`](../errors.md#catch)). An `else` directly after
the block of an `if` always belongs to the `if`, so `if c { a } else o else v` has the branch `o else v`.

```oof
if n >= 0 { } else oof::Negative
u32 v = if n < 100 { n as u32 } else return 0
for x in xs {
    if x % 2 == 0 { found = x } else continue
}
```

### Bodies with one expression

*Since 0.0.22, preview* (D-2026-12-22c). Wherever a block follows — a branch of `if`, the body of a loop or of a
[function](../items/functions.md#bodies-with-one-expression) — `=> e` may stand for the block `{ e }`. It is exactly
that block (its own scope included); the compiler makes no other difference:

```oof
u32 sign(i32 x) => if x > 0 => 1 else if x < 0 => 2 else => 0
while i < n => i += 1
for k in 0..4 => sum += k
while j < 5 ensure j <= 5 => j += 1
```

The expression extends as far as an expression does and ends with the statement, at a line break or `;`, like the
branch after `else`. Two rules settle what follows it:

- The branch after `else` is written `else => e`, which reads like the other branches; `else e` without the arrow
  stays valid (see above), and both are the same. In the branch `if c => a` an `else` ends `a` and belongs to the
  `if`, so it is never the operator `a else b` there (write `if c => (a else b)`); a dangling `else` belongs to the
  innermost `if`: `if a => if b => x else => y else => z` is `if a { if b { x } else { y } } else { z }`. In the
  bodies of loops and functions `else` is the operator as usual.
- The `=>` after the condition ends it, so `if (a || b) => 1` has a parenthesized condition, not a lambda; a lambda
  in the body is one (`if c => (x) => x + 1 else => f`). In a `match` arm, `x => if c => a else => b` is an arm whose
  value is the `if`.

A pattern condition holds if the value of `e` matches the refutable pattern `p`
(see [Pattern matching](match.md)). The bindings of `p` are in scope only in the block that follows. `e` is a place
task: it is inspected in place, and payloads are transferred only into the bindings, as for `match`.

```oof
if some(x) = cache.lookup(key) {
    use_value(x)
} else if n > 10 {
    log("miss")
}

if Shape::Circle(r) = s { area = 3.14 * r * r }
```

If `e` is a call of a [fallible function](../errors.md) and `p` is an `Ok(..)` or `Err(..)` pattern (bare or written
`Result::Ok(..)`), the call is not handled but taken as its [`Result[T, E]` value](../types/results.md#matching-a-call),
as if it were stored in a variable first. Any other pattern matches the value of the call, so the call must be
handled (*since 0.0.9-preview*, D228):

```oof
if Err(e) = parse(text) { io::println(f"not a number: {e}") }
if some(x) = lookup(key)! { use_value(x) }     // `?T lookup(..) !E`: the optional is matched after `!`
```

### `if` as an expression

An `if` with an `else` branch has a value: the value of the executed block. If the task expects a type `T`
(declaration with explicit type, argument, return value), each non-diverging branch must be implicitly convertible
to `T`. Otherwise the type of the `if` is that of the first non-diverging branch to which all other branches convert
(see [Unifying branches](../types/conversions.md#unifying-branches)). The `if` is diverging if all branches are
diverging.

An `if` without `else` whose block has type `u0` or is diverging has type `u0`. *Since 0.0.2*, an `if` without
`else` whose block has a value of another type `T` has the [optional](../types/optionals.md) type `?T`: its value is
`some` of the block's value if a condition holds, and `none` otherwise (in 0.0.1 this was an error). If the task
expects `?T`, the block is converted to `T`.

```oof
u32 max = if a > b { a } else b
u32 v   = if c { 1 } else return 0
?u32 w  = if c { 1 }                       // some(1) or none
x := if n == 1 { 'a' } else if n == 2 { 'b' }   // ?char
u32 y   = if c { 1 }           // error: mismatched types: expected `u32`, found `?u32`
```

## Loops

```text
loop_expr  = "loop" [ ensure_clause ] [ decreases_clause ] body ;
while_expr = "while" condition [ ensure_clause ] [ decreases_clause ] body ;
for_expr   = "for" [ "mut" | "&" [ "mut" ] ] [ type ] identifier "in" expression [ ensure_clause ] body ;
body       = block | "=>" expression ;          // `=> e` is `{ e }`, since 0.0.22, preview
```

Loops have no labels (see [Keywords](../lexical/keywords.md#no-labels)).

*Since 0.2.5, preview* (D215): `ensure inv` between the head of a loop and its body declares a **loop invariant**,
a [condition](../conditions.md#loop-invariants-and-ensure) the compiler proves when the loop starts and on every path
into the next iteration, and then knows at the start of every iteration and after the loop:

```oof
mut seen := 0u32
for i in 0..n ensure seen <= i {           // `i`: the value of the iteration about to start
    if i % 2 == 1 { continue }
    seen += 1
}
```

*Since 0.2.8, preview*: `decreases e` after the head of a `while` or `loop` (and its invariant) declares a
[measure](../items/capabilities.md#measures-decreases): an unsigned integer that every iteration makes smaller, which
proves that the loop ends (`while lo < hi decreases hi - lo { .. }`).

The body of each loop is a block (also written [`=> e`](#bodies-with-one-expression)); each iteration executes it in a fresh scope, whose variables are destroyed at
the end of the iteration.

### `loop`

`loop { body }` executes its body repeatedly until it is left by `break`, `return`, a thrown error or a panic.

The value of a `loop` is the value of the `break` that ends it. All `break` expressions targeting the loop must
have operands of the same type (`break` without an operand has the operand `u0`). A `loop` that is not the target
of any `break` is diverging.

```oof
u32 first_even = loop {
    u32 x = next()
    if x % 2 == 0 { break x }
}
```

### `while`

`while c { body }` evaluates the condition before each iteration and executes the body if it holds; otherwise the
loop ends. The condition may be a pattern condition, whose bindings are in scope in the body:

```oof
while some(n) = stack.pop() {
    process(n)
}

while Ok(t) = next_token(&mut ts) {            // reads tokens up to the first error
    process(t)
}
```

A `while` loop has type `u0`. `break` inside it must not have an operand.

### `for`

`for x in e { body }` executes the body once for each element produced by the *iterand* `e`. `e` is evaluated
once, before the first iteration. The loop variable `x` is a new variable in the scope of each iteration. Its
*binder* says how it gets each element (*since 0.0.6*, D94):

| Binder | The loop variable | Iterands |
|---|---|---|
| `for x`, `for mut x` | holds the element: a copy of a copy element; a move element is moved out of the consumed container | ranges, owning containers; slices and links with copy elements |
| `for &x` | links to the element (`&T`) | arrays, growable arrays, slices, links to them |
| `for &mut x` | links mutably to the element (`&mut T`); the container must be a mutable place (a slice `[]mut T`, a link `&mut`) | arrays, growable arrays, slices, links to them |

`for mut x` makes the variable mutable (changing it does not change the container). *Since 0.0.9*, the variable may
be a list of unpacking targets in parentheses when the elements are [tuples](../types/tuples.md): `for (k, v) in e`
unpacks each element (`k, v := element`), `for &(k, v) in e` and `for &mut (k, v) in e` bind links to the elements
of each element; the targets carry their own `mut`. `&` is a binder only if the
name and `in` follow it (`for &x in a`); otherwise it starts the type of the variable: an optional type annotation
`for T x in e` must equal the type of the variable, and an annotation with a link to the element type links like the
binder, `for &mut Node n in nodes` is `for &mut n in nodes`. A `for` loop whose body has type `u0` (or is diverging)
has type `u0`; a `for` loop whose body has a value collects the values (see [Collecting loops](#collecting-loops)).
`break` inside a `for` loop must not have an operand.

The iterand must be one of the following:

| Iterand `e` | `for x in e` | `for &x in e` / `for &mut x in e` |
|---|---|---|
| `a..b`, `a..=b` | each value of the range (the integer type or `char` of the bounds), in increasing order | error |
| a `Range[T]` value (*since 0.0.16*), `T` an integer type or `char` | each value from `r.lo` to `r.hi` (included if `r.inclusive`), in increasing order: the same counting loop | error |
| *owning container*: array `[T; N]`, growable array `[T]`, or an owner `*[T; N]` / `*[T]` of one (value or place) | copy `T`: a copy of each element, a place stays usable; move `T`: *consuming*, each element is moved into `x` | links to each element |
| slice `[]T`, `[]mut T`, or a link to an array or growable array (`&[T]`, `&mut [T; N]`, ..) | copy `T`: a copy of each element; move `T`: error (hint: `for &x in e`) | links to each element; `&mut` needs `[]mut T` / `&mut` |
| `&a`, `&mut a` written as the iterand | links to each element (`&T`, `&mut T`): `for x in &a` is `for &x in a` | error: the iterand already links |
| any other type: an iterator or a container implementing the [iterator traits](#iterators) | the values of the iterator: `c` consumed, `&c` / `&mut c` linked | as `for x in &c` / `for x in &mut c` |

Elements of arrays and slices are visited in increasing index order. The bounds of a range and the length of a slice are determined once,
when the iterand is evaluated; so is the length of a container whose elements are copied, and each access checks the
current length (bounds check `B`, proven when the container does not change in the body).

**Consuming loops.** Iterating with `for x` over an owning container of move elements *consumes* it: the container
is moved into the loop (so it need not be `mut`, and a place is moved-out afterwards), each element is moved into
`x`, and the container is destroyed after the loop. A consumed growable array is empty when it is destroyed, which
the compiler knows statically (see [arrays of linear elements](../ownership/lifecycle.md#arrays-of-linear-elements)). If the loop is left early by
`break`, `return` or a thrown or forwarded error, the loop variable is destroyed first and then the elements that
have not been visited yet, in increasing index order. For a linear element type (see
[Destructors](../ownership/lifecycle.md#destructors)), that is a compile error: the loop must reach every element,
or the elements are taken one by one with `while some(x) = a.pop() { .. }`, which leaves the rest in `a`. As with
every variable, the loop variable is destroyed at the end of its iteration unless it was moved away; where its type
is linear, every path through the body must move or consume it.

**Copying loops.** With copy elements, `for x in a` copies each element and leaves the container usable: iterating
twice over `[u32] v` with `for x in v` is fine.

**Linking loops.** Iterating with `for &x` or `for &mut x` (or over `&a` / `&mut a`) creates a link to each element
that exists for its iteration. Like every link, it prevents the container from being destroyed or relocated in the
meantime: growing a growable array inside a loop over it is rejected statically or panics at run time
(see [Address stability](../hbc/address-stability.md)). It does not prevent accesses to the container through other
names; each access through `x` is an ordinary access (see [Links and views](../hbc/links-views.md)).

```oof
[u32; 4] a = [1, 2, 3, 4]
for i in 0..a.len { total += a[i] }
for x in a { total += x }             // copies; `a` stays usable
for &x in a { total += *x }           // links

mut [*Node] nodes = collect()
for &mut n in nodes { n.value = 0 }   // also: for &mut *Node n in nodes, for n in &mut nodes
workers := for i in 0..4 { thread::spawn { work(i) } }
for w in workers { total += w->join() }   // consumes `workers`, which need not be `mut`
```

### Iterators

*Since 0.0.9-preview (D225).* A `for` loop over a value of any other type uses the iterator traits of the prelude,
which a type of your own can implement:

```oof
pub trait Iterator[T] { ?T mut.next() }                    // the next value, `none` at the end
pub trait Iterable[T] { Iterator[T] .iter() }              // links to the elements: `for x in &c`
pub trait IterableMut[T] { Iterator[T] mut.iter_mut() }    // mutable links: `for x in &mut c`
pub trait IntoIterator[T] { Iterator[T] into_iter(Self c) } // consumes: `for x in c`
```

They are [generic traits](../items/traits.md#generic-traits) whose argument `T` is the type of the loop variable;
`Iterator[T] .iter()` returns some type implementing `Iterator[T]` that each impl chooses. After the built-in forms
above (ranges, arrays, growable arrays, slices, which keep their direct code and their analyses), the iterand is
resolved in this order:

| Iterand | The loop | Loop variable |
|---|---|---|
| `&c`, or `c` with the binder `&x` | over `c.iter()` (`Iterable[T]`) | `T`, usually links |
| `&mut c`, or `c` with the binder `&mut x`; `c` a mutable place | over `c.iter_mut()` (`IterableMut[T]`) | `T`, usually mutable links |
| `&mut it` of an `Iterator[T]` | over `it` in place: the iterator stays usable after the loop | `T` |
| a link `l` to a container | as `&*l` (`&mut *l` with the binder `&mut x`) | as above |
| `it` of an `Iterator[T]` (value or place) | over `it`, which is moved into the loop | `T` |
| `c` of an `IntoIterator[T]` | over `C::into_iter(c)`: `c` is consumed | `T`, owned |

An owner `*C` is iterated like `C`. A container that implements `Iterable` but not `IntoIterator` cannot be
consumed: `for x in c` is an error with the fix `for x in &c`. The loop keeps the iterator in a hidden variable
and calls `next` until it returns `none`; leaving the loop early destroys the iterator (with the elements an owning
iterator has not handed out). Unpacking and [collecting](#collecting-loops) work as for the built-in forms:

```oof
struct Countdown(u32 n)

impl Iterator[u32] for Countdown {
    ?u32 mut.next() {
        if this.n == 0 { return none }
        this.n -= 1
        this.n + 1
    }
}

for i in Countdown(3) { io::print(f"{i} ") }     // 3 2 1
Map[[char], u32] ages = [("ada", 36), ("alan", 41)]
for (name, age) in &ages { io::println(f"{name}: {age}") }   // (&[char], &u32)
for (_, age) in &mut ages { *age += 1 }                       // (&[char], &mut u32)
Set names = for (name, _) in &ages { name.copy() }           // collects into a `Set[[char]]`
```

The collections of [`std.collections`](../stdlib/index.md) implement the traits: a `Map[K, V]` yields its entries
`(&K, &V)` / `(&K, &mut V)` / `(K, V)`, a `Set[T]` its elements `&T` / `T`, a `Deque[T]` its elements from front to
back (`&T`, `&mut T`, `T`) and a `Heap[T]` its elements by link in no particular order, or consumed, largest first.

**Iterators and memory safety.** An iterator over links into a container holds a link to the container (`MapIter`
holds `&Map[K, V]`), and the values it returns link into the container's storage. For hybrid borrow checking these
are ordinary links: a loop that only reads needs no runtime check, and a body that changes the container (an
`insert` that may relocate the entries, a `clear`) while a link from the iterator is still used gets the same
relocation or lifetime check as an index loop that keeps a link from `get` (reported, and an error in
[static mode](../hbc/static-mode.md)), or a compile error where the check would always fail.

### Collecting loops

*Since 0.0.2.* A `for` loop whose body has a value of a type `T` other than `u0` (and is not diverging) is an
expression: it evaluates to the collection of the values of its iterations, in iteration order. (In 0.0.1 such a
body was an error, so no loop changed its meaning.) `while` and `loop` never collect; a `loop` has the value of its
`break`. All binders collect alike: `for &p in people { p.name }` links, `for w in workers { w->join() }`
consumes (*since 0.0.6*).

```oof
squares := for i in 0..5 { i * i }                 // [i32; 5]: [0, 1, 4, 9, 16]
evens   := for i in 0..10 { if i % 2 == 0 { i } }  // [i32]: [0, 2, 4, 6, 8]
names   := for &p in people { p.name }             // [[]char] for a growable array `people`
```

**Array or growable array.** The loop yields an array `[T; N]` if it runs a number of times `N > 0` that is known at
compile time and it cannot skip an element; otherwise it yields a growable array `[T]`. The number of iterations is
known if the iterand is a range whose bounds are integer [constant expressions](../items/globals.md#constant-expressions) (literals,
constant globals and operators on them; a bound that names a local variable is never constant), or an array
`[U; N]` (by value or by link). A loop can skip elements if it is the target of a `continue` or `break`, or if its
values are filtered (below).

If the task expects a type (a declaration with explicit type, an argument, a return value), the expected type
decides: `[T]` makes the loop collect into a growable array even if the count is known; `[T; N]` requires a known
count equal to `N` (a compile error otherwise). The values are converted to the expected element type.

```oof
[u32] v = for i in 0..3 { i }              // growable array, although the count is known
[u32; 4] a = for i in 0..3 { i }           // error: this loop runs 3 times
[u32; 3] b = for i in 0..n { i }           // error: the count is not known at compile time
```

**Array elements.** A loop collects into an array only *plain copy* values: copy types that hold no links or slices
(numbers, `u1`, `char`, structs and enums of such values, arrays of them). The array is built in place, without
any runtime check. Values of move types (structs and enums without `@copy`, owners, growable arrays) and values holding links are collected
into a growable array; expecting an array of them is a compile error. Collecting into a growable array moves each
value into it, like [`push`](../types/arrays.md#growable-arrays).

**Filtering.** If the body has an optional type `?T` and the expected element type (if any) is not optional, the
loop stores only the payloads of the `some` values and yields a growable array `[T]`. An `if` without `else` (type
`?T`) therefore keeps the values for which its condition holds. If optional elements are expected, the `none`s are
kept as elements:

```oof
[?u32] marks = for i in 0..4 { if i != 2 { i } }   // [some(0), some(1), none, some(3)]
```

**`continue` and `break`.** `continue` skips the element of the current iteration; `break` ends the loop and the
collection with the elements collected so far. `break` with an operand is not allowed in a `for` loop. If the loop
is left by `return` or a thrown error, the elements collected so far are destroyed.

**Into other collections.** Where a type with an [implicit constructor](../types/conversions.md#implicit-constructors)
taking a growable array `[E]` is expected, the loop collects into that `[E]` and is passed to the constructor:
`Set[u32] s = for x in xs { x * x }`, `Map[usize, [char]] m = for i in 0..10 { (i, f"{i}") }` (*since 0.0.14*).
A local declaration may leave out the type arguments (`Set s = for ..`, `Map m = for ..`); they are then taken from
the type of the collected values (the payload type for a filtering body), matched against `E`: f-strings and text
literals are taken as owned text `[char]`, an untyped number gets its type by the usual defaulting (`i32`), and a
text literal inside an element (`(i, "x")`) needs the type arguments, since only they turn it into owned text:

```oof
Map m = for i in 0..10usize { (i, f"#{i}") }   // Map[usize, [char]]
Set s = for x in xs { if x > 1 { x * 2 } }     // Set[u32] for `[u32] xs`
Set d = for i in 0..4 { i }                    // Set[i32]
Map[usize, [char]] t = for i in 0..3usize { (i, "x") }
```

Values that do not have the form of `E` (`Map m = for i in xs { i }`) or a body without a value are an error naming
the element type and the constructor.

Nested collecting loops build nested collections: `for i in 0..3 { for j in 0..2 { i * j } }` has type
`[[i32; 2]; 3]`. They are never flattened: an inner loop is a value like any other, so `for i in 0..3 => for j in
0..i => j` is `[[], [0], [0, 1]]` of type `[[i32]]` (the inner counts are not known, so both levels are growable
arrays); a flat result is collected by pushing into one growable array. A collecting loop whose value is not used
is an error (an unused value); end the body with a statement of type `u0` to use the loop as a statement.

**With `=>` bodies** (*since 0.0.22, preview*, D-2026-12-22c). The [one-expression body](#bodies-with-one-expression)
`=> e` collects like `{ e }`, and the branch `if c => v` without `else` filters as above:

```oof
ls := for i in 0..10 => if i % 2 == 0 => i     // [i32]: [0, 2, 4, 6, 8]
sq := for i in 0..5 => i * i                   // [i32; 5]
```

A loop that initializes a variable but has no value is an error at the loop that labels its body: *this `for` loop
has no value for `x`* (a `for` whose body has type `u0` or always leaves the iteration collects nothing), *this
`while` loop has no value* (only `for` collects) and *this `loop` has no value* (it has the value of a `break e`).

## `break` and `continue`

```text
break    = "break" [ expression ] ;
continue = "continue" ;
```

- `break` ends the innermost enclosing loop. An operand is allowed only if the
  target is a `loop`; it becomes the value of the loop. In a [collecting](#collecting-loops) `for` loop, `break`
  ends the collection.
- `continue` ends the current iteration of the innermost enclosing loop and continues with the next iteration (for
  `while`: by evaluating the condition again). In a collecting `for` loop, the iteration contributes no element.
- Both are diverging expressions. Using them outside a loop or across a lambda boundary is a compile error.
- Leaving scopes by `break` or `continue` destroys the live variables of all scopes that are left, innermost first.
- A `continue` starts the next iteration, so it must establish the loop's invariant, if the loop has one; after a
  `break`, only what holds at the `break` is known, not the invariant.

`break` and `continue` always apply to the innermost loop; to leave nested loops at once, put them into a function
and use `return`:

```oof
?usize row_of([][u32; 4] grid, u32 target) {
    for i in 0..grid.len {
        for j in 0..4 {
            if grid[i][j] == target { return some(i) }
        }
    }
    none
}
```

## `return`

```text
return = "return" [ expression ] ;
```

`return e` evaluates `e`, transfers its value to the caller and ends the function. `e` must have the function's
return type or be implicitly convertible to it. `return` without operand is allowed only in functions returning
`u0`. All live local variables of the function are destroyed after `e` has been evaluated, in reverse declaration
order from the innermost scope outwards. `return` is diverging.

A function body whose final expression is `e` returns `e` without an explicit `return`
(see [Blocks](blocks.md#blocks)).

## `unreachable`

*Since 0.0.12, preview.*

```text
unreachable = "unreachable" [ "(" string-literal ")" ] ;
```

`unreachable` states that a point of the program is never reached. It has the type `never`, so it fits wherever a
diverging expression does: as a match arm, as an `else` branch, as the tail of a block of any type.

```oof
i32 op_of(char c) {
    if c == '+' || c == '-' {
        return match c { '+' => 1, '-' => 2, _ => unreachable("only + and - can occur here") }
    }
    0
}
```

The compiler tries to **prove** the claim with the analysis that removes overflow checks: the intervals of the integer,
character and boolean variables of the function, refined by every `if`, `match` and `while` on them, and a search of
the paths into the point that keeps what the tests on each path say (above, the `_` arm needs a `c` that is `'+'` or
`'-'` and neither of them). A proven `unreachable` generates no code and is not reported. Examples the compiler
proves: `if x < 10 { if x >= 10 { unreachable } }`, the arm `_` of `match x { 0..5 => .., _ => unreachable }` after
`if x >= 5 { return .. }`, and the `else` of `if x == 0` after returns for `x > 0` and `x < 0`. It compares variables
with constants; facts about fields, array elements, the results of calls and relations between two variables are not
used.

Otherwise the `unreachable` is a **runtime check** with the code `N` ([Runtime checks](../hbc/runtime-checks.md)): if
the point is reached, the program panics with `reached unreachable code: <reason>` and the location. Like every check
it is listed in the instrumentation report and shown by the language server with the advice how to make it provable,
it is a panic site for [`@nopanic`](../items/capabilities.md), and [strict and static mode](../hbc/static-mode.md)
reject it. To make the claim provable, test the variable earlier with an `if` or a `match` on constants in the same
function, narrow its type (an enum with only the possible cases, an optional instead of a sentinel value), or
restructure the code so that the impossible case has no branch.

An `unreachable` that the compiler shows to be reached whenever its function runs (the code before it can take only
the path to it) is a compile error. If a call lies on that path it is a warning instead: the callee may not return
(`process::exit`). A function that never returns should declare the return type `never`; then the code after its
calls is known not to run. Code after an `unreachable` gets the warning about unreachable code.

The reason is a string literal, not an f-string: the report and the editor show it without running the program, and
a proven `unreachable` keeps no code to compute it. For a panic whose message is computed, or for a point that *can*
be reached (code that is not written yet), panic explicitly with `oof "..."!!` ([Errors](../errors.md)):
`unreachable` is the provable assertion, `oof "..."!!` the general panic.

`unreachable` is a keyword. The optimizer hint `cix.hint::unreachable()` is a different thing: an unsafe function
whose call the compiler trusts never to be reached, without a check (reaching it is undefined behaviour). It is always
called through its module (`hint::unreachable()`), which keeps the two apart.
