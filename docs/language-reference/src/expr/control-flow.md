# Control flow

This page describes how a program decides and repeats: `if`, the three loops, and the ways to leave them. In oof these
are expressions, so most of them can also give a value:

```oof
use std.io

u8 main() {
    n := 7
    kind := if n % 2 == 0 { "even" } else { "odd" }       // `if` has a value
    io::println(f"{n} is {kind}")

    squares := for i in 1..=3 { i * i }            // a `for` loop can collect values
    mut sum := 0
    for s in squares { sum += s }
    io::println(f"{sum}")
    0
}
```

```text
7 is odd
14
```

## Conditions

```ebnf
if_expr   = "if" condition body { "else" "if" condition body } [ "else" ( body | expression ) ] ;
body      = block | "=>" expression ;
condition = expression
          | pattern "=" expression ;
```

The condition of an `if` is an expression of type `u1`; numbers and links do not convert to it. The conditions are
tested in order, and the block of the first one that is true runs. If none is, the `else` branch runs, if there is one.
Each block is a scope of its own.

The last branch may be an expression without braces, which ends with the line: `else return 0`, `else break`,
`else 0`.

```oof
@copy
enum RangeErr(Negative)

u32 small_or_zero(i32 n) !RangeErr {
    if n >= 0 { } else oof::Negative
    u32 v = if n < 100 { n as u32 } else return 0
    v
}
```

### Pattern conditions

A condition can also ask whether a value matches a [pattern](match.md). It is written `pattern = value`, and the names
in the pattern are variables of the block:

```oof
use std.io

@copy
enum Shape(Circle(f32 radius), Square(f32 side))

u0 describe(?u32 id, Shape s) {
    if some(n) = id { io::println(f"number {n}") } else { io::println("no number") }
    if Shape::Circle(r) = s { io::println(f"a circle of radius {r}") }
}

u8 main() {
    describe(some(3), Shape::Square(1.0))
    describe(none, Shape::Circle(2.0))
    0
}
```

```text
number 3
no number
a circle of radius 2
```

An assignment has no value in oof, so `=` in a condition always means a pattern.

If the value is a call that can fail, the patterns `Ok(..)` and `Err(..)` match its
[result](../types/results.md#matching-a-call). For any other pattern, the error must be handled first:

```oof
use std.io

@copy
enum ParseErr(NoDigit)

u8 digit(char c) !ParseErr {
    if c < '0' || c > '9' { oof::NoDigit }
    c as u8 - '0' as u8
}

?u8 half(char c) !ParseErr {
    d := digit(c)!
    if d % 2 == 0 { d / 2 }
}

u32 show(char c) !ParseErr {
    if Err(e) = digit(c) { io::println(f"not a digit: {e}") }
    // `!` handles the error
    if some(h) = half(c)! { io::println(f"half of it is {h}") }
    1
}

u8 main() {
    discard show('8') catch 0
    discard show('x') catch 0
    0
}
```

```text
half of it is 4
not a digit: NoDigit
```

### Bodies with one expression

Instead of a block with a single expression, `=> e` may be written. It means the same as `{ e }`, for the branches of
`if`, the bodies of loops and of [functions](../items/functions.md#bodies-with-one-expression):

```oof
use std.io

i32 sign(i32 x) => if x > 0 => 1 else if x < 0 => -1 else => 0

u8 main() {
    mut sum := 0
    for k in 0..4 => sum += k
    while sum < 10 => sum += 1
    io::println(f"{sign(-5)} {sum}")
    0
}
```

```text
-1 10
```

The expression ends with the line or at a `;`. Two rules avoid misunderstandings:

- In `if c => a`, a following `else` belongs to the `if`. To use the operator `else` of
  [optionals](operators.md#else) there, write parentheses: `if c => (a else b)`. If several `if` are open, the `else`
  belongs to the innermost.
- The `=>` ends the condition. So `if (a || b) => 1` has a condition in parentheses and is not a
  [lambda](lambdas.md).

### `if` as an expression

An `if` with `else` has the value of the branch that runs. All branches must have types that convert to one type:
the expected one, if the context names it, and otherwise the type of the first branch that all others convert to (see
[Unifying branches](../types/conversions.md#unifying-branches)). Branches that leave, such as `return 0`, do not count.

An `if` *without* `else` gives an [optional](../types/optionals.md): `some` of the block's value, or `none` if the
condition is false. If its block has no value, neither has the `if`.

```oof,error
u32 classify(u32 a, u32 b, u1 c) {
    u32 larger = if a > b { a } else b
    u32 v = if c { 1 } else return 0
    ?u32 w = if c { 1 }                            // `some(1)` or `none`
    u32 y = if c { 1 }                             // error: the value is optional
    larger +| v +| (w else 0) +| y
}
```

```text
error: mismatched types: expected `u32`, found `?i32`
```

## Loops

```ebnf
loop_expr  = "loop" [ ensure_clause ] [ decreases_clause ] body ;
while_expr = "while" condition [ ensure_clause ] [ decreases_clause ] body ;
for_expr   = "for" [ "mut" | "&" [ "mut" ] ] [ type ] identifier "in" expression [ ensure_clause ] body ;
body       = block | "=>" expression ;
```

Each iteration runs the body in a new scope: the variables of the body are destroyed at the end of every iteration.

After the head, a loop may state two things that the compiler proves:

- `ensure c`: a [loop invariant](../conditions.md#loop-invariants-and-ensure), a condition that is true at the start of
  every iteration.
- `decreases e` (for `while` and `loop`): a [measure](../items/capabilities.md#measures-decreases), a number that gets
  smaller in every iteration, which proves that the loop ends.

### `loop`

`loop { .. }` repeats its body until it is left by `break`, `return`, an error or a panic. `break e` ends it with the
value `e`:

```oof
use std.io

u8 main() {
    mut n := 100u32
    first := loop {
        if n % 7 == 0 { break n }
        n += 1
    }
    io::println(f"{first}")
    0
}
```

```text
105
```

All `break`s of a loop must have values of the same type, or none. A `loop` without a `break` never ends normally.

### `while`

`while c { .. }` tests the condition before every iteration and ends when it is false. The condition may be a
[pattern condition](#pattern-conditions); then the loop runs as long as the pattern matches:

```oof
use std.io

u8 main() {
    mut [u32] stack = [1, 2, 3]
    while some(n) = stack.pop() {       // `pop` gives `none` when the array is empty
        io::println(f"{n}")
    }
    0
}
```

```text
3
2
1
```

A `while` loop has no value.

### `for`

`for x in e { .. }` runs its body once for every element of `e`: the numbers of a [range](operators.md#ranges), the
elements of an array or slice, the entries of a map.

```oof
use std.io

struct Node(u32 value)

u8 main() {
    mut total := 0u32
    for i in 0..4u32 { total += i }               // 0, 1, 2, 3
    [u32; 3] numbers = [1, 2, 3]
    for x in numbers { total += x }               // copies of the elements
    for &x in numbers { total += *x }             // links to the elements

    mut nodes := new [Node(1), Node(2)]
    for &mut n in nodes { n.value = 10 }          // links that may write
    for n in nodes { total += n.value }           // takes the nodes out of the array
    io::println(f"{total}")
    0
}
```

```text
38
```

What stands before the variable decides how it gets an element:

| Written | The variable | Works for |
|---|---|---|
| `for x`, `for mut x` | is the element: a copy of it, or, for a move type, the element itself, taken out of the array | ranges, arrays; slices and links only with elements of a copy type |
| `for &x` | is a link to the element | arrays, slices and links to them |
| `for &mut x` | is a mutable link to the element | the same, if they may be changed |

`for x in &a` means the same as `for &x in a`, and `for x in &mut a` the same as `for &mut x in a`. A type may stand
before the name: `for u32 x in numbers`. Elements that are [tuples](../types/tuples.md) can be taken apart:
`for (name, age) in people`.

The expression after `in` is evaluated once, before the first iteration. A range includes its end only if it is
written `a..=b`.

**Loops that consume.** If the elements have a [move type](../types/index.md#copy-types-and-move-types), `for x in a`
uses up the array: every element moves into the variable, and `a` cannot be used afterwards. If such a loop is left
early, the remaining elements are destroyed. For elements of a [linear type](../ownership/lifecycle.md#destructors),
leaving early is therefore an error; take the elements out with `while some(x) = a.pop() { .. }` instead. No link into the
elements of a growable array may exist when the loop starts ([Address stability](../hbc/address-stability.md)): a link
variable that certainly leads to an element and is still used later is a compile error, and so is a link that is certainly
stored in an object then (`h.at = some(&mut items[0])`), used later or not. Any other link is found by a check before the
loop. If the elements may stay in the array, loop over links to them instead (`for item in &items`).

**Loops that link.** While a loop holds links to the elements, the array cannot be destroyed or grow. Growing it in
the body is a compile error or a panic (see [Address stability](../hbc/address-stability.md)):

```oof,error
u8 main() {
    mut [u32] a = [1, 2, 3]
    for &x in a {
        a.push(*x)         // error: `x` links into the array, which may have to move
        discard *x
    }
    0
}
```

**Changing what a loop runs over.** The expression after `in` says in which place the array is; the loop does not copy the
array. Since the expression is evaluated once, the body can give `i` in `for x in rows[i]` another value: the loop stays
with its row.

*The body may change what lies in that place*: the elements, the length, or the whole array (`numbers = new [..]` in
`for x in numbers`, `rows[1] = new [..]` in `for x in rows[1]`). The next iteration sees the change:

- `for x in a` over elements of a copy type reads the length once, before the first iteration. If the array is shorter
  when its next element is needed, the bounds check panics. Elements that were added are not visited.
- `for &x in a` and `for &mut x in a` compare with the current length in every iteration: they end early if the array has
  become shorter, and visit elements that were added.

If the expression is a slice, the loop keeps the slice it started with, also if the body stores another one in the
variable (`s = other` in `for x in s`).

*The body must not destroy the place itself.* If an index, an owner or a link that may change leads to the array, the loop
holds a link to the place until it ends. Removing or moving the row (`rows.clear()`), or replacing the object that the
array belongs to (`box = new Box(..)` in `for n in box.numbers`), is a compile error or a panic, as for any other link.
That is the difference to `numbers = new [..]`: the variable `numbers` stays, while the old object of `box` is destroyed.
The compiler does not always know which object an owner leads to, so replacing another owner of the same type can be
rejected too. If the array lies in an optional itself (`?T`), a body that may change the optional is always a compile error
(see [Payloads of optionals and enums](../hbc/address-stability.md#payloads-of-optionals-and-enums)):

```oof,panic
use std.io

struct Box([u32; 3] numbers)

u0 empty(&mut [Box] boxes) { boxes.clear() }

u8 main() {
    mut boxes := new [Box([1, 2, 3]), Box([4, 5, 6])]
    for n in boxes[1].numbers {
        io::println(f"{n}")
        empty(&mut boxes)       // panics: the loop runs over an element of `boxes`
    }
    0
}
```

The rule for payloads judges by type. So it also rejects a body that empties another optional of the same type, as in
`for n in (slots[0].box?!).numbers { slots[1].box = none }`. Copy the array first (`numbers := (slots[0].box?!).numbers`,
then `for n in numbers`), or change the optional after the loop.

### Iterators

A `for` loop works for every type that implements one of four [traits](../items/traits.md). They are known in every
module:

```oof,item
pub trait Iterator[T] { ?T mut.next() }          // the next value, `none` at the end
pub trait Iterable[T] { Iterator[T] .iter() }               // for `for x in &c`
pub trait IterableMut[T] { Iterator[T] mut.iter_mut() }     // for `for x in &mut c`
// for `for x in c`, consumes `c`
pub trait IntoIterator[T] { Iterator[T] into_iter(Self c) }
```

An `Iterator` produces the values one after another. The loop calls `next` until it gets `none`:

```oof
use std.io

struct Countdown(u32 n)

impl Iterator[u32] for Countdown {
    ?u32 mut.next() {
        if this.n == 0 { return none }
        this.n -= 1
        this.n + 1
    }
}

u8 main() {
    for i in Countdown(3) { io::print(f"{i} ") }
    io::println("")
    0
}
```

```text
3 2 1 
```

The other three traits belong to containers, which create an iterator for the loop:

| Loop | Uses | The variable is usually |
|---|---|---|
| `for x in &c`, `for &x in c` | `c.iter()` | a link to an element |
| `for x in &mut c`, `for &mut x in c` | `c.iter_mut()` | a mutable link to an element |
| `for x in c` | `into_iter(c)`; `c` is used up | an element |
| `for x in it` for an iterator `it` | `it`, which is used up | what `next` gives |
| `for x in &mut it` for an iterator `it` | `it`, which can be used further after the loop | what `next` gives |

The collections of [`std.collections`](../../../stdlib-reference/book/collections.html) implement them:

```oof
use std.io
use std.collections::{ Map }

u8 main() {
    mut Map[[char], u32] ages = [("ada", 36), ("alan", 41)]
    for (_, age) in &mut ages { *age += 1 }
    for (name, age) in &ages { io::println(f"{name}: {age}") }
    0
}
```

```text
ada: 37
alan: 42
```

The links that such an iterator gives out are ordinary links. If the body changes the container while they are in use,
the usual rules apply (see [Lifetime protection](../hbc/lifetime.md)).

### Collecting loops

If the body of a `for` loop has a value, the loop collects these values:

```oof
use std.io

u8 main() {
    squares := for i in 0..5 { i * i }                     // [i32; 5]
    // [i32]: only the values that exist
    evens := for i in 0..10 { if i % 2 == 0 { i } }
    io::println(f"{squares.len} {squares[4]}, {evens.len} {evens[4]}")
    0
}
```

```text
5 16, 5 8
```

**Leaving out elements.** An `if` without `else` gives an optional. The loop then keeps only the values that exist.
`continue` leaves out an element as well, and `break` ends the collection with the elements so far. If the context
expects optional elements, the `none`s are kept.

**Array or growable array.** The loop gives an array `[T; N]` if the compiler knows how often it runs, no element can be
left out, and the values are plain data: numbers, or copy types without links. In all other cases it gives a growable
array `[T]`. The number of iterations is known for a range between constants and for an array `[U; N]`. A bound that
names a variable or a const parameter is no constant, so `for i in 0..N { i }` gives a growable array in a function
with the const parameter `N`.

If the context names a type, that type counts:

```oof,error
u8 main() {
    [u32] a = for i in 0..3 { i }    // a growable array, although the count is known
    [?u32] b = for i in 0..4 { if i != 2 { i } }   // some(0), some(1), none, some(3)
    [u32; 4] c = for i in 0..3 { i }           // error: this loop runs 3 times
    (a.len + b.len + c.len) as u8
}
```

**Other collections.** The loop can fill any collection that can be created from an array (by an
[implicit constructor](../types/conversions.md#implicit-constructors)). The types of the elements can be left out:

```oof
use std.io
use std.collections::{ Map, Set }

u8 main() {
    Map names = for i in 0..10usize { (i, f"#{i}") }       // Map[usize, [char]]
    Set doubles = for i in 0..4 { if i > 1 { i * 2 } }     // Set[i32]
    io::println(f"{names.len()} {doubles.len()}")
    0
}
```

```text
10 2
```

**Nested loops** give nested arrays: `for i in 0..3 { for j in 0..2 { i * j } }` has the type `[[i32; 2]; 3]`.

A collected value must be used. If a loop should only do something, end its body with a statement that has no value.
`while` loops never collect.

## `break` and `continue`

```ebnf
break    = "break" [ expression ] ;
continue = "continue" ;
```

`break` ends the innermost loop; `break e` is possible only in a `loop`. `continue` goes on with the next iteration.
Both destroy the variables of the scopes that they leave.

oof has no names for loops. To leave several loops at once, put them into a function and use `return`:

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

```ebnf
return = "return" [ expression ] ;
```

`return e` ends the function with the value `e`, which must convert to the function's return type. `return` alone is
for functions that return `u0`. The local variables are destroyed after `e` has been evaluated, in the reverse order
of their declaration.

A `return` at the end of a function is not needed: the last expression of the body is its value (see
[Blocks](blocks.md#blocks)).

## `unreachable`

```ebnf
unreachable = "unreachable" [ "(" string-literal ")" ] ;
```

Sometimes you know that a place in the program is never reached, but the language demands code there. `unreachable`
says so, and the compiler tries to prove it:

```oof,static
i32 step_of(char c) {
    if c == '+' || c == '-' {
        return match c { '+' => 1, '-' => -1, _ => unreachable("only + and -") }
    }
    0
}
```

`unreachable` fits wherever a value of any type is expected. The reason is optional and must be a literal text.

- **If the compiler can prove it**, there is no code and no check. It uses what the tests before say about integer,
  `char` and `u1` variables when they are compared with constants. It does not use fields, elements of arrays or
  relations between two variables.
- **Otherwise it is a runtime check** (`N` in the [instrumentation report](../hbc/report.md)): if the program gets
  there, it panics with `reached unreachable code: <reason>`. [Static mode](../hbc/static-mode.md) and
  [`@nopanic`](../items/capabilities.md) reject it. To help the compiler, test the variable earlier in the function,
  or choose a type that has only the possible values.
- **If it is certainly reached** whenever the function runs, it is a compile error.

```oof,panic
u8 half(u8 n) {
    // checked: the caller could pass an odd number
    if n % 2 == 1 { unreachable("n is even") }
    n / 2
}

u8 main() { half(3) }
```

```text
panic: runtime check N0001 in half failed: reached unreachable code: n is even
```

For a place that *can* be reached, panic with a message instead: `oof "not done yet"!!` (see
[Aborting on errors](../errors.md#aborting-on-errors)). A function that never returns has the return type `never`.
