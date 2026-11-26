# Control flow

## Conditions

```text
if_expr   = "if" condition block { "else" "if" condition block } [ "else" block ] ;
condition = expression
          | pattern "=" expression ;
```

A condition is either an expression of type `bool` (no implicit conversion to `bool` exists) or a *pattern
condition* `p = e`. Because an assignment has type `u0` and can never be a condition, an `=` at the top level of a
condition always introduces a pattern condition.

The condition is evaluated; if it holds, the following block is executed, otherwise the next `else if` condition is
tried, and finally the `else` block, if any. Each block is its own scope.

A pattern condition holds if the value of `e` matches the refutable pattern `p`
(see [Pattern matching](match.md)). The bindings of `p` are in scope only in the block that follows. `e` is a place
context: it is inspected in place, and payloads are transferred only into the bindings, as for `match`.

```oof
if some(x) = cache.lookup(key) {
    use_value(x)
} else if n > 10 {
    log("miss")
}

if Shape::Circle(r) = s { area = 3.14 * r * r }
```

### `if` as an expression

An `if` with an `else` branch has a value: the value of the executed block. If the context expects a type `T`
(declaration with explicit type, argument, return value), each non-diverging branch must be implicitly convertible
to `T`. Otherwise the type of the `if` is that of the first non-diverging branch to which all other branches convert
(see [Unifying branches](../types/conversions.md#unifying-branches)). The `if` is diverging if all branches are
diverging.

An `if` without `else` whose block has type `u0` or is diverging has type `u0`. *Since 0.0.2*, an `if` without
`else` whose block has a value of another type `T` has the [optional](../types/optionals.md) type `?T`: its value is
`some` of the block's value if a condition holds, and `none` otherwise (in 0.0.1 this was an error). If the context
expects `?T`, the block is converted to `T`.

```oof
u32 max = if a > b { a } else { b }
u32 v   = if c { 1 } else { return 0 }
?u32 w  = if c { 1 }                       // some(1) or none
x := if n == 1 { 'a' } else if n == 2 { 'b' }   // ?char
u32 y   = if c { 1 }           // error: mismatched types: expected `u32`, found `?u32`
```

## Loops

```text
loop_expr  = "loop" block ;
while_expr = "while" condition block ;
for_expr   = "for" [ "mut" ] [ type ] identifier "in" expression block ;
```

Loops have no labels (see [Keywords](../lexical/keywords.md#no-labels)).

The body of each loop is a block; each iteration executes it in a fresh scope, whose variables are destroyed at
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
```

A `while` loop has type `u0`. `break` inside it must not have an operand.

### `for`

`for x in e { body }` executes the body once for each element produced by the *iterand* `e`. `e` is evaluated
once, before the first iteration. The loop variable `x` is a new variable in the scope of each iteration; it is
immutable unless written `for mut x`. An optional type annotation `for T x in e` must equal the element type.
A `for` loop whose body has type `u0` (or is diverging) has type `u0`; a `for` loop whose body has a value collects
the values (see [Collecting loops](#collecting-loops)). `break` inside a `for` loop must not have an operand.

The iterand must be one of the following:

| Iterand `e` | Element type | Meaning |
|---|---|---|
| `a..b`, `a..=b` | the integer type or `char` of the bounds | each value of the range in increasing order |
| array `[T; N]` (value or place) | `T` | *consuming*: each element is transferred into `x` |
| growable array `[T]` (value or place) | `T` | *consuming*: each element is moved into `x`; the buffer is freed afterwards |
| `&a`, `&mut a` with `a` an array or growable array | `&T`, `&mut T` | links to each element |
| slice `[]T`, `[]mut T` | `&T`, `&mut T` | links to each element |

Elements are visited in increasing index order. The bounds of a range and the length of a slice are determined once,
when the iterand is evaluated.

**Consuming loops.** If the iterand is a place, it is moved-out after the loop (for copy element types, it is
copied and stays usable). If the loop is left early by `break`, `return` or a thrown error, the elements that have
not been visited yet are destroyed, in increasing index order. As with every variable, the loop variable is
destroyed at the end of its iteration unless it was moved away; where its type cannot be destroyed implicitly
(a linear type, see [Destructors](../ownership/lifecycle.md#destructors)), every path through the body must move or
consume it.

**Linking loops.** Iterating over `&a` or `&mut a` creates a slice link to `a` that exists for the duration of the
loop. Like every link, it prevents `a` from being destroyed or relocated in the meantime: growing a growable array
inside a loop over it is rejected statically or panics at run time
(see [Address stability](../hbc/address-stability.md)). It does not prevent accesses to `a` through other names;
each access through `x` is an ordinary access (see [Links and views](../hbc/links-views.md)).

```oof
[u32; 4] a = [1, 2, 3, 4]
for i in 0..a.len { total += a[i] }
for x in &a { total += *x }

mut [*Node] nodes = collect()
for &mut *Node n in &mut nodes { n.value = 0 }
for n in nodes { consume(n) }        // nodes is moved-out afterwards
```

### Collecting loops

*Since 0.0.2.* A `for` loop whose body has a value of a type `T` other than `u0` (and is not diverging) is an
expression: it evaluates to the collection of the values of its iterations, in iteration order. (In 0.0.1 such a
body was an error, so no loop changed its meaning.) `while` and `loop` never collect; a `loop` has the value of its
`break`.

```oof
squares := for i in 0..5 { i * i }                 // [i32; 5]: [0, 1, 4, 9, 16]
evens   := for i in 0..10 { if i % 2 == 0 { i } }  // [i32]: [0, 2, 4, 6, 8]
names   := for p in &people { p.name }             // [[]char] for a growable array `people`
```

**Array or growable array.** The loop yields an array `[T; N]` if it runs a number of times `N > 0` that is known at
compile time and it cannot skip an element; otherwise it yields a growable array `[T]`. The number of iterations is
known if the iterand is a range whose bounds are integer [constant expressions](../items/globals.md#constant-expressions) (literals,
constant globals and operators on them; a bound that names a local variable is never constant), or an array
`[U; N]` (by value or by link). A loop can skip elements if it is the target of a `continue` or `break`, or if its
values are filtered (below).

If the context expects a type (a declaration with explicit type, an argument, a return value), the expected type
decides: `[T]` makes the loop collect into a growable array even if the count is known; `[T; N]` requires a known
count equal to `N` (a compile error otherwise). The values are converted to the expected element type.

```oof
[u32] v = for i in 0..3 { i }              // growable array, although the count is known
[u32; 4] a = for i in 0..3 { i }           // error: this loop runs 3 times
[u32; 3] b = for i in 0..n { i }           // error: the count is not known at compile time
```

**Array elements.** A loop collects into an array only *plain copy* values: copy types that hold no links or slices
(numbers, `bool`, `char`, structs and enums of such values, arrays of them). The array is built in place, without
any runtime check. Values of move types (structs and enums without `copy`, owners, growable arrays) and values holding links are collected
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

Nested collecting loops build nested collections: `for i in 0..3 { for j in 0..2 { i * j } }` has type
`[[i32; 2]; 3]`. A collecting loop whose value is not used is an error (an unused value); end the body with a
statement of type `u0` to use the loop as a statement.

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
