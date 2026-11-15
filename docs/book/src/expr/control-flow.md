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
diverging. An `if` without `else` has type `u0`; its block must have type `u0` or be diverging.

```oof
u32 max = if a > b { a } else { b }
u32 v   = if c { 1 } else { return 0 }
u32 w   = if c { 1 }           // error: if without else has type u0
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
A `for` loop has type `u0`; `break` inside it must not have an operand.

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
(private or `@explicit` destructor), every path through the body must move or consume it.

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

## `break` and `continue`

```text
break    = "break" [ expression ] ;
continue = "continue" ;
```

- `break` ends the innermost enclosing loop. An operand is allowed only if the
  target is a `loop`; it becomes the value of the loop.
- `continue` ends the current iteration of the innermost enclosing loop and continues with the next iteration (for `while`: by evaluating the condition again).
- Both are diverging expressions. Using them outside a loop or across a lambda boundary is a compile error.
- Leaving scopes by `break` or `continue` destroys the live variables of all scopes that are left, innermost first.

Labels must be unique among the enclosing loops of a function.

```oof
'outer: for i in 0..n {
    for j in 0..m {
        if grid[i][j] == target { break 'outer }
        if grid[i][j] == 0 { continue 'outer }
    }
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
