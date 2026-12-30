# Expressions and statements

Function bodies consist of *statements* and *expressions*. Expressions compute values (possibly of type `u0`) and
may have effects; statements are executed only for their effects and introduce names. Every construct that has a
block — blocks, `if`, `match`, `loop`, `while`, `for`, `unsafe { }`, `lock` and `context` — is an expression.
These are called *block-like expressions*.

```text
expression     = assign_expr ;                         // see Operators for the precedence levels
primary_expr   = literal
               | "none" | "some" "(" expression ")"
               | path_expr                             // variable, function, enum variant, type (constructor)
               | "this"
               | "(" expression ")"
               | list_literal
               | "typeof" "(" expression ")" | "sizeof" "(" type ")"
               | lambda                                // Lambdas
               | oof_expr                              // Error handling
               | block_like
               | jump_expr ;
block_like     = block                                 // Blocks and declarations
               | unsafe_block                          // Unsafe code and FFI
               | if_expr | loop_expr | while_expr | for_expr   // Control flow
               | match_expr                            // Pattern matching
               | lock_block                            // Links and views, Concurrency
               | context_block ;                       // Concurrency
jump_expr      = "return" [ expression ]
               | "break" [ expression ]
               | "continue" ;
path_expr      = path ;                                // type arguments are a postfix: max[u32]
list_literal   = "[" [ expression { "," expression } [ "," ] ] "]"
               | "[" expression ";" const_expr "]" ;
```

The individual forms are described in the following sections:
[blocks and declarations](blocks.md), [operators](operators.md), [control flow](control-flow.md),
[pattern matching](match.md), [calls and methods](calls.md) and [lambdas](lambdas.md).
`oof::E` (throwing an error), postfix `!` and `catch` are described in [Error handling](../errors.md), `lock`
blocks in [Links and views](../hbc/links-views.md#held-views) and [Concurrency](../concurrency.md#lock-blocks),
spawning (`thread::spawn`) in [Concurrency](../concurrency.md#spawning-threads).

A path expression of a single name denotes a local variable if one of that name is visible; otherwise an item in
scope or a variant of the enum expected at that place, written without its enum (*since 0.0.6*, see
[Variants without their enum](../items/enums.md#variants-without-their-enum)); a name that could be both is
ambiguous. In `Result[u32, u8] r = OK(5)`, `OK` is `Result::OK`.

## Places and values

Every expression is either a *place expression* or a *value expression*.

A place expression denotes a storage location. The place expressions are:

- a path naming a local variable, a parameter or a global variable,
- `*e` (dereference), where `e` is an owner, a link or a raw pointer,
- `e.f` (field access), where `e` is a place, or `e` is an owner or a link (the field is then a place in the target),
- `e[i]` (indexing) of an array, slice or growable array,
- `e?!` where `e` is a place of optional type (the payload; see [Optionals](../types/optionals.md)),
- a place expression in parentheses.

All other expressions are value expressions.

A place expression may be used in a *place context* or in a *value context*. The place contexts are

- the left operand of an assignment or compound assignment,
- the operand of `&` and `&mut`,
- the receiver of a method call (it is linked to automatically, see [Calls](calls.md)),
- the scrutinee of `match` and of a pattern condition `if p = e` / `while p = e`,
- the operand of `.`, `[ ]` and `?!` when these themselves are used as places.

In a value context, a place expression *transfers* the value out of the place: the value is copied if its type is a
copy type and moved otherwise (see [Copy, move and clone](../ownership/copy-move.md)).

When a value expression appears in a place context, the value is stored in a fresh *temporary* place.
Temporaries are destroyed at the end of the enclosing statement, in the reverse order of their creation,
with one exception: if the operand of `&` or `&mut` that is the initializer of a declaration is a value
expression, its temporary lives as long as the declared variable.

```oof
&Point r = &Point(1, 2)          // the temporary lives as long as r
u32 n = Point(3, 4).len()        // receiver temporary destroyed at the end of the statement
```

### Mutable places

Assigning to a place, writing to it through a compound assignment, linking it with `&mut` and calling a `mut`
method on it require a *mutable place*:

- a variable or parameter declared `mut`,
- a field `e.f` or element `e[i]` where `e` is a mutable place,
- `*e`, or a field or element reached through `e`, where `e` has type `#mut T`, or `e` is a link `&mut T` or an owner
  `*mut T` that is not frozen (directly or by automatic dereferencing; *since 0.0.6*). A place is *frozen* if it is
  reached through a read-only owner `*T` or an immutable link `&T` or slice `[]T`, also behind further `&mut` links;
  everything reached from a frozen place is read-only (see [Frozen values](../types/indirection.md#frozen-values)).

The elements of a growable array `[T]` are mutable if the growable array is a mutable place.
Whether the variable holding a link or owner is mutable is independent of whether its target is mutable:

```oof
mut &Point r = &a       // r can be redirected
r.x = 1                 // error: r.x is not a mutable place
*mut Point p = new Point(1, 2)
p.x = 1                 // ok: the target of a `*mut Point` is mutable, although `p` cannot be reassigned
```

## Evaluation order

Evaluation is strictly left to right. In particular:

- the operands of a binary operator are evaluated left before right,
- in a call, the callee (and for a method call the receiver) is evaluated first, then the arguments in the order
  in which they are *written* (also with named arguments),
- the elements of a list literal are evaluated from first to last,
- in `e[i]`, `e` is evaluated before `i`, unless `e` is a place (see below),
- a place used in a value context is read at the moment the operand is evaluated, not later.

There are two exceptions:

- `&&`, `||` and `else` do not evaluate their right operand if the left one determines the result;
- in an assignment `p = e` or a compound assignment `p op= e`, the right-hand side `e` is evaluated completely
  *before* any part of the destination place `p` is evaluated or accessed (see [Assignment](operators.md#assignment)).

```oof
mut u32 a = 1
b := a + bump(&mut a)      // a is read (1) before bump runs
```

The value of an operand is fixed before the next operand is evaluated. A later operand that changes the variable does not
change it:

```oof
use std.io

u32 bump(&mut u32 x) { *x += 1; *x }

u8 main() {
    mut a := 1u32
    io::println(f"{a * 10 + bump(&mut a)}")      // 1 * 10 + 2
    io::println(f"{a} {bump(&mut a)} {a}")
    0
}
```

```text
12
2 3 3
```

Four things are no values yet when the next operand is evaluated:

- A link: `f(&a, bump(&mut a))` gives `f` a link to `a`, which has changed by the time `f` reads it.
- The left side of `a == b` or `a < b` if its type implements `Eq` or `Ord`, by hand or with `@impl`: the comparison is
  a call with links to both sides, so it reads `a` after `b` has been evaluated.
- The array in `xs[i]`: it is read after `i`. If `i` is a call that replaces `xs`, the element comes from the new array.
- The array of a built-in method such as `xs.push(v)`: it is found after `v`. The same goes for the array of a slice
  `xs[i..j]`, which is found after `i` and `j`, and for the targets of a `lock` block: if a later target calls a function, the
  earlier ones are found after this call.

This holds for the whole way to an element or a field. In `grid[f()].cells[g()]`, first `f()` runs, then `g()`. Only
then does the program look up `grid`, check the first index, look up `cells` and check the second index. None of your
code runs between these steps. So if `g()` empties `grid`, the program stops with a panic at the first index. In the same
way, `(o?!).items.push(take(&mut o))` stops with `unwrapped none` if `take` has emptied `o`. An assignment looks up its
target in this way after it has evaluated the right side.

`replace` and `swap` get links, and a link is a value like any other argument: `replace(&mut xs[0], f())` first makes the
link to `xs[0]`, then calls `f()`. If `f()` moves or destroys the elements of `xs`, that is a compile error, or a panic
where the compiler cannot see it.

Two statements are easier to read than one expression that changes and reads the same variable.

Every read of or write to a place is a separate, instantaneous access. A link held across a call does not reserve
access to its target; the target may be changed by the callee between two accesses. The rules for accesses are
described in [Links and views](../hbc/links-views.md).

## Statements

```text
statement     = declaration                  // Blocks and declarations
              | unpacking                    // Blocks and declarations
              | expression ;
```

Statements are terminated by `;` or by a line break (`terminator = ";" | line break`), as described in
[Statement termination](blocks.md#statement-termination). Items (functions, structs, ...) cannot be declared inside a
block.

An *expression statement* evaluates its expression. Its value

- is the value of the enclosing block if it is the block's last statement and not terminated by `;`;
- is discarded if the statement is terminated by `;`. Discarding a value whose type is not `u0` is a compile error
  (diverging expressions are fine), unless the expression is a call to a function marked `@implicit_discardable`.
  To evaluate an expression and destroy its value explicitly, write `discard e`;
- otherwise (a statement in the middle of a block without `;`) must be of type `u0` or diverging; any other value
  is an *unused value* and a compile error.

```oof
compute(1, 2)            // error: the u32 result is unused
compute(1, 2);           // error: the u32 result is discarded implicitly
discard compute(1, 2)    // ok
```

## Diverging expressions

An expression is *diverging* if its evaluation never completes normally: `return`, `break`, `continue`,
`oof::E` (throw), a `loop` without a `break` that targets it, a call to a function whose return type is `u0` and
that is known to never return (the panic functions of the standard library), and a block whose evaluation
necessarily reaches a diverging expression. A diverging expression can be used where a value of any type is
expected:

```oof
u32 n = opt else return 0
u32 m = if c { 1 } else { return 0 }
```

## Jump expressions

`return`, `break` and `continue` are diverging expressions. Their operand, if any, extends as far to the right as
possible: `return a + b` returns `a + b`. They are described in [Control flow](control-flow.md).
