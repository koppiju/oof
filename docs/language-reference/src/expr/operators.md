# Operators

## Precedence and associativity

Operators are listed from the highest precedence (binding most tightly) to the lowest.

| Level | Operators | Kind | Associativity |
|---|---|---|---|
| 1 | `::` | path separator | — |
| 2 | `f(..)`  `e[i]`  `e.f`  `e.m(..)`  `e->f(..)`  `e?.f`  `e?.m(..)`  `e?->f(..)`  `e!`  `e!!`  `e?!` | postfix | left to right |
| 3 | `-`  `!`  `~`  `&`  `&mut`  `*`  `new`  `discard` | prefix | right to left |
| 4 | `as` | conversion (after the right operand of `else` or `catch`: level 15, see [`as`](#as)) | left to right |
| 5 | `*`  `/`  `%`  `*%` | multiplicative | left to right |
| 6 | `+`  `-`  `+%`  `-%`  `+\|`  `-\|` | additive | left to right |
| 7 | `<<`  `>>` | shift | left to right |
| 8 | `&` | bitwise and | left to right |
| 9 | `^` | bitwise xor | left to right |
| 10 | `\|` | bitwise or | left to right |
| 11 | `<`  `<=`  `>`  `>=`  `in`  `!in` | ordering, membership | non-associative |
| 12 | `==`  `!=` | equality | non-associative |
| 13 | `&&` | logical and | left to right |
| 14 | `\|\|` | logical or | left to right |
| 15 | `else`  `catch` | optional fallback, error handler | left to right |
| 16 | `..`  `..=` | range | non-associative |
| 17 | `=`  `+=`  `-=`  `*=`  `/=`  `%=`  `&=`  `\|=`  `^=`  `<<=`  `>>=`  `+%=`  `-%=`  `*%=`  `+\|=`  `-\|=` | assignment | non-associative |

Jump expressions (`return`, `break`, `continue`) take an operand that extends as far to the right as possible, and
so does the prefix form `unsafe e` (*since 0.0.7*): `unsafe *p = v` is `unsafe { *p = v }`.

`catch` and `else` share a level and associate to the left (*since 0.0.9-preview*, D241; before, `catch` was a
postfix operator and `else` associated to the right): each removes one layer of the type of the expression to its
left, so they are written in the order of the layers, outside in. See [`else`](#else).

*Non-associative* means that two operators of the same level cannot be chained without parentheses:
`a < b < c` and `a == b == c` are compile errors; `(a < b) == c` and `a < b == c` (different levels) are allowed.

```text
assign_expr  = range_expr [ assign_op assign_expr ] ;      // non-associative, see below
range_expr   = [ coalesce ] ( ".." | "..=" ) [ coalesce ] | coalesce ;
coalesce     = or_expr { "else" or_expr | "catch" handler } ; // `as` after a right operand: see `as`
handler      = identifier block | block { postfix_op } | or_expr ;  // `catch e { }`, `catch { }`, `catch v`
or_expr      = and_expr { "||" and_expr } ;
and_expr     = eq_expr { "&&" eq_expr } ;
eq_expr      = ord_expr [ ( "==" | "!=" ) ord_expr ] ;
ord_expr     = bitor [ ( "<" | "<=" | ">" | ">=" ) bitor | ( "in" | "!" "in" ) in_operand ] ;
in_operand   = bitor | [ bitor ] ( ".." | "..=" ) [ bitor ] ;   // a range is the operand of `in`
bitor        = bitxor { "|" bitxor } ;
bitxor       = bitand { "^" bitand } ;
bitand       = shift { "&" shift } ;
shift        = additive { ( "<<" | ">>" ) additive } ;
additive     = mult { ( "+" | "-" | "+%" | "-%" | "+|" | "-|" ) mult } ;
mult         = cast { ( "*" | "/" | "%" | "*%" ) cast } ;
cast         = prefix { "as" type } ;
prefix       = ( "-" | "!" | "~" | "&" [ "mut" ] | "*" | "new" ) prefix
             | "discard" coalesce                         // covers the binary operators down to `else`, `catch`
             | "unsafe" expression                        // covers the whole following expression
             | "new" "[" type "]"                         // empty growable array, see below
             | postfix ;
postfix      = primary_expr { postfix_op } ;
postfix_op   = call_args | "[" expression "]" | ( "." | "?." ) identifier [ "::" type_args ] [ call_args ]
             | ( "->" | "?->" ) identifier call_args | "!" | "!!" | "?!" ;
call_args    = "(" [ argument { "," argument } [ "," ] ] ")" ;
argument     = [ identifier ":" ] expression ;
assign_op    = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
               | "+%=" | "-%=" | "*%=" | "+|=" | "-|=" ;
```

The operand of `unsafe` is never a block: `unsafe {` starts an [unsafe block](../unsafe.md#unsafe-contexts).
The tokens `&&` and `!!` in prefix position stand for two operators: `&&e` is `&(&e)`, `&&mut e` is `&(&mut e)`
and `!!e` is `!(!e)`. A method name may be followed by explicit type arguments (`v.map[u32](f)`); brackets after a
method name that are not followed by call arguments index the field of that name instead (see
[Type arguments](../types/generics.md#type-arguments)).

Assignment is non-associative: `a = b = c` is a syntax error (assignments have type `u0`, so chaining them would
never be useful).

There are no increment and decrement operators; write `x += 1`.

## Operand types and implicit conversions

For the binary arithmetic, bitwise, comparison and equality operators (levels 5–12, except shifts), both operands
must have the same type. If they do not, and one operand is implicitly convertible to the type of the other, it is
converted (see [Conversions](../types/conversions.md)); an untyped literal takes the type of the other operand.
If both operands are untyped literals, they take their default type. Otherwise the expression is ill-typed.

```oof
u8 a = 1;  u32 b = 2
u32 c = a + b        // a is widened to u32
i32 d = -1
e := b + d           // error: neither u32 nor i32 converts to the other
```

Links are not dereferenced automatically by operators: write `*r + 1`, not `r + 1`.

## Postfix operators

- **Call** `f(args)`, **method call** `e.m(args)`, **move call** `e->f(args)` (*since 0.0.6*): see
  [Calls and methods](calls.md).
- **Index** `e[i]`: `e` is an array `[T; N]`, a slice `[]T`/`[]mut T` or a growable array `[T]`, or an
  owner or link to one of these (dereferenced automatically). `i` has type `usize` (untyped literals and narrower
  unsigned types convert). The result is a place of type `T`; see [Arrays and slices](../types/arrays.md) for the
  bounds check. If `i` is a range `a..b`, `a..=b`, `a..`, `..b` or `..`, `e[i]` is a *slice* of the sub-sequence
  (type `[]T`, or `[]mut T` where a mutable slice is expected and `e` is a mutable place); see
  [Slices](../types/arrays.md#slices). Ranges out of bounds or with `a > b` panic. On a raw pointer `p`, `p[i]` is
  the address `p + i` (*since 0.0.7*, see [Arithmetic operators](#arithmetic-operators)).
- **Field access** `e.f`: `e` is a struct value or place, or an owner or link to one (dereferenced automatically,
  any number of times). Raw pointers are *not* dereferenced automatically. The field must be visible. The
  pseudo-field `len` of arrays, slices and growable arrays yields the number of elements (`usize`) and is not a place.
- **Error forward** `e!` and **error catch** `e catch { }`: see [Error handling](../errors.md).
- **Unwrap** `e?!` (*since 0.0.2*; 0.0.1 wrote `e!!`): `e` has an optional type `?T`; `e?!` is its payload of type
  `T`, and the program panics if `e` is `none`. If `e` is a place, `e?!` is a place (the payload). Transferring out
  of it moves the payload and leaves `e` as `none` (for move types).
- **Abort on error** `call!!`: panics if the fallible call fails (see [Error handling](../errors.md)). `!!` applies
  to calls of fallible functions only; if the call's value is optional, `f()!!?!` also unwraps it.

## Prefix operators

| Operator | Operand | Result | Meaning |
|---|---|---|---|
| `-e` | signed integer, float | same | negation; panics on `MIN` of a signed type |
| `!e` | `u1` | `u1` | logical not |
| `~e` | integer | same | bitwise complement |
| `&e` | place of type `T` | `&T` | link to the place |
| `&mut e` | mutable place of type `T` | `&mut T` | mutable link to the place |
| `*e` | `*T`, `*mut T`, `&T`, `&mut T`, `#T`, `#mut T` | place of type `T` | dereference |
| `new e` | value of type `T` | `*mut T` | heap allocation (*since 0.0.7*; converts to `*T` where expected) |
| `unsafe e` | any | same as `e` | evaluates `e` in an unsafe context (`e` extends to the end of the expression) |
| `discard e` | any | `u0` | evaluates `e` and destroys its value |

- Unary `-` applied to an untyped integer literal produces a negative untyped literal: `i8 x = -128` is valid.
  Applied to an unsigned type it is a compile error.
- `&e` and `&mut e`: if `e` is a value expression, a temporary is created (see [Places and values](index.md#places-and-values)).
  A link must not point into the inline payload of an optional or of an enum variant
  (see [Optionals](../types/optionals.md#restrictions)).
  What creating and holding a link means for memory safety is described in [Links and views](../hbc/links-views.md).
- `*e` on a raw pointer requires an unsafe context ([Unsafe code](../unsafe.md)). Moving a value out of `*e`
  is allowed only if `e` is an owner held in a place the compiler tracks; the owner is consumed and its allocation
  freed. Moving out of the target of a link is an error (use `replace`); for fields of a target see
  [Copy, move and clone](../ownership/copy-move.md).
- `new e` evaluates `e`, allocates heap storage for a `T`, moves the value into it and returns the unique owner.
  In `new T(args)` the compiler constructs the object in place. Two forms are special:
  `new [T]`, where `T` is a type, creates an empty growable array of type `[T]`, and `new` applied directly to a
  list literal (`new [a, b, c]`, `new [e; n]`) creates a growable array `[T]` holding the elements; in
  `new [e; n]`, `n` may be any `usize` expression. To allocate a fixed-size array use parentheses: `new ([0u8; 64])`
  has type `*mut [u8; 64]`. `new [X]` is read as an empty growable array if `X` is clearly a type: a primitive type
  name, `Self`, a name starting with an upper-case letter, a type with type arguments or a function type, possibly
  under `*`, `&`, `?`, `#` or an array type. Otherwise it is a one-element list: `new [Point]` and `new [*u8]` are
  empty, `new [x]` and `new [*p]` hold one element. Allocation failure panics.
- `unsafe e`: the operand extends as far to the right as possible, assignments included (*since 0.0.7*; until
  0.0.6 it was a prefix operand of level 3): `unsafe f() + g()` puts both calls in the unsafe context, and
  `unsafe *p = v` is `unsafe { *p = v }`. To limit the context, use parentheses or a block:
  `(unsafe f()) + g()`.
- `discard e` evaluates `e` and destroys the result immediately (if it is a place of a move type, the place is
  moved-out afterwards).

Because postfix operators bind more tightly than prefix operators, `&a.b[i]` is `&(a.b[i])`, `*p.x` is `*(p.x)`
and `new Point(1, 2).x` is `new (Point(1, 2).x)`. Prefix operators in turn bind more tightly than `catch` and
`else`: `*s.get(i) catch v` handles `*s.get(i)`, so the handled call is written in parentheses,
`*(s.get(i) catch v)` (the error at the unhandled call says so). `discard` is the exception: its operand extends
over the binary operators down to `else` and `catch`, so `discard f() catch e { log(e) }` discards the handled
value.

## `as`

`e as T` converts `e` to type `T`. The permitted conversions and their semantics are listed in
[Conversions](../types/conversions.md#explicit-conversions). `as` binds more tightly than all binary operators:
`a + b as u64` is `a + (b as u64)`.

An `as` that directly follows the right operand of [`else`](#else) or `catch` converts the whole expression before
it (*since 0.0.9*; `catch v` *since 0.0.9-preview*): `a else b as T` is `(a else b) as T`, `f() catch 0 as u64` is
`(f() catch 0) as u64`, also at the end of a chain (`a else b else c as T` is `((a else b) else c) as T`) and with
several conversions (`a else b as T as U` is `((a else b) as T) as U`). The fallback `b` normally has the payload
type of `a` already, so a conversion of the fallback alone is almost never meant; it is written with parentheses,
`a else (b as T)`. An `as` inside arithmetic keeps its binding, also in the right operand of `else`:
`a else x as f64 / y` is `a else ((x as f64) / y)`, and `a else b + c as T` is `a else (b + (c as T))`.

The block of `catch { .. }` closes the expression like a parenthesis, so a conversion after it converts the handled
result: `f() catch { 0 } as u64` is `(f() catch { 0 }) as u64`. The postfix operators bind more tightly than `as`:
`g()! as u64` converts the result of `g()!` (likewise after `!!` and `?!`). The prefix `unsafe` covers the whole
following expression, the conversion included:

```oof
#mut T p = unsafe grow(q, n) else { oof::OutOfMemory!! } as #mut T     // grow: unsafe ?#mut u8 grow(..)
// = unsafe ((grow(q, n) else { oof::OutOfMemory!! }) as #mut T)
```

## Arithmetic operators

`+`, `-`, `*`, `/`, `%` are defined for integer and floating point types.

- Integer arithmetic is checked: a result that is not representable in the operand type panics
  (see [Primitive types](../types/primitive.md#integer-arithmetic)).
- Integer `/` rounds toward zero. `%` is the remainder of that division; its sign is the sign of the left operand
  (`-7 % 2 == -1`). Division and remainder by zero panic, and so do `MIN / -1` and `MIN % -1` for signed types.
- On floating point types the operators follow IEEE 754; `%` is the remainder with the sign of the left operand
  (C's `fmod`).
- Raw pointers support `p + n` and `p - n` with `n` of type `usize` or `isize`; the address is moved by
  `n * sizeof(T)` bytes, wrapping around on overflow. This is allowed in safe code; dereferencing the result requires
  an unsafe context. `p - q` for two raw pointers of the same type yields the distance in elements as `isize`.
- Indexing a raw pointer, `p[i]`, is the same as `p + i` (*since 0.0.7*): a raw pointer of the same type, not the
  element. It reads nothing, so it is safe and has no bounds check (a raw pointer has no length); the element is
  accessed by dereferencing: `unsafe { *p[i] = v }`, `x := unsafe *p[i]`.

### Wrapping and saturating arithmetic

*Since 0.0.8 (D168).* Five operators do integer arithmetic that never panics:

| Operator | Result | Same as |
|---|---|---|
| `a +% b`, `a -% b`, `a *% b` | the result modulo 2^width (wrapping) | `cix.arith::add_wrap`, `sub_wrap`, `mul_wrap` |
| `a +\| b`, `a -\| b` | the result clamped to the range of the type (saturating) | `cix.arith::add_sat`, `sub_sat` |

```oof
255u8 +% 1        // 0
0u8 -% 1          // 255
127i8 +| 1        // 127
-100i8 +| -100    // -128
hash = (hash ^ b as u64) *% 0x100000001b3     // FNV-1a: wrapping is the intended arithmetic
```

The operands are integers of one type, converted like those of `+`; the result has that type. Each operator has a
compound assignment form (`h *%= 31`). They need no runtime check and add nothing to the instrumentation report,
so they suit code that must be static, such as hashes, checksums and random number generators.

## Shift operators

`a << n` and `a >> n` shift an integer `a`. `n` may have any integer type; the result has the type of `a`.
If `n` is negative or not smaller than the bit width of `a`, the program panics (a constant such `n` is a compile
error, *since 0.0.12, preview*). Bits shifted out are discarded;
`<<` does not check for overflow. `>>` is a logical shift for unsigned and an arithmetic shift for signed types.

## Bitwise operators

`&`, `^`, `|` are defined for integer types (bitwise) and for `u1` (logical, both operands are always evaluated).

## Comparison operators

`<`, `<=`, `>`, `>=` are defined for integer types, floating point types, `char`, raw pointers (address order),
sequences whose elements support them (below) and for types implementing the `Ord` trait. `==` and `!=` are defined
for all primitive types except `u0`, enums without payloads, raw pointers, function pointers and links (address
equality), sequences whose elements support `==`, optionals whose payload type supports `==` (`none == none`; *since
0.0.8* also an optional of a copy type whose payload implements `Eq`, such as a type declared `@impl(Eq)`; *since
0.0.16* every optional whose payload implements `Eq`, through `Eq::eq` of `?T`), and
types implementing the `Eq` trait. The result is `u1`. Any optional, whatever its payload
type, can be compared with `none`: `e == none` (`e != none`) tests whether `e` is empty; it inspects `e` in place
and does not move it.
Floating point comparisons follow IEEE 754 (`NaN != NaN`).

For a struct or enum type or a type parameter, the operators call the functions of the
[comparison traits](../items/traits.md#comparison-traits): `a == b` is `Eq::eq(&a, &b)`, `a != b` is
`Eq::ne(&a, &b)`, `a < b` is `Ord::lt(&a, &b)`, and likewise `<=` (`le`), `>` (`gt`) and `>=` (`ge`). The operands
are linked, not moved; an operand that is not a place is stored in a temporary.

**Sequences** (*since 0.0.8*, D167): arrays `[T; N]`, growable arrays `[T]`, slices `[]T` and string literals are
compared element by element. `a == b` holds if both have the same length and equal elements; `a < b` compares
lexicographically (the first differing element decides, and a prefix comes before the longer sequence). The
elements must have one type and support the operator (built in, or through `Eq`/`Ord`). *Since 0.0.16* the
sequence types implement the traits `Eq` and `Ord` exactly where these operators are defined, with the same results,
so generic code bounded by `T: Eq` or `T: Ord` accepts text. The operands are linked,
not moved or copied, and may be different kinds of sequences:

```oof
[]char cmd = "list"
u1 a = cmd == "list"               // true: the same bytes
u1 b = [1, 2, 3] < [1, 3]          // true: 2 < 3 decides
mut [char] name = "ab"            // a new growable array (since 0.0.14)
u1 c = name == "ab" && name[..1] < name[1..]    // true
```

**Links** `&T`, `&mut T` (*since 0.0.8*, D167) are compared by identity with `==` and `!=`: `&a == &b` holds if both
point to the same place, whatever the targets hold; links have no order. Compare their targets with `*a == *b`. A
string literal is a link to an array, but it is compared as text: `s == "abc"` compares the bytes. Owners are not
compared with `==`; compare their targets with `*a == *b`, or their identities with `&*a == &*b`.

## Membership

*Since 0.0.7.* `x in c` is a `u1`: whether `c` contains an element equal to `x`; `x !in c` is `!(x in c)`. `in`
binds like the ordering operators, and a range written after it is its operand, so `x in 0..10 && y in a` needs no
parentheses.

| `c` | `x in c` |
|---|---|
| a range `lo..hi`, `lo..=hi`, `lo..`, `..hi`, `..=hi` | `x >= lo && x < hi` (`<= hi` for `..=`), with `x` evaluated once |
| an array, a growable array or a slice (or an owner or link to one) | a linear scan for an element `== x` |
| a [`Range[T]` value](#range-values) (*since 0.0.16*) | `r.contains(&x)`: the same test, with the end included if `r.inclusive` |
| any other type | `c.contains(&x)`: the type declares a method `u1 .contains(&T x)` |

`x` is compared by link: it is neither moved nor copied, so `p in points` works for a move type `Point`. Its type
must match the elements (or the bounds) as for `==`: `5u32 in a` with `a: [i32; 4]` is a type error. Elements are
compared with `==`, so their type must support it (built in or `Eq`); range bounds are compared with `<`/`>=`
(built in or `Ord`). A type answers `in` by declaring `contains`, which lets a set or a bit mask do better than a
scan:

```oof
@copy
struct Bits(u64 mask)

impl Bits {
    u1 .contains(&u32 n) { *n < 64 && (this.mask >> *n as u64) & 1 == 1 }
}

u1 small = 3u32 in Bits(0b1010)          // true
u1 vowel = c in ['a', 'e', 'i', 'o', 'u']
u1 digit = c in '0'..='9'
```

In the header of a `for` loop the first `in` after the loop variable is the loop's: `for v in x in a` is an error
with a fix that writes `for v in (x in a)`.

> **Planned:** a standard trait `Contains[T]` for the method, once traits can have type parameters in impls.

## Logical operators

`a && b` and `a || b` take and produce `u1`. The right operand is evaluated only if the left operand does not
determine the result (`false` for `&&`, `true` for `||`).

## `else`

`a else b` (*since 0.0.9*, D222; before, `a ?? b`): `a` has type `?T`. If `a` is `some(v)`, the result is `v` and
`b` is not evaluated; otherwise the result is `b`. `b` must have type `T` (the result has type `T`) or `?T` (the
result has type `?T`), or be diverging; it may be any expression, a block included (`a else { log(); 0 }`).
If `a` is a place of a move type and is `some`, its payload is moved out and `a` becomes `none`.

```oof
u32 port = parse_port(s) else 8080
*Node n = list.head else return
?u32 x = a else b else none               // (a else b) else none
u64 n = parse_port(s) else 8080 as u64    // (parse_port(s) else 8080) as u64, see `as`
u32 k = lookup(key) else {
    io::println("missing")
    0
}
```

### Chains of `else` and `catch`

`else` and `catch` (see [Error handling](../errors.md#catch)) share one precedence level and associate to the left
(*since 0.0.9-preview*, D241). Each removes exactly one layer of the type of its left operand: `else` an optional
`?T`, `catch` a result `Result[T, E]` (or a fallible call). A value that is either optional or can fail in two
layers is therefore handled by writing the operators in the order of the layers, outside in:

```oof
Result[?u32, ParseErr] r = lookup(key)    // can fail; the value may be missing
u32 a = r catch 0 else 0                  // (r catch 0) else 0: catch gives ?u32, else gives u32
?Result[u32, ParseErr] o = cached(key)    // may be missing; the value is an outcome
u32 b = o else 0 catch 1                  // (o else 0) catch 1: else gives Result[u32, ParseErr], catch u32
```

The value given to an operator is always the *inner* value, the one of the innermost layer: in `r catch 0` above,
`0` stands for the `?u32` value `some(0)`, and in `o else 0` it stands for the result `Ok(0)`. This reuses the
implicit conversions of a `T` to `?T` and to `Result[T, E]`. A fallback that is optional itself keeps the layer
(`a else b` with `b: ?T` has type `?T`), so `a else b else c` tries `a`, then `b`, then takes `c`.
`catch` tries alternatives the same way: a `catch` after a `catch` handles the errors of the handler before it, so
`f() catch g() catch 0` tries `f()`, then `g()`, then takes `0` (see [`catch`](../errors.md#catch)). A nested result
`Result[Result[T, E1], E2]` therefore needs parentheses, `(r catch v) catch w`.

An `else` directly after the block of an `if` (also `if some(..) = e` and `else if`) always belongs to the `if`;
after any other operand it is the fallback. So `if c { a } else { b }` and `if c { a } else b` are `if`s with two
branches, and the
fallback of an `if` value needs parentheses: `(if c { a }) else b`. Like the other binary operators, `else` at the
start of a line continues the expression of the previous line.

The idiom for giving `none` back to the caller is `x := e else return none`: `return` diverges, so the fallback
fits every type, and the early return destroys the variables like any `return`. A block works too
(`e else { log("missing"); return none }`). oof has no postfix operator for it: a `?` after an operand is an error unless it starts
`?.`, `?->` or `?!`.

`??` is no longer an operator: code that still writes `a ?? b` gets an error whose fix rewrites it to `a else b`.
The operators for optionals mirror those for errors:

| | error | `none` |
|---|---|---|
| forward to the caller | `e!` | `e else return none` (no operator of its own) |
| panic | `e!!` | `e?!` |
| handle, fall back | `e catch ..` | `e else ..` |
| continue the chain | — | `e?.m`, `e?->m(..)` (see [Optional chaining](#optional-chaining)) |

## Optional chaining

`e?.f`, `e?.m(..)` and `e?->f(..)` (*since 0.0.9*, D222): `e` has type `?T` (or is a link to one, `&?T`). If `e` is
`none`, the rest of the *chain* is skipped, its arguments included, and the chain is `none`; otherwise the chain goes
on with the payload of `e`. The chain is the sequence of postfix operators after the first `?.` or `?->`: fields,
method and move calls, indexing, further `?.` and `?->`, and the error operators `!` and `!!` (which handle an error
of a call in the chain), and a `catch` directly after the chain (`a?.f() catch 0` handles the error of `f()`; the
chain is `none` if `a` is). It ends before `?!`, which unwraps the whole chain, and before every other binary
operator, `as` and `else`:

```oof
len := user?.address?.city.len else 0     // `none` at the first missing optional, then the fallback
user?.address?.visits.push(today)         // no value: a statement, nothing happens for `none`
name := entry?->into_name()               // consumes the payload; `entry` becomes `none`
total := order?.price(qty)!               // `!` forwards an error of `price`, inside the chain
n := cache?.get(key) else return none     // gives `none` of the whole chain back to the caller
first := list?.items[0]                   // indexing continues the chain (and is skipped for `none`)
u32 v = cache?.get(key)?!                 // `?!` unwraps the whole chain
```

The value of a chain is *flattened*: if the last operation gives `U`, the chain has type `?U`; if it gives an
optional `?U` already (a field or method of optional type, or a further chain), the chain has type `?U`, never
`??U`. A chain whose last operation has type `u0` (a method without a value) has type `u0` and is a statement. A
chain can also be assigned to: `user?.address?.city = c` assigns (and evaluates `c`) only if both optionals are
`some`; it has type `u0`.

A chain abbreviates the [pattern condition](control-flow.md#conditions) that binds the payload, so it follows the
same rules for links into the payload ([Optionals](../types/optionals.md#optional-owners-and-links),
[Links into a payload beyond the arm](match.md#links-into-a-payload-beyond-the-arm)) and adds no runtime check that
the written condition would not have:

| written | means |
|---|---|
| `a?.m()` (`a` a place of type `?T`, `T` a move type, or `m` a `mut.` method) | `if some(x) = &a { x.m() }` (`&mut a` if the chain changes the payload) |
| `a?.m()` (`a` a place, `T` a copy type, nothing changed) | `if some(x) = a { x.m() }` (a copy) |
| `f()?.m()` (a temporary) | `if some(x) = f() { x.m() }` (the payload is destroyed after the chain) |
| `r?.m()` (`r` of type `&?T` or `&mut ?T`) | `if some(x) = r { x.m() }` (matched through the link) |
| `a?->f()` | `if some(x) = a { x->f() }` (moves the payload out; `a` becomes `none`) |

So a chain that only reads the payload of a place holds a shared link to it, and one that calls a mutating method or
assigns needs a mutable place (else an error names the method and the declaration to make `mut`).

Tokens: `?.` and `?->` are single tokens (no space inside); a `?` that starts neither (nor `?!`) is an error, so
`e? .m` with a space is rejected rather than read differently from `e?.m`. Before a second `.` there is no `?.` token.
A `?.` or `?->` at the start of a line continues the expression of the previous line, like `.`.

## Ranges

`a..b` denotes the integers `a, a+1, …, b-1`; `a..=b` denotes `a, …, b`. `a..b` is empty if `a >= b`, `a..=b`
if `a > b`. Iterating `a..=b` up to the maximum value of the type does not overflow. Both bounds have the same integer type or `char`. Either bound may be omitted where the range
is used for indexing (`a..`, `..b`, `..`); omitted bounds default to `0` and the length.

In three places a written range is used directly and never becomes a value: as the iterand of a
[`for` loop](control-flow.md#for) (a counting loop), as the index of an [index expression](#postfix-operators) (a
slice), and on the right side of [`in`](#membership) (two comparisons); in patterns, `a..=b` is a
[range pattern](match.md).

### Range values

*Since 0.0.16.* Anywhere else, `a..b` and `a..=b` are values of the type `Range[T]` of the prelude (`std.range`), a
copy struct `Range[T](T lo, T hi, u1 inclusive)`. A range can be stored, passed, returned and kept in fields:

```oof
Range[usize] middle(usize n) { 1..n - 1 }

r := 2..5                      // Range[i32]: the bounds have a common type, untyped literals default to `i32`
Range[u8] bytes = 0..=255      // an expected `Range[T]` gives the bounds the type `T`
for i in r { .. }              // 2, 3, 4: the same counting loop as `for i in 2..5`
u1 b = 4 in r                  // r.contains(&4)
n := r.len()                   // 3
s := a[middle(a.len)]          // slicing with a `Range[usize]`
io::println(f"{r} {bytes}")    // 2..5 0..=255
```

1. The bounds are converted to a common type as in a `for` loop (or to the `T` of an expected `Range[T]`), and must
   be copy values. Open ranges (`a..`, `..b`, `..`) are not values: a missing bound means the start or the end of a
   sliced sequence, so they can only slice.
2. `for i in r` counts through a range of integers or `char` like a written range: `r` is evaluated once, the loop
   includes `r.hi` if `r.inclusive` is set, and counting up to the maximum of the type does not overflow. A loop over
   a written range never builds a `Range` value, so its code is unchanged.
3. `x in r` calls `r.contains(&x)`; it works for every ordered `T` (`0.5 in 0.0..1.0` written directly compares
   twice, `x in r` with a stored range calls the method).
4. `a[r]` with a `Range[usize]` is `a[r.lo..r.hi]` (`a[r.lo..=r.hi]` if inclusive), a slice like any other, mutable
   where a `[]mut T` is expected. A stored range with untyped bounds is a `Range[i32]`, as `x := 1` is an `i32`:
   declare `Range[usize] r = 1..4` to slice with it.
5. `r.len()` (integer ranges) and `r.is_empty()` count the values; `==` compares ranges, and `{r}` writes them as
   they are written in code. See [std.range](../../../stdlib-reference/book/range.html).

`..` binds more weakly than the comparison operators: compare a range value with parentheses, `r == (2..5)`.

## Assignment

```oof
place = value
place op= value
```

An assignment is an expression of type `u0`. The left operand must be a mutable place (or an uninitialized
immutable variable, see [Initialization states](../ownership/init-states.md)).

`p = e` is executed in this order:

1. `e` is evaluated completely to a value (a place on the right is transferred: copied or moved);
2. the destination place `p` is evaluated: its sub-expressions (index expressions, dereferenced links, calls inside
   it) are evaluated from left to right;
3. if `p` is live, its old value is destroyed;
4. the new value is stored into `p`.

`p op= e`, for a binary operator `op`, is executed in this order:

1. `e` is evaluated completely;
2. the destination place `p` is evaluated once;
3. in a single access to `p`, the current value of `p` is read, `p op e` is computed and the result is written
   back. If the computation panics (overflow, division by zero), `p` is unchanged.

The types are those of `p = p op e`, except that `p` is evaluated only once and the right operand is converted to
the type of `p` (for shifts, `e` may be any integer type).

Evaluating the right-hand side first means that a call on the right-hand side cannot invalidate a destination that
was already computed, and that its effects are visible in the read-modify-write:

```oof
u32 change(&mut Counter c) { c.value = 10; 2 }

mut p := Counter(5)
p.value += change(&mut p)     // change runs first: p.value = 10 + 2 = 12

v[i] = make(&mut v)           // make runs before v[i] is located; it may resize v
```

### Joint assignment

*Since 0.2.0, preview* (D240).

```oof
place, place {, place} = value, value {, value}
```

A joint assignment writes several places as one assignment: first all values are evaluated, from left to right, then
the places are written. So `a, b = b, a` swaps two variables (also of move types). The places compute nothing: they
are names, fields, dereferences and elements at variables or literals (`a, xs[i]`, not `xs[i + 1]`), and there is
one value per place.

The writes count as one for [conditions](../conditions.md): the conditions of struct fields are established for all
written fields together, those of variables after the last write. That is how fields whose conditions relate them
change together (`p.lo, p.hi = 5, 6` where `lo < hi`). If one place lies in a field with a condition, every place
does; they lie in one struct value, named the same way in all places, and do not overlap; at most one of the values is
of a move type (its old value is destroyed first, while the struct value is whole).

## `typeof` and `sizeof`

- `sizeof(T)` has type `usize`: the size of a value of type `T` in bytes, including padding. It is exactly the size
  of the C type the compiler emits for `T` (C's `sizeof`), so a block of `sizeof(T)` bytes, e.g. from `malloc`, holds
  a value of type `T` (see [Unsafe code](../unsafe.md)). The size of a type parameter is the size of its type
  argument.
  - Fixed sizes, the same for every representation the compiler may choose: `sizeof(u0)` is `0`; `u1` (boolean) and
    `char` are `1`; the integer types `u8` ... `u64`, `i8` ... `i64` are their width in bytes, `usize`/`isize` `8`;
    `f32` is `4`, `f64` `8`; an enum set of enums without payloads is `4`; raw pointers (`#T`, `#mut T`, `#own T`) and function types are `8`
    (all supported targets are 64-bit); an array `[T; N]` with `N > 0` of such a `T` with a nonzero size is
    `N * sizeof(T)`. Only these sizes are constant expressions usable in array lengths and enum discriminants.
  - Layout-dependent sizes: structs, enums, tuples, optionals, links, slices, owners, growable arrays, futures and
    arrays of them have the size of their C layout (C alignment and padding rules), which depends on representation
    choices of the compiler: a link, for instance, is one pointer wide where the compiler proves its root is not needed
    and two words otherwise. Their `sizeof` is computed by the C compiler: it may be used in function bodies and in
    global initializers, but an array length `[u8; sizeof(Point)]` is a compile error.
- `typeof(e)` yields the name of the static type of `e` as a string literal (type `&[char; N]`), for example `"u32"`,
  `"[]mut u8"` or `"std.io::File"`. `e` is not evaluated.

```oof
usize n = sizeof(u64)             // 8
usize p = sizeof(Point)           // 8 for `struct Point(u32 x, u32 y)`: the size of its C struct
[]char t = typeof(1u8 + 2)       // "u8"
```
