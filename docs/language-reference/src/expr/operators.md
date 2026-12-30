# Operators

oof has the usual operators for calculating and comparing, and some of its own for optionals and errors.

```oof
use std.io

struct Address([]char city)
struct User([]char name, ?Address address)

u8 main() {
    a := 7
    io::println(f"{a / 2} {a % 2} {a << 1} {a as f64 / 2}")  // calculating
    io::println(f"{a > 5 && a != 9} {a in 1..=10}")          // comparing, membership

    ?i32 limit = none
    io::println(f"{limit else 100}")                         // a fallback for `none`
    ada := User("Ada", Address("London"))
    // go on only if there is an address
    io::println(ada.address?.city else "unknown")
    0
}
```

```text
3 1 14 3.5
true true
100
London
```

## Precedence and associativity

An operator higher in this table binds more tightly: `a + b * c` is `a + (b * c)`, and `!a == b` is `(!a) == b`.

| Level | Operators | Kind | Grouping |
|---|---|---|---|
| 1 | `::` | path | |
| 2 | `f(..)` `e[i]` `e.f` `e.m(..)` `e->f(..)` `e?.f` `e?->f(..)` `e!` `e!!` `e?!` | postfix | left |
| 3 | `-` `!` `~` `&` `&mut` `*` `new` `discard` | prefix | right |
| 4 | `as` | conversion | left |
| 5 | `*` `/` `%` `*%` | multiplication | left |
| 6 | `+` `-` `+%` `-%` `+\|` `-\|` | addition | left |
| 7 | `<<` `>>` | shift | left |
| 8 | `&` | bitwise and | left |
| 9 | `^` | bitwise exclusive or | left |
| 10 | `\|` | bitwise or | left |
| 11 | `<` `<=` `>` `>=` `in` `!in` | order, membership | none |
| 12 | `==` `!=` | equality | none |
| 13 | `&&` | logical and | left |
| 14 | `\|\|` | logical or | left |
| 15 | `else` `catch` | fallback for `none` and for errors | left |
| 16 | `..` `..=` | range | none |
| 17 | `=` `+=` `-=` `*=` `/=` `%=` `&=` `\|=` `^=` `<<=` `>>=` `+%=` `-%=` `*%=` `+\|=` `-\|=` | assignment | none |

*Grouping* tells how operators of the same level combine: `a - b - c` is `(a - b) - c`. Operators with the grouping
"none" cannot follow each other: `a < b < c` is an error, and so is `a = b = c`.

Three things do not follow from the table:

- `return`, `break` and `unsafe` take everything to their right as their operand: `unsafe *p = v` is
  `unsafe { *p = v }`.
- `discard` takes everything up to an `else` or `catch`, including these: `discard f() catch 0`.
- An [`as`](#as) after the fallback of an `else` or `catch` converts the whole expression.

There is no `++`; write `x += 1`.

```ebnf
assign_expr  = range_expr [ assign_op assign_expr ] ;
range_expr   = [ coalesce ] ( ".." | "..=" ) [ coalesce ] | coalesce ;
coalesce     = or_expr { "else" or_expr | "catch" handler } ;
handler      = identifier block | block { postfix_op } | or_expr ;
or_expr      = and_expr { "||" and_expr } ;
and_expr     = eq_expr { "&&" eq_expr } ;
eq_expr      = ord_expr [ ( "==" | "!=" ) ord_expr ] ;
ord_expr     = bitor [ ( "<" | "<=" | ">" | ">=" ) bitor | ( "in" | "!" "in" ) in_operand ] ;
in_operand   = bitor | [ bitor ] ( ".." | "..=" ) [ bitor ] ;
bitor        = bitxor { "|" bitxor } ;
bitxor       = bitand { "^" bitand } ;
bitand       = shift { "&" shift } ;
shift        = additive { ( "<<" | ">>" ) additive } ;
additive     = mult { ( "+" | "-" | "+%" | "-%" | "+|" | "-|" ) mult } ;
mult         = cast { ( "*" | "/" | "%" | "*%" ) cast } ;
cast         = prefix { "as" type } ;
prefix       = ( "-" | "!" | "~" | "&" [ "mut" ] | "*" | "new" ) prefix
             | "discard" coalesce
             | "unsafe" expression
             | "new" "[" type "]"
             | postfix ;
postfix      = primary_expr { postfix_op } ;
postfix_op   = call_args | "[" expression "]"
             | ( "." | "?." ) identifier [ type_args ] [ call_args ]
             | ( "->" | "?->" ) identifier [ type_args ] call_args
             | "!" | "!!" | "?!" ;
call_args    = "(" [ argument { "," argument } [ "," ] ] ")" ;
argument     = [ identifier ":" ] expression ;
assign_op    = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
               | "+%=" | "-%=" | "*%=" | "+|=" | "-|=" ;
```

## Operand types and implicit conversions

Both operands of a calculation or comparison have the same type. If they do not, one of them must
[convert](../types/conversions.md#implicit-conversions) to the type of the other. A literal takes the type of the
other operand.

```oof,error
# use std.io
# u8 main() {
u8 a = 1
u32 b = 2
c := a + b               // a `u32`: every `u8` is also a `u32`
i32 d = -1
e := b + d               // error: neither type holds all values of the other
f := b as i32 + d        // so say which one is meant
r := &b
g := *r + 1              // the target of a link is named with `*`
#     io::println(f"{c} {e} {f} {g}")
#     0
# }
```

## Arithmetic operators

`+`, `-`, `*`, `/` and `%` work with integers and floating point numbers, and the prefix `-` with signed ones.

- Integer arithmetic [panics](../types/primitive.md#integer-arithmetic) if the result does not fit its type, or if the
  right operand of `/` or `%` is zero.
- Integer division rounds toward zero: `-7 / 2` is `-3`. The remainder `%` has the sign of the left operand: `-7 % 2`
  is `-1`.
- `%` for floating point numbers works in the same way: `7.5 % 2.0` is `1.5`.

**Raw pointers.** `p + n` and `p - n` move the address of a [raw pointer](../types/indirection.md#raw-pointers) by `n`
elements, and `p[n]` is the same as `p + n`. This reads nothing, so it is allowed in safe code. The element itself is
`*p[n]`, in `unsafe` code. `p - q` is the distance of two pointers of the same type, in elements, as an `isize`.

### Wrapping and saturating arithmetic

These operators calculate with integers and never panic:

| Operator | If the result does not fit |
|---|---|
| `a +% b`, `a -% b`, `a *% b` | it *wraps around*: only the lowest bits are kept |
| `a +\| b`, `a -\| b` | it *saturates*: the largest or smallest value of the type is used |

```oof
use std.io

u32 hash([]char text) {
    mut h := 2166136261u32
    // wrapping is intended here
    for c in text { h = (h ^ c as u8 as u32) *% 16777619 }
    h
}

u8 main() {
    io::println(f"{255u8 +% 1} {0u8 -% 1} {250u8 +| 10} {5u8 -| 10}")
    io::println(f"{hash("oof")}")
    0
}
```

```text
0 255 255 0
2636720863
```

## Shift operators

`a << n` and `a >> n` move the bits of the integer `a` by `n` places. The result has the type of `a`; `n` can have any
integer type. Bits that are pushed out are lost, without a panic. `>>` fills up with zeros, or for negative numbers
with ones. The program panics if `n` is negative or not smaller than the number of bits of `a`.

## Bitwise operators

`&`, `|` and `^` combine the bits of two integers, `~` inverts them. `&`, `|` and `^` also work with two `u1`; unlike
`&&` and `||`, they always evaluate both operands.

## Comparison operators

`==` and `!=` test whether two values are equal, `<`, `<=`, `>` and `>=` compare their order. The result is a `u1`.
A comparison only reads its operands, it moves neither of them.

| Type | `==`, `!=` | `<`, `<=`, `>`, `>=` |
|---|---|---|
| numbers, `char` | yes | yes |
| `u1`, enums without payloads | yes | no |
| arrays, growable arrays, slices, text | element by element | the first different element decides |
| optionals | if the content can be compared; every optional with `none` | no |
| links `&T`, function pointers | the same address | no |
| raw pointers | the same address | order of the addresses |
| owners `*T` | no: compare the targets, `*a == *b` | no |
| structs, other enums, type parameters | if they implement [`Eq`](../items/traits.md#comparison-traits) | if they implement [`Ord`](../items/traits.md#comparison-traits) |

```oof
# use std.io
# u8 main() {
[]char command = "list"
io::println(f"{command == "list"} {"ab" < "abc"} {[1, 2, 3] < [1, 3]}")

a := 5
b := 5
io::println(f"{&a == &b} {&a == &a}")           // links: is it the same variable?
#     0
# }
```

```text
true true true
false true
```

- Sequences of different kinds can be compared, such as a growable array with a literal. Their elements must have the
  same type.
- A text literal is compared as text, although it is a link.
- Comparing never moves or copies the operands.
- Floating point numbers follow IEEE 754: `NaN` is not equal to anything, not even to itself.

## Membership

`x in c` tests whether `c` contains the value `x`, and `x !in c` whether it does not:

```oof
use std.io

@copy
struct Digits(u64 mask)                   // a set of small numbers, one bit for each

impl Digits {
    u1 .contains(&u32 n) { *n < 64 && (this.mask >> *n) & 1 == 1 }
}

u8 main() {
    c := 'e'
    io::println(f"{c in ['a', 'e', 'i', 'o', 'u']} {c in '0'..='9'} {7 !in [1, 2]}")
    io::println(f"{3u32 in Digits(0b1010)}")     // calls `contains`
    0
}
```

```text
true false true
true
```

| `c` | `x in c` means |
|---|---|
| a range `lo..hi` or `lo..=hi`, also with an open end | `x` lies between the bounds |
| an array, growable array or slice | one of its elements is equal to `x`; they are searched in order |
| any other type, such as `Set` or a [stored range](#range-values) | `c.contains(&x)`; the type must have this method |

`x` is evaluated before `c`, and it is not moved. It must have the type of the elements. In the head of a `for` loop, a membership test
needs parentheses, because the first `in` belongs to the loop.

## Logical operators

`a && b` is true if both are true, `a || b` if at least one is, and `!a` if `a` is false. The operands are of the type
`u1`. `b` is only evaluated if `a` does not already decide the result.

## `else`

`a else b` is the value in the [optional](../types/optionals.md) `a`, or `b` if `a` is `none`. `b` is only evaluated
if it is needed.

```oof
# use std.io
?u32 parse_port([]char text) { if text == "80" { some(80) } else { none } }

?u32 next_port([]char text) {
    u32 port = parse_port(text) else return none   // gives `none` back to the caller
    port + 1
}

# u8 main() {
u32 a = parse_port("http") else 8080
u32 b = parse_port("http") else parse_port("80") else 1  // tries one after the other
u32 c = next_port("x") else {
    io::println("no port")                                  // a block works too
    0
}
io::println(f"{a} {b} {c}")
#     0
# }
```

```text
no port
8080 80 0
```

- `b` has the type of the content, or is an optional too, or is [diverging](index.md#diverging-expressions).
- If `a` is a variable whose content has a move type, the content moves out and `a` becomes `none`.
- An `else` after the `}` of an `if` always belongs to the `if`. For a fallback, write parentheses:
  `(if c { a }) else b`.

The operators for a missing value and for an error correspond to each other:

| | Error | `none` |
|---|---|---|
| give it to the caller | `f()!` | `e else return none` |
| panic | `f()!!` | `e?!` |
| use a fallback | `f() catch b` | `e else b` |
| skip the rest of the chain | `f()?.m()` | `e?.m()` |

### Chains of `else` and `catch`

`else` removes the layer "may be missing" of a value, and [`catch`](../errors.md#catch) the layer "may have failed".
If a value has both, write them in the order of the layers, from the outside in:

```oof
# use std.io
enum LookupErr(Offline)

?u32 lookup(u32 key) !LookupErr {
    if key == 0 { oof::Offline }
    if key == 1 { some(10) } else { none }
}

# u8 main() {
u32 a = lookup(1) catch 0 else 5            // first the error, then `none`
u32 b = lookup(2) catch 0 else 5
u32 c = lookup(0) catch 0 else 5            // `catch 0` stands for `some(0)`
io::println(f"{a} {b} {c}")
#     0
# }
```

```text
10 5 0
```

- A fallback stands for a complete value of the layers that are left. That is why `catch 0` gives `some(0)` in the
  example.
- `f() catch g() catch 0` tries `f()`, then `g()`, then takes `0`.
- A result inside of a result needs parentheses: `(r catch v) catch w`.

## Optional chaining

`e?.f` goes on with the value in the optional `e`. If `e` is `none`, the rest of the chain is skipped and the whole
chain is `none`:

```oof
use std.io

struct Address([]char city, u32 number)
struct User([]char name, ?Address address)

?User find(u32 id) {
    if id == 1 { some(User("Ada", Address("London", 12))) } else { none }
}

u8 main() {
    for id in 1u32..=2 {
        ?u32 number = find(id)?.address?.number
        io::println(f"{number} {find(id)?.address?.city.len else 0}")
    }
    0
}
```

```text
some(12) 6
none 0
```

**After a call that can fail.** `f()?.m()` goes on with the value of `f()`. If the call fails, the rest of the chain
is skipped and the chain is `none`, just as if there were no value. So one `else` handles "failed" and "missing":

```oof
use std.io

@copy
enum JsonErr(Invalid)

struct Body([char] data)
struct Request([]char text)

impl Request {
    Body .json() !JsonErr {
        if this.text == "" { oof::Invalid }
        Body(this.text.copy())
    }
}

impl Body {
    ?[]char .get([]char key) { if key == "data" && this.data != "-" { some(this.data[..]) } else { none } }
}

u0 log(Request r) {
    length := r.json()?.get("data")?.len else {
        io::println("no data")               // invalid JSON, or no field `data`
        return
    }
    io::println(f"{length} characters")
}

u8 main() {
    log(Request("hello"))
    log(Request(""))
    log(Request("-"))
    0
}
```

```text
5 characters
no data
no data
```

- The error is destroyed, and its reason is lost with it. Where the reason matters, use
  [`catch e { .. }`](../errors.md#catch).
- This holds for every call in a chain that has a `?.` or `?->` directly behind it, as in `a?.f()?.g()`. A call that
  gives an optional *and* can fail gives `none` in both cases.
- A call at the *end* of a chain has no `?.` behind it. If it can fail, it needs `catch`, `!` or `!!`.
- Only a call may leave its error to `?.`. A [stored result](../types/results.md#results-as-values) `r` has to be
  handled first.

| Form | Does |
|---|---|
| `e?.f` | reads a field |
| `e?.m(..)` | calls a method |
| `e?->f(..)` | calls a function that uses up the value ([Move calls](calls.md#move-calls)); `e` becomes `none` |
| `e?.f = v`, `e?.f += v` | assigns, and evaluates `v`, only if there is a value |

**How far a chain reaches.** Everything that follows with `.`, `->`, `[..]`, `(..)`, `!` or `!!` belongs to the chain
and is skipped with it, and so do further `?.` and a `catch` directly behind it. The chain ends before `?!`, `else`,
`as` and all other operators. So `a?.b?!` unwraps the result of the whole chain.

**The type.** If the last step gives a `U`, the chain is a `?U`. If it gives a `?U` already, the chain is a `?U` too,
not a `??U`. If it gives nothing, as a call of `push`, the chain is a statement.

**Links.** A chain `a?.m()` means the same as `if some(x) = &a { x.m() }`, or `&mut a` if the chain changes the value,
for which `a` must be mutable. The same rules hold as for this [condition](control-flow.md#conditions). The value of a
call lives until the chain ends, so a link into it cannot leave the chain.

`?.` and `?->` are written without a space. At the start of a line, they continue the line before.

## Postfix operators

| Form | Meaning | Described in |
|---|---|---|
| `f(..)`, `e.m(..)`, `e->f(..)` | calls | [Calls and methods](calls.md) |
| `e[i]`, `e[lo..hi]` | an element, a slice | [Arrays and slices](../types/arrays.md#indexing) |
| `e.f` | a field; `e.0` or `e.name` is an element of a tuple | [Structs](../items/structs.md), [Tuples](../types/tuples.md) |
| `e?.f` | goes on if there is a value, and no error | [Optional chaining](#optional-chaining) |
| `e?!` | the content of an optional; panics if it is `none` | below |
| `f()!` | gives an error to the caller | [Error handling](../errors.md) |
| `f()!!` | panics if there is an error | [Error handling](../errors.md) |

`.` and `[ ]` look through owners and links, as many as there are, but not through raw pointers.

If `e` is a variable, `e?!` can be assigned, and moving a value of a move type out of it leaves `none` in `e`. If a
call can fail *and* gives an optional, `f()!!?!` unwraps both.

## Prefix operators

| Operator | Meaning |
|---|---|
| `-e` | the negative of a signed or floating point number; panics for the smallest value of a signed integer type |
| `!e` | logical not |
| `~e` | inverts all bits of an integer |
| `&e`, `&mut e` | a [link](../types/indirection.md#links) to a place |
| `*e` | the target of an owner, a link or (in `unsafe` code) a raw pointer |
| `new e` | stores the value on the heap and gives its [owner](../types/indirection.md#owners) |
| `unsafe e` | evaluates `e` as [`unsafe` code](../unsafe.md) |
| `discard e` | evaluates `e` and destroys its value |

Prefix operators bind less tightly than postfix ones and more tightly than all others:

| Written | Means |
|---|---|
| `*p.x` | `*(p.x)` |
| `&a.b[i]` | `&(a.b[i])` |
| `-a as u8` | `(-a) as u8` |
| `*s.get(i) catch v` | `(*s.get(i)) catch v`; usually meant is `*(s.get(i) catch v)` |

**Moving out with `*e`.** `v := *owner` moves the object out of the heap, uses up the owner and frees the memory. A
value of a move type cannot be moved out through a link; see [Copy, move and clone](../ownership/copy-move.md).

**`new` with brackets** creates [growable arrays](../types/arrays.md#growable-arrays): `new [1, 2]` has two elements,
`new [u8]` is empty. `new [X]` is an empty array if `X` looks like a type: a primitive type, a name that starts with
an upper-case letter, or one of these behind `*`, `&`, `?` or `#`. An array of fixed length on the heap is written
with parentheses: `new ([0u8; 64])` is a `*mut [u8; 64]`.

## `as`

`e as T` converts `e` to the type `T`. The possible conversions are listed under [Explicit
conversions](../types/conversions.md#explicit-conversions). `as` binds more tightly than the arithmetic operators:
`a + b as u64` is `a + (b as u64)`.

There is one exception. Directly after the fallback of an `else` or `catch`, `as` converts the *whole* expression,
since converting only the fallback is hardly ever meant:

| Written | Means |
|---|---|
| `a else 0 as u64` | `(a else 0) as u64` |
| `f() catch 0 as u64` | `(f() catch 0) as u64` |
| `f() catch { 0 } as u64` | `(f() catch { 0 }) as u64` |
| `a else b + c as u64` | `a else (b + (c as u64))`: the `as` belongs to the sum |

## Ranges

`a..b` stands for the values from `a` up to `b`, without `b`. `a..=b` includes `b`. The bounds are integers of the
same type or `char`. If the first bound is larger than the last value, the range is empty.

Ranges are used in loops, as an index, for [membership](#membership) and in patterns:

```oof
# use std.io
# u8 main() {
numbers := [10, 20, 30, 40]
for i in 0..2 { io::println(f"{i}") }
// open ends only in an index and after `in`
io::println(f"{numbers[1..3]} {numbers[..=1]} {numbers[2..]}")
io::println(f"{5 in 1..=5}")
grade := match 87 { 90..=100 => 'A', 80..=89 => 'B', _ => 'C' }
io::println(f"{grade}")
#     0
# }
```

```text
0
1
[20, 30] [10, 20] [30, 40]
true
B
```

### Range values

A range can also be stored, passed and returned. It then has the type `Range[T]`:

```oof
use std.io

Range[usize] middle(usize n) { 1..n - 1 }

u8 main() {
    a := [1, 2, 3, 4]
    io::println(f"{a[middle(a.len)]}")           // a `Range[usize]` as an index

    r := 2..5                                    // a `Range[i32]`
    for i in r { io::println(f"{i}") }
    io::println(f"{r} {r.len()} {4 in r} {r == (2..5)}")
    0
}
```

```text
[2, 3]
2
3
4
2..5 3 true true
```

- Bounds without a type of their own are `i32`, or take the type that is expected: `Range[usize] r = 1..4`. Only a
  `Range[usize]` can be used as an index.
- Ranges with an open end cannot be stored.
- `Range[T]` is a copy type with the fields `lo`, `hi` and `inclusive`. Its methods are described under
  [std.range](../../../stdlib-reference/book/range.html).

## Assignment

`p = e` stores the value of `e` in the [mutable place](index.md#mutable-places) `p` and destroys the old value, in
this order: first `e` is evaluated, then the new value is stored, then the old value is destroyed. Its destructor
sees the new value in `p` (see [Overwriting](../ownership/lifecycle.md#destruction)). The place is looked up once, before
the old value is touched: in `a.items[0].up.items = new [Item]`, where `up` links back to `a`, the link belongs to the old
array, and the new array is stored in `a.items`.
`p op= e` calculates with the old value: `x += 1` is `x = x + 1`, but evaluates `x` only once. An assignment has no
value.

**The right side comes first.** `e` is evaluated completely before the place is looked up. So a function on the right
side can change what the left side refers to:

```oof
# use std.io
usize append_two(&mut [usize] v) {
    v.push(8)
    v.push(9)
    v.len
}

# u8 main() {
mut v := new [0usize]
v[2] = append_two(&mut v)            // `v[2]` exists when it is assigned
io::println(f"{v}")
#     0
# }
```

```text
[0, 8, 3]
```

If the calculation of `p op= e` panics, `p` keeps its old value. The right side converts to the type of `p`; for
shifts, it can have any integer type.

### Joint assignment

Several places can be assigned at once. All values are calculated first, and then stored. This swaps two variables:

```oof
# use std.io
# u8 main() {
mut a := 1
mut b := 2
a, b = b, a
mut list := [10, 20, 30]
list[0], list[2] = list[2], list[0]
io::println(f"{a} {b} {list}")
#     0
# }
```

```text
2 1 [30, 20, 10]
```

The places are written from left to right. A place that leads through an earlier one, such as an element of an array
that was just replaced, is found in the new value, and a later place can replace what an earlier one has written:

```oof
# use std.io
# u8 main() {
mut a := new [1, 2]
a[0], a = 9, new [3, 4]          // the 9 is written first, into the array that is replaced after it
io::println(f"{a}")
#     0
# }
```

```text
[3, 4]
```

A destructor of an old value runs only after the last place is written (see
[Overwriting](../ownership/lifecycle.md#destruction)).

There is one value for each place. The places are variables, fields, targets of pointers, and elements with a variable
or literal as index. An index that must be calculated, such as `i + 1`, is stored in a variable first.

The indexes are read after all values are calculated, before the first place is written. Each index is checked right
before its own place is written, against the array as it is then. If the places are fields of a struct value with
conditions, the struct value is looked up once, before the first write.

```oof
# use std.io
# u8 main() {
mut a := new [1]
a, a[2] = new [1, 2, 3], 9       // the index 2 leads into the new array
io::println(f"{a}")
#     0
# }
```

```text
[1, 2, 9]
```

**Fields with conditions.** If the [conditions](../conditions.md) of two fields depend on each other, a joint
assignment changes them together. The conditions are checked after the last field is written:

```oof
struct Span(u32 lo, u32 hi: lo <= hi)

u8 main() {
    mut s := Span(1, 2)
    s.lo, s.hi = 5, 6            // `s.lo = 5` alone would break the condition
    (s.hi - s.lo) as u8 - 1
}
```

If one of the places is a field with a condition, all of them must be different fields of the same value.

**Old values.** An old value whose destruction runs a destructor is destroyed after the last value is stored, in the
order of the places (see [Overwriting](../ownership/lifecycle.md#destruction)). Such a destructor therefore sees all
places with their new values, and the conditions of fields and variables hold again. An old value without a
destructor only gives its memory back, which nothing can observe; this happens when its own place is written,
or at the end as well if an old value before it waits for the end. A link into it must be gone by then:
`s.l, p = none, new Q(2)` is accepted, but `p, s.l = new Q(2), none` is not, since `s.l` still links into the old
`p` when `p` is written.

## `typeof` and `sizeof`

`typeof(e)` is the name of the type of `e` as text. `e` is not evaluated. This is useful for looking up what the
compiler inferred.

`sizeof(T)` is the size of a value of type `T` in bytes, as a `usize`:

```oof
# use std.io
struct Point(u32 x, u32 y)

# u8 main() {
io::println(f"{typeof(1u8 + 2)} {typeof([1.5, 2])} {typeof(some('a'))}")
io::println(f"{sizeof(u64)} {sizeof(Point)} {sizeof([u16; 3])}")
#     0
# }
```

```text
u8 [f64; 2] ?char
8 8 6
```

The size includes unused bytes between the fields. It is the size of the corresponding type in the generated C code,
so a block of `sizeof(T)` bytes from C's `malloc` has room for one `T`.

The sizes of [primitive types](../types/primitive.md), raw pointers, function pointers and arrays of them are fixed,
and can be used as the length of an array: `[u8; sizeof(u64)]`. The size of other types, such as structs, optionals
and links, depends on how the compiler stores them. It can be used everywhere else.
