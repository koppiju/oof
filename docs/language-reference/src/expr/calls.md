# Calls and methods

A call runs a function with the given arguments. There are three forms, depending on what happens to the first value:

```oof
use std.io

@affine
struct Counter(u32 n)

impl Counter {
    u32 .get() { this.n }                      // a method: reads the counter
    u0 mut.add(u32 k) { this.n += k }          // a `mut` method: changes it
    u32 finish(Self self) { self.n }           // takes the counter itself
}

u32 square(u32 x) { x * x }

u8 main() {
    io::println(f"{square(4)}")                // a function
    mut c := Counter(0)
    c.add(5)                                   // a method, with a link to `c`
    io::println(f"{c.get()}")
    total := c->finish()                       // a move call: `c` is used up
    io::println(f"{total}")
    0
}
```

```text
16
5
5
```

## Function calls

```ebnf
call         = postfix call_args ;
call_args    = "(" [ argument { "," argument } [ "," ] ] ")" ;
argument     = [ identifier ":" ] expression ;
```

What stands before the parentheses is one of these:

- the name of a function: `square(4)`,
- the name of a type, which calls its [constructor](../items/structs.md#constructors): `Counter(0)`,
- a value of a [function type](../types/functions.md), such as a variable that holds a function.

The type arguments of a generic function are usually inferred. They can be given in brackets: `larger[u32](3, 7)`
([Type arguments](../types/generics.md#type-arguments)).

### Arguments

Arguments are given in the order of the parameters. Any of them can be given by name instead, after the ones without a
name:

```oof,error
# use std.io
u0 draw(u32 x, u32 color, u32 width) { io::println(f"{x} {color} {width}") }

# u8 main() {
draw(1, 2, 3)
draw(1, width: 3, color: 2)          // the same call
draw(width: 3, 1, 2)                 // error: arguments without a name come first
#     0
# }
```

No parameter gets more than one argument, and only a parameter with a [default value](#default-values) may get none. A
call through a function pointer cannot use names. The arguments are evaluated in the order in which they are written.

### Default values

An argument can be left out if its parameter has a [default value](../items/functions.md#default-values). The arguments
without a name are for the parameters from the left on, so the arguments after one that is left out need a name:

```oof
# use std.io
u0 draw(u32 x, u32 color = 7, u32 width = 1) { io::println(f"{x} {color} {width}") }

# u8 main() {
draw(4)
draw(4, 5)
draw(4, width: 3)
#     0
# }
```

```text
4 7 1
4 5 1
4 7 3
```

The default values are evaluated after the written arguments, in the order of the parameters, and at every call anew. All
that holds for a written argument holds for them, too: the value moves into the function, and the checks that it needs
belong to the call.

### Argument transfer

A parameter is a new variable of the function, and the argument is its initial value. So arguments behave like
declarations:

- A value of a **copy type** is copied. The caller can go on using it.
- A value of a **move type** moves into the function, which is then responsible for it. The caller cannot use it any
  more.
- If the parameter is a **link** or slice, the caller keeps the value. The link is made with `&` or `&mut`, or by a
  conversion: an owner converts to a link to its object, and an array to a slice of its elements. For a slice through
  which the function can change an array, write `&mut a`.

```oof,error
# use std.io
usize count(&[[]char] names) { names.len }           // only looks at the names
u0 store([[]char] names) { discard names }           // takes them

# u8 main() {
[[]char] names = new ["Ada", "Alan"]
n := count(&names)
store(names)                                         // moves
m := count(&names)                                   // error: `names` has moved
#     io::println(f"{n} {m}")
#     0
# }
```

An argument that does not have the type of the parameter must [convert](../types/conversions.md) to it.

### Results

The result of a call must be used, or dropped with `discard f()` ([Statements](index.md#statements)). If the function
can fail, its error must be handled ([Error handling](../errors.md)). Functions declared `unsafe`, such as those from
C, can only be called in [`unsafe` code](../unsafe.md): `unsafe strlen(text)`.

## Method calls

```ebnf
method_call = postfix "." identifier [ type_args ] call_args ;
```

`e.m(args)` calls the method `m` on `e`, its *receiver*. Inside the method, the receiver is available as `this`, a
link. No `&` is needed at the call: the compiler makes a `&` link for a method declared with `.`, and a `&mut` link
for one declared with `mut.`. For a `mut` method, `e` must be a [mutable place](index.md#mutable-places):

```oof,error
struct Counter(u32 n)

impl Counter {
    u32 .get() { this.n }
    u0 mut.add(u32 k) { this.n += k }
}

u8 main() {
    mut a := Counter(0)
    a.add(5)                       // the same as `Counter::add(&mut a, 5)`
    b := new Counter(0)
    b.add(1)                       // through an owner `*mut Counter`
    *Counter c = new Counter(3)
    c.add(1)                       // error: `c` is a read-only owner
    // also on a value that is stored nowhere
    (a.get() + b.get() + Counter(3).get()) as u8
}
```

**Finding the method.** The compiler looks for `m` in the type of `e`. If `e` is an owner or a link, it goes on with
the type of the target. In each type, the methods of its own `impl` blocks come first, then those of the
[traits](../items/traits.md) it implements. If several traits have a method of that name, name the trait:
`Shape::area(&e)`.

The link lasts until the method returns. Like every link into the payload of an
[optional](../types/optionals.md#restrictions), it requires that the optional keeps its value until then: `o?!.m()` is
rejected if `m` may set `o` to `none`.

## Move calls

```ebnf
move_call = postfix "->" identifier [ type_args ] call_args ;
```

A method only borrows its receiver. A function that uses the value up is declared with a first parameter `Self self`
and called with an arrow: `e->f(a)` is the same as `T::f(e, a)`. The arrow shows the reader that `e` cannot be used
afterwards (unless its type is a copy type).

```oof,error
struct Request([char] text)

impl Request {
    Self with(Self self, []char part) {
        mut r := self
        for c in part { r.text.push(c) }
        r
    }
    usize send(Self self) { self.text.len }
}

u8 main() {
    r := Request("GET ")
    n := r->with("/index")->send()     // arrows can follow each other
    r.text.len as u8                   // error: `r` has been used up
    + n as u8
}
```

- `->` does not look through owners and links, since the value itself is needed.
- `.` for a function that takes `Self`, and `->` for a method, are errors whose hint shows the right form.
- A task's [future](../concurrency.md#futures) is used up in the same way: `t->join()`.
- A [destructor](../ownership/lifecycle.md#destructors) that is not `@implicit` is called like this: `x->drop()`.

## Associated functions

A function in an `impl` block that has no receiver belongs to the type. It is called with the name of the type:
`Stack::empty()`, `u32::parse("17")`. This also works for a function that the type gets from a trait: with `impl Zero
for u32`, `u32::zero()` calls the function of the trait. If the name exists in several traits, write the name of the
trait instead (see [Method resolution](../items/traits.md#method-resolution)).

## Overload resolution

Several functions can have the same name if their parameters differ
([Overloading](../items/functions.md#overloading)). The arguments decide which one is called:

```oof
use std.io

u0 show(u8 _x) { io::println("u8") }
u0 show(u32 _x) { io::println("u32") }
u0 show(?u32 _x) { io::println("?u32") }
u0 show([]char _x) { io::println("text") }

u8 main() {
    show(7u8)
    show(7u16)              // converts to `u32`; it does not fit a `u8`
    show("a")
    show(none)
    fn u0 (u8) f = show     // the expected function type selects one
    f(1)
    0
}
```

```text
u8
u32
text
?u32
u8
```

1. Functions with other names, functions with too few parameters or with parameters that get no value, and functions
   whose parameters do not accept the arguments, are left out. If a function fits without its default values, those
   that need theirs are left out, too. A lambda is only accepted by a function type with as many parameters; a link such as `&x`
   or a literal never is. So `xs.count(&x)` and `xs.count(x => *x > 3)` call different functions.
2. For each argument, the necessary conversion is compared. From best to worst:
   1. no conversion; also a literal that takes its default type (`7` as `i32`),
   2. `&mut T` to `&T`, an owner to a link, an array to a slice,
   3. a number to a larger type; an integer literal to another integer type,
   4. an integer literal to a floating point type,
   5. a tuple with [names](../types/tuples.md#names) to one without, or the other way round; two of these are compared by
      their elements,
   6. a value or `none` to an optional,
   7. a conversion that allocates memory, such as text to a new `[char]`,
   8. a call of an [`@implicit` constructor](../types/conversions.md#implicit-constructors).
3. A function is called if it is better than every other one: at least one argument needs a better conversion, and
   none a worse one. If there is no such function, the call is an error.

With the functions above, `show(7)` is an error: the literal could be a `u8` or a `u32`. Write `show(7u32)`.
