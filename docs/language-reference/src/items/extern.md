# `extern`

An `extern` block declares functions that are written in C, or in another language that can be called like C. oof code
can then call them:

```oof
use std.io

extern "C" {
    @noescape usize strlen(#char s)
    i32 abs(i32 x)
}

u8 main() {
    io::println(f"{unsafe abs(-4)}")
    io::println(f"{unsafe strlen("hello" as #char)}")
    0
}
```

```text
4
5
```

```ebnf
extern_block  = "extern" string_literal "{" { extern_member } "}" ;
extern_member = { attribute } [ "pub" ] type identifier "(" [ params ] ")" terminator ;
```

The compiler cannot check what a foreign function does with its arguments. Therefore every call needs
[`unsafe`](functions.md#unsafe-functions), and the caller must make sure that the function is used correctly.

## Rules

1. The string names the calling convention. Only `"C"` exists.
2. A declaration has no body. It ends with `;` or at the end of the line.
3. The name of the function is its name in the C library. If two modules declare the same function, their declarations
   must agree, and there is no overloading. The types may differ from the C header: `#char malloc(usize)` is fine for
   C's `void *malloc(size_t)`.
4. The functions are private to the module unless they are marked `pub`. `pub` is not written on the block.
5. The functions have no error clause, no type parameters and no `mut` parameters.
6. The parameters and the result have [FFI-safe types](#ffi-safe-types). The result can also be `u0`, for C's `void`, or
   `never`, for a function that does not return.

The C standard library is always linked. Other libraries are named on the command line, with `--link-lib <name>` and
`--link-search <dir>`, or in the table `[native]` of `poof.toml`.

## `@stack_size`

The compiler computes [how much stack](../hbc/stack.md) `main` and every task need, and gives a task a stack of that size. It
cannot look into C functions, so it assumes that a call of one needs at most 16 KiB. For a function that needs more,
`@stack_size` states the number of bytes, with everything that the function calls:

```oof
use std.io
use std.thread

extern "C" {
    @noescape @stack_size(256_000) i64 strtol(#char s, usize end, i32 base)
}

u8 main() {
    f := thread::spawn { unsafe strtol("42" as #char, 0, 10) }
    io::println(f"{f->join()}")
    0
}
```

```text
42
```

This is a promise that the compiler cannot check. If a function needs more stack than its declaration says, a task that
calls it can crash. The number may also be smaller than 16 KiB, for a program that must do with little memory. If several
declarations name the same C function, the largest number counts.

## `@noescape`

A C function might keep a pointer that it receives, and use it later. The compiler must assume this. If the pointer was
made from a link, it therefore keeps the [runtime check](../hbc/lifetime.md) that nobody destroys the target too
early.

A C function might also call a function of the program, as `qsort` does. If the program gives C code a function anywhere,
the compiler assumes that every C function without `@noescape` may call it, because an earlier call can have stored the
pointer. A call of such a function then counts as a call of the functions that C code can get: locks and stack checks
stay, and a destructor of a global may not call it if one of these functions uses a global that is destroyed already.
A program that gives C code no function loses nothing.

Most C functions use their pointers only until they return and call nothing back. `@noescape` says so, and the check is
no longer needed:

```oof
use std.io

extern "C" {
    @noescape i32 memcmp(#u8 a, #u8 b, usize n)
}

u1 same([]u8 a, []u8 b) {
    a.len == b.len && unsafe memcmp(a as #u8, b as #u8, a.len) == 0
}

u8 main() {
    io::println(f"{same([1, 2], [1, 2])} {same([1, 2], [1, 3])}")
    0
}
```

```text
true false
```

`@noescape` is a promise that the compiler cannot check. It is about every address that the function is given, or finds
behind its arguments:

- After the function returns, nothing reads, writes or frees memory through this address, or through one computed from
  it, except through a pointer that the declaration shows. That is the result, or a place whose declared type is a
  pointer, such as `end` in `strtol(#char s, #mut #char end, i32 base)`. `#mut u8` for `void *` shows none, and neither
  does a number, a link or a `#T`.
- The function never hands the address out as a number or as bytes, and never stores it at an address that it was given as
  a number.
- It calls no function of the program.

The first point holds for the program and for C, also for later calls of other C functions. C may remember the address
only to compare it with another one.

The least obvious case are two functions of which one stores the address and the other one hands it out:

```c
static void *slot;
void **get_slot(void) { return &slot; }
void store(void *p, void **at) { *at = p; }
```

`@noescape u0 store(#u8 p, #mut u8 at)` is false, although `store` itself keeps nothing: after `store(p, get_slot())` the
program finds `p` through a second call of `get_slot`. The declaration must show the place,
`@noescape u0 store(#u8 p, #mut #u8 at)`, or do without `@noescape`. So ask for each C function: does it store my pointer
behind this `void *`? In doubt, leave `@noescape` out: the check then stays, whatever the pointer types say.

| What the C function does | Declaration | `@noescape`? |
|---|---|---|
| uses the memory during the call (`const void *` in `memcmp`) | `#u8 a` | yes |
| fills a buffer with data (`void *` in `read`) | `#mut u8 buf` | yes, if the data holds no address |
| fills in a number (`size_t *`) | `#mut usize count` | yes, if the number is no address |
| returns a pointer into its argument (`strchr`) | result `#char` | yes |
| leaves a pointer into its argument (`char **end` in `strtol`) | `#mut #char end` | yes |
| leaves a pointer behind a `void *` | `#mut #u8 at` | yes, but not with `#mut u8 at` |
| keeps the address in a handle (`curl_easy_setopt`) | `#mut u8 handle`, `#u8 value` | no |
| calls a function of the program, also with user data (`qsort_r`) | `usize callback`, `#mut u8 data` | no |

If the promise is false, the compiler may remove the check that would have found a dangling link, and the program uses
freed memory. The [report](../hbc/report.md#unsafe-contexts) therefore names the promise at each call that relies on it:
"`k_set` is declared `@noescape`: C is assumed not to keep `x`, nor to pass it on as a number". `--strict` and
`--static` rely on it, too: they may accept a program with a false `@noescape` that uses freed memory.

So `@noescape` is wrong for

- a function that stores its argument in a handle, such as `pthread_setspecific`, `SSL_set_ex_data` or
  `curl_easy_setopt`, even if the program never asks for the pointer again. The function that returns it later
  (`pthread_getspecific`) may be `@noescape`: it keeps nothing itself,
- `pthread_create`, which gives its argument to another thread,
- `memcpy`, if it copies storage that holds a link, an owner or another pointer: the program could make a second link
  from the copied bits, and nothing would count it,
- `qsort`, which calls a function of the program,
- a function that writes an address into an integer, such as a variant of `strtol` with a `uintptr_t *end`,
- `getpwuid_r` and `getgrgid_r`: they put an array of pointers into the buffer of bytes they are given. A C function
  around them may be `@noescape` if it clears the buffer before it returns.

Without `@noescape` the address counts as kept, and the check stays.

True declarations do not help if C returns a pointer *after* its object was destroyed. The object is gone when the
link is made, so no check can find the error, not even with `--hbc=full`. The `unsafe` code that makes the link must
rule it out ([Links created from raw pointers](../unsafe.md#obligations-towards-hybrid-borrow-checking)).

On a function written in oof the attribute is an error.

The function may hand back a pointer made from an argument in two ways (*preview*). The compiler assumes that it does

- if the result is or contains a raw pointer, as for `strchr`,
- if the types of its parameters lead to a place of a pointer that C may write, as for `strtol`, which stores a pointer
  into `s` where `end` points. A field counts, too: `#Context` with a field `#mut #u8`.

`read(i32 fd, #mut u8 buf, usize len)` and `SSL_read_ex(#mut u8 ssl, #mut u8 buf, usize len, #mut usize read)` show no
such place. An argument that is written as null, `0usize as #mut #char`, is none either.

The promise saves the check only if the program uses the pointer, and a result with raw pointers, for nothing else. They
may be compared, converted to another raw pointer type, copied into a variable or put into a tuple, and a result may be
discarded. If one of them is dereferenced or passed to an oof function, the link counts as kept. It also does if the
function can store the pointer behind another argument.

A program may contain a function that C code could call, with a parameter that is a raw pointer or an integer of 64
bits. The links passed to `@noescape` functions then count as kept too (*preview*), except for those of the standard
library. This is only a precaution: a function that calls back must still not be declared `@noescape`, because the
compiler assumes that the call runs no code of the program and destroys none of its objects.

## FFI-safe types

These types can be parameters and results of foreign functions:

| oof type | C type |
|---|---|
| `u1` | `_Bool` |
| `char` | `char` |
| `u8`, `u16`, `u32`, `u64` | `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t` |
| `i8`, `i16`, `i32`, `i64` | `int8_t`, `int16_t`, `int32_t`, `int64_t` |
| `usize`, `isize` | `size_t`, `ptrdiff_t` |
| `f32`, `f64` | `float`, `double` |
| `#T`, `#mut T` | `const T *`, `T *` |
| `#own T` | `T *` to memory that the oof program must free |

All others are not: links, owners, optionals, slices, arrays, structs, enums and function types. Pass a raw pointer to
them instead.

### Links behind raw pointers

A foreign function cannot be declared with a type through which it could overwrite a link or slice, such as `#mut &T`,
`#mut ?&T` or `#mut []T`. The program counts the links to an object to know when it may be destroyed, and C code cannot
count the ones it stores. Declare a raw pointer in place of the link, and make the link in `unsafe` code after the call:

```oof
use std.io

struct Item(u32 id)

extern "C" {
    // void *memcpy(void *, const void *, size_t), here for one pointer
    #mut #Item memcpy(#mut #Item target, ##Item source, usize n)
}

u8 main() {
    item := Item(7)
    source := &item as #Item
    mut found := 0usize as #Item
    discard unsafe memcpy(&mut found as #mut #Item, &source as ##Item, sizeof(#Item))
    link := unsafe &*found
    io::println(f"{link.id}")
    0
}
```

```text
7
```

The compiler looks for links and slices behind every writable pointer, link, slice and owner in the type, also inside
arrays, tuples, growable arrays, optionals, `Result`, `ext` types and the fields of structs:

| Declared type | |
|---|---|
| `#mut [&T; 2]`, `#mut (&T, u8)`, `#mut *?&T`, `#&mut ?&T` | rejected |
| `#S` for `struct S(#mut ?&T at)` | rejected: the pointer in the field leads to a link |
| `#mut S` for `struct S(?&T at, u32 n)` | allowed: C code may write `n`, but must not store a link |
| `#mut S` for `struct S(?&T at)` | rejected: there is nothing but links to write |
| `#&T` | allowed: C code only reads the link |
| `#own ?&T` as a parameter | allowed: the program gives the memory away, for example to free it |

What C code must not do with a struct that has links among its fields is listed under the [obligations of `unsafe`
code](../unsafe.md#obligations-towards-hybrid-borrow-checking).

In place of a slice, declare a struct with the pointer and the length that C code writes: `#mut Span` for
`struct Span(#u8 data, usize len)`. A function like `qsort` that only exchanges links with each other takes `#mut u8`:
convert the pointer with `&mut links as #mut [&T; 2] as #mut u8`.

The same rule holds for the function types that C code gets or gives, because C code may call the function, or the
program may call one of C code. These have a second rule: no parameter, result or error is a link or slice, or has one
stored in it (`?&T`, `(&T, u8)`, a struct with a link). A function gives up the links it gets, and nobody counted a link
that comes from C code. Use a raw pointer, and make the link inside of the function:

```oof
use std.io

struct Item(u32 id)

struct Handler(unsafe fn u0 (#Item) run)

unsafe u0 show(#Item p) {
    item := unsafe &*p
    io::println(f"{item.id}")
}

u8 main() {
    handler := Handler(show)
    _address := unsafe *(&handler as #Handler as #usize)       // to give to C code; with `&Item`: an error
    0
}
```

C libraries often take a pointer to *user data*, which they only hand back to a callback. If the data has functions with
links in their types, declare that pointer as `#mut u8`, for the callback as well. Convert it with `as #mut u8` when you
pass it, and back in the callback:

```oof
use std.io

struct Event(i32 code)

struct App(u32 n, fn u0 (&Event) on_event)

extern "C" {
    u0 set_user_data(#mut u8 data)          // not `#mut App`: C code could call `on_event`
}

u0 show(&Event e) { io::println(f"event {e.code}") }

// C code calls this with the user data
unsafe u0 fire(#mut u8 data) {
    app := unsafe &*(data as #mut App)
    event := Event(3)
    on_event := app.on_event
    on_event(&event)
}

u8 main() {
    mut app := App(1, show)
    unsafe fire(&mut app as #mut App as #mut u8)
    0
}
```

```text
event 3
```

Function types are checked in declarations (`#fn u0 (#mut T)`), and where a raw pointer to a function pointer, or to a
struct with one, is converted to a pointer to other data (`#usize`, `##u8`, `#CStruct`) or the other way round. Generic
code is checked for each instance. Conversions to `usize` and to pointers to bytes or other numbers smaller than an
address (`#u8`) are not checked, so a program can compare such pointers and free their memory. Neither are conversions
between pointers to the same functions at the same place, such as from an array of handlers to its first one.

**Structs.** A struct is stored like the same struct in C ([Layout](structs.md#layout)), so C code can work with it
through a pointer:

```oof
use std.io

@copy
struct Pair(i32 first, i32 second)

extern "C" {
    @noescape #mut u8 memset(#mut u8 target, i32 value, usize n)
}

u8 main() {
    mut p := Pair(1, 2)
    discard unsafe memset(&mut p as #mut Pair as #mut u8, 0, sizeof(Pair))
    io::println(f"{p.first} {p.second}")
    0
}
```

```text
0 0
```

**Text.** C expects a zero byte at the end of a text. String literals have one
([String literals](../lexical/literals.md#string-literals)), so `"text" as #char` can be passed. A text that was put
together by the program has none, unless the program adds it: `s.push('\0')`.

**Memory.** Memory that C code allocated must be freed by the matching C function. No oof owner frees it. `#own T` makes
the compiler watch this: a value of this type must be used up, for example by passing it to `free`.

```oof
use std.io

extern "C" {
    #own u8 malloc(usize size)
    u0 free(#own u8 p)
}

u8 main() {
    p := unsafe malloc(4)
    unsafe free(p)                     // without this line, the compiler reports `p`
    io::println("done")
    0
}
```

```text
done
```

## Raw pointers across the boundary

Making a raw pointer from a link is safe. The risk begins where the pointer is used, and C code uses it unseen:

- A raw pointer does not keep its target alive. The program must make sure that the memory is valid for as long as the
  C code uses it.
- C code may write the lengths, links, owners and pointers in this memory only while a foreign function is being
  called, not from another thread at any time.

All obligations are listed in [Unsafe code and FFI](../unsafe.md#obligations-towards-hybrid-borrow-checking).
