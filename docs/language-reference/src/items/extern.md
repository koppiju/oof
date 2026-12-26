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

`@noescape` is a promise that the compiler cannot check. The function must not

- keep a pointer argument, or a pointer made from it, after it returns,
- store such a pointer in memory that another argument points to,
- return its argument as a number,
- copy an address out of the storage behind the argument to a place where the program can read it,
- call a function of the program.

So `@noescape` is wrong for

- `pthread_create`, which gives its argument to another thread,
- `strtol(#char s, #mut #char end, i32 base)`, which stores a pointer into `s` where `end` points,
- `memcpy`, if it copies storage that holds a link, an owner or another pointer: the program could make a second link
  from the copied bits, and nothing would count it,
- `qsort`, which calls a function of the program.

On a function written in oof the attribute is an error.

The function may return a pointer made from an argument, as `strchr` does (*preview*): if the result is or contains a raw
pointer, the compiler assumes that it was made from the arguments.

The promise saves the check only if the program uses the pointer, and a result with raw pointers, for nothing else. They may
be compared, converted to another raw pointer type, copied into a variable or put into a tuple, and a result may be
discarded. If one of them is dereferenced or passed to an oof function, the link counts as kept.

A program may contain a function with raw pointer parameters that C code could call. The links passed to `@noescape`
functions then count as kept too (*preview*). This is only a precaution: a function that calls back must still not be
declared `@noescape`, because the compiler assumes that the call runs no code of the program and destroys none of its
objects.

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
