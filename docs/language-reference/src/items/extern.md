# `extern`

An `extern` block declares functions that are implemented outside of oof, usually in C, and called through the
platform's C calling convention.

```text
extern_block  = "extern" string_literal "{" { extern_member } "}" ;
extern_member = { attribute } [ "pub" ] type identifier "(" [ params ] ")" terminator ;
```

```oof
extern "C" {
    pub usize strlen(#char s)
    pub #mut u8 malloc(usize size)
    pub u0 free(#mut u8 p)
    pub i32 puts(#char s)
}
```

## Rules

1. The string literal names the ABI. The only supported ABI is `"C"`, the C calling convention of the target
   platform.
2. Members are declarations without a body. They end with `;` or at the end of the line.
3. The name of an extern function is its symbol name: it is not mangled. Two extern functions with the same name in
   one program must have the same signature. Extern functions cannot be overloaded. The signature describes the
   function's ABI in oof types and need not spell its C declaration (`#char malloc(usize)` for C's
   `void *malloc(size_t)`): the generated C code declares the function under a private name bound to the symbol, so
   it never conflicts with the declarations of the C headers the runtime includes (*since 0.0.7*).
4. Extern functions are private unless marked `pub`. `pub` on the `extern` block itself is not allowed.
5. Extern functions are implicitly [`unsafe`](functions.md#unsafe-functions). Every call needs an unsafe context.
   The compiler cannot verify the foreign implementation, so the caller must uphold its contract.
6. Extern functions cannot have an error clause, generic parameters, or `mut` parameters.
7. Parameter and return types must be *FFI-safe*. Only `u0` (C's `void`) and `never` (a `void` function that does
   not return, C's `_Noreturn`) are allowed as return types besides those.

The C standard library is always linked. Other libraries are linked as configured: on the compiler command line
with `--link-lib <name>` and `--link-search <dir>`, or, in a `poof` package, in the `[native]` table of its
`poof.toml`, which also applies to every program that depends on the package (*preview*).

## `@noescape`

*Since 0.0.8.* By default a raw pointer passed to a foreign function may be kept by it, for example stored in a C
data structure and returned later, so a link converted to that pointer *escapes*: hybrid borrow checking must assume
that a link to the pointer's target may be created again later, and keeps the [lifetime check](../hbc/lifetime.md)
of the target (see [Unsafe code and FFI](../unsafe.md#obligations-towards-hybrid-borrow-checking)). Most C functions
use their pointer arguments only while they run (`read`, `write`, `memcmp`, `stat`). Declaring such a function
`@noescape` tells the compiler so:

```oof
extern "C" {
    @noescape isize read(i32 fd, #mut u8 buf, usize len)
}

usize fill([]mut u8 buf) {
    unsafe read(0, buf as #mut u8, buf.len) as usize   // the link `buf` does not escape: no runtime check
}
```

A raw pointer whose only uses are as arguments of `@noescape` functions, as operands of comparisons, or as the
operand of a conversion into another such pointer (`(s as #char) as #u8`) gives no access to its target after the
call, so the link it was made from does not escape, and the conversion records no exposure. A call of a
`@noescape` function also destroys nothing of the program, so links held across it need no count.

*Since 0.0.16 (preview)* such a pointer may also be copied into another pointer variable and travel in a tuple of
pointers and numbers on its way to the call:

```oof
extern "C" {
    @noescape i32 memcmp(#u8 a, #u8 b, usize n)
}

u1 same([]u8 a, []u8 b) {
    k, d := (a as #u8, b as #u8)                    // a pair of pointers, taken apart again
    a.len == b.len && unsafe memcmp(k, d, a.len) == 0   // the links `a` and `b` do not escape
}
```

The variables and tuples it passes through must themselves be used in these ways only: a pointer that is also
dereferenced, a tuple that is linked, written in parts or passed to a function of the program, and a pointer that
is a parameter give access to the target again, and the link escapes as before.

`@noescape` is a promise of the programmer, like every `extern` declaration: the foreign function must neither keep
a pointer argument (or one derived from it) after it returns nor return it, and must not call back into oof code. A
function that does, such as `strchr` (which returns a pointer into its argument), `pthread_create` (which hands its
argument to a new thread) or `qsort` (which calls a comparison function), must not be declared `@noescape`.
`@noescape` on a function that is not foreign is an error: what oof code does with a pointer is analysed.

## FFI-safe types

| oof type | C type |
|---|---|
| `u1` | `_Bool` |
| `char` | `char` |
| `u8`, `u16`, `u32`, `u64` | `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t` |
| `i8`, `i16`, `i32`, `i64` | `int8_t`, `int16_t`, `int32_t`, `int64_t` |
| `usize`, `isize` | `size_t`, `ptrdiff_t` |
| `f32`, `f64` | `float`, `double` |
| `#T`, `#mut T` (for any `T`) | `const T*`, `T*` |
| `#own T` (*since 0.0.7*) | `T*`, whose memory the oof side owns: `#own u8 malloc(usize)`, `u0 free(#own u8)` |

All other types are not FFI-safe. This includes links `&T`, owners `*T`, optionals, slices, buffers, arrays,
structs, enums, function pointers, and enum sets. A struct can be passed by raw pointer (`#Point`), since its
[layout](structs.md#layout) is that of the equivalent C struct — also if it stores links or owners, which are single
pointers in memory ([Runtime checks](../hbc/runtime-checks.md#where-the-metadata-lives)): C code can read and follow
them. Links and owners themselves carry guarantees and, depending on the program, bookkeeping
(see [Memory safety](../hbc/index.md)) that foreign code cannot maintain. Pass raw pointers instead and convert
explicitly:

```oof
extern "C" {
    usize strlen(#char s)
}

usize c_length([]char s) {
    unsafe strlen(s as #char)     // a slice link converts to a raw pointer to its first element
}
```

A string literal is followed in memory by a zero byte (see [Literals](../lexical/literals.md#string-literals)), so
`"text" as #char` is a valid C string. A slice from another source is zero-terminated only if the program put a
zero byte after it.

## Raw pointers across the boundary

Calls to extern functions are opaque to the compiler. A raw pointer passed to C may be stored and read by the foreign
code at any time; sequence handles, links, owners and pointers in the memory it reaches may be written only during
calls of foreign functions ([obligation 11](../unsafe.md#obligations-towards-hybrid-borrow-checking)). It carries no
ownership and keeps nothing alive. The program must ensure that the
memory stays valid as long as the foreign code uses it. Converting a link to a raw pointer is safe. The obligations
arise when the raw pointer is dereferenced, or handed to code that dereferences it. See
[Unsafe code and FFI](../unsafe.md).

Memory allocated by foreign code (for example with `malloc`) is not owned by any oof owner. It must be released by
the matching foreign function.

> **Status:** C variadic functions (such as `printf`), passing structs by value, declaring oof functions
> callable *from* C (exporting symbols), and extern global variables are not part of the language yet.
