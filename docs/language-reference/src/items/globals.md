# Global variables

```text
global_decl = [ "mut" | "smu" ] type identifier "=" const_expr terminator ;
```

A global variable is declared at module level like a local variable with an explicit type, without a keyword
(*since 0.0.2*; 0.0.1 wrote `static` in front). It exists for the whole execution of the program (or, with `@tls`,
of each thread):

```oof
u32 MAX_USERS = 1_000
pub f64 TAU = 6.283185307179586
[u8; 4] MAGIC = [0x7f, 'E' as u8, 'L' as u8, 'F' as u8]
[]char GREETING = "hello"

@tls
mut u64 request_count = 0
```

## Rules

1. A module-level item that starts with a type is a global variable if the name is followed by `=`, and a function
   if it is followed by `(` or by type parameters `[`. `static` is a reserved word; writing it in front of a global
   variable is an error that suggests removing it.
2. The type must be written explicitly. The shorthand `name := e` is not allowed. The type must not be `u0`.
3. Every global variable has an initializer, which must be a [constant expression](#constant-expressions).
4. A global variable is immutable unless declared `mut` or `smu`. **Every mutable global variable must be either
   `@tls` (thread-local) or `smu`** (shared-mutable, accessed in `lock` blocks; see [Concurrency](../concurrency.md)):

   ```oof
   mut u32 counter = 0         // error: a mutable global variable must be `@tls` or `smu`
   smu u32 hits = 0            // ok: lock hits as mut h { h += 1 }
   ```
5. A global variable is never moved-out or uninitialized. Moving out of a global is a compile error. A global of an
   optional type can be emptied by assigning `none` or with `replace`.
6. Immutable global variables are placed in read-only storage. Linking to them with `&` is always allowed and
   yields a link that is valid for the whole execution.

## `@tls`

A global variable marked `@tls` (*thread-local storage*) has one instance per thread. Each instance is
initialized with the declared constant when its thread starts. Code running in a thread accesses the instance of
that thread.

- Reads and writes of a `@tls` variable from safe code are allowed. Since no other thread can access the instance,
  no data race is possible.
- A link to a `@tls` variable is valid only on the thread that created it. Passing such a link to another thread is
  prevented by the rules in [Concurrency](../concurrency.md).
- A `@tls` variable may have a move type, for example `?*Node`, which is initialized with `none` and assigned at
  run time. The values held by a thread's `@tls` variables are destroyed when the thread terminates normally. Within
  a module this happens in reverse declaration order, and the order between modules is unspecified. For the main
  thread this happens after `main` returns. A panic aborts the process without destroying anything.

```oof
@tls
mut ?*Cache cache = none

u0 reset_cache() {
    cache = some(new Cache())      // the previous cache, if any, is destroyed
    request_count += 1
}
```

Links to and accesses of `@tls` variables are subject to the same memory-safety rules as accesses to locals
(see [Memory safety](../hbc/index.md)).

## Constant expressions

A *constant expression* is evaluated by the compiler. It is used for global initializers, enum discriminants, and
array lengths. A constant expression is one of:

- a literal (integer, floating point, character, boolean, string), `none`,
- the name of another immutable, non-`@tls` global variable, or a link `&G` to one,
- an enum variant without payload, or an error id,
- a unary or binary operator applied to constant operands (except assignment operators), or a conversion
  `c as T` between primitive types or from an enum to an integer,
- `sizeof(T)`,
- an array literal `[c1, ..., cn]` or repetition `[c; N]` of constant elements,
- `some(c)`,
- a call of a struct's field-wise constructor or a payload-carrying enum variant with constant arguments, if the
  resulting type has no destructor and contains no owner,
- a block `{ c }` containing only a constant expression.

Function calls (other than the constructors above), `new`, reads of mutable or `@tls` globals, and `unsafe` are
not allowed. An integer overflow, a division by zero, or an out-of-range conversion of a literal during
evaluation is a compile error.

The initializers of global variables can refer to each other in any order, but not cyclically:

```oof
u32 A = B + 1
u32 B = 2           // ok, A = 3
u32 C = D
u32 D = C           // error: cyclic initialization of `C` and `D`
u32 E = compute()   // error: function calls are not constant expressions
```

*Note:* a future version will allow non-constant initializers, evaluated before `main`.

## Program initialization

Global variables (except `@tls` ones) are initialized when the program is loaded, before any code runs. They
hold no owned objects, so they need no destruction. The main thread's `@tls` variables are initialized when the program
starts, and those of other threads when the thread starts. Then `main` is called.
