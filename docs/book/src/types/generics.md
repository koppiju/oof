# Generics

> **Status:** not implemented yet.

Structs, enums, traits and functions can be parameterized over types. Type parameters are written in square brackets
after the name and may be constrained by traits:

```text
generic_params = "[" generic_param { "," generic_param } [ "," ] "]" ;
generic_param  = identifier [ ":" path { "+" path } ] ;     // type parameter with trait bounds
```

In an `impl`, the generic parameters follow the keyword: `impl[T] Pair[T, T] { ... }`. Type arguments are written
in square brackets after a type name (`Pair[u32, bool]`) and after `::` in expressions (`max::[u32]`).

```oof
struct Pair[A, B] { A first, B second }

T max[T: Ord](T a, T b) {
    if a > b { a } else { b }
}

Pair[u32, bool] p = Pair(1, true)
u32 m = max(3, 7)                // type arguments are inferred
u32 n = max::[u32](3, 7)         // or given explicitly
```

Generic items are compiled by monomorphization: each distinct instantiation is checked for memory safety and
compiled separately, so the [instrumentation report](../hbc/report.md) lists checks per instantiation.
