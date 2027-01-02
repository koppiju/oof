//! Generic structs, enums, functions and impls: type parameters, type arguments, inference, bounds.

use super::*;

const PAIR: &str = "@copy struct Pair[A, B](A first, B second)\n";

/// The type arguments of the first call of a function named `name` in `main`.
fn call_ty_args(t: &Typed, name: &str, program_src: &str) -> Vec<String> {
    let _ = program_src;
    let b = main_body(t);
    b.exprs
        .iter()
        .find_map(|e| match &e.kind {
            ExprKind::Call { ty_args, .. } if !ty_args.is_empty() => Some(ty_args.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no generic call of {name}"))
        .iter()
        .map(|ty| ty_name(t, *ty))
        .collect()
}

#[test]
fn generic_structs_and_type_arguments() {
    let t = ok(&format!("{PAIR}u8 main() {{ Pair[u8, u1] p = Pair(1, true); q := Pair(2u16, 'c'); x := p.first; 0 }}"));
    assert_eq!(local_ty(&t, "x"), "u8");
    err(&format!("{PAIR}u8 main() {{ Pair[u8] p = Pair(1, true); 0 }}"), "`Pair` takes 2 type arguments but 1 given");
    err("@copy struct S(i32 x)\nu8 main() { S[i32] s = S(1); 0 }", "`S` does not take type arguments");
    err(&format!("{PAIR}u8 main() {{ Pair[u8, u1] p = Pair(true, 1); 0 }}"), "mismatched types");
}

#[test]
fn type_arguments_are_inferred_from_arguments_and_expected_type() {
    let src = "T id[T](T x) { x }\nu8 main() { u16 a = id(3); b := id(true); 0 }";
    let t = ok(src);
    assert_eq!(call_ty_args(&t, "id", src), vec!["u16"]);
    assert_eq!(local_ty(&t, "b"), "u1");
    // only the expected type determines `T`
    ok("@copy struct Box[T](?T v)\nimpl Box[T] { Self empty() { Box(none) } }\nu8 main() { Box[i32] b = Box::empty(); 0 }");
    err(
        "@copy struct Box[T](?T v)\nimpl Box[T] { Self empty() { Box(none) } }\nu8 main() { b := Box::empty(); 0 }",
        "cannot infer the type argument `T` of `Box::empty`",
    );
}

#[test]
fn explicit_type_arguments() {
    let src = "T id[T](T x) { x }\nu8 main() { a := id[u8](3); 0 }";
    let t = ok(src);
    assert_eq!(local_ty(&t, "a"), "u8");
    err("T id[T](T x) { x }\nu8 main() { a := id[u8, u1](3); 0 }", "`id` takes 1 type argument but 2 given");
    err("T id[T](T x) { x }\nu8 main() { a := id[u8](true); 0 }", "mismatched types");
    // a generic function as a value
    ok("T id[T](T x) { x }\nu8 main() { fn i32 (i32) f = id; g := id[u8]; 0 }");
}

/// `name[x]` is an index if `name` is a variable and type arguments if it names a function, type or variant (D70).
#[test]
fn brackets_after_a_name_depend_on_what_it_denotes() {
    // a local variable is indexed; it cannot take the name of the generic function `id` (D152)
    let t = ok("T id[T](T x) { x }\nu8 main() { ids := [1u8, 2]; i := 1usize; a := ids[i]; 0 }");
    assert_eq!(local_ty(&t, "a"), "u8");
    err("T id[T](T x) { x }\nu8 main() { id := [1u8, 2]; 0 }", "`id` is already the name of the function `id`");
    // a global array is indexed
    ok("[u8; 2] TABLE = [1, 2]\nu8 main() { a := TABLE[1]; 0 }");
    // a generic struct and a payload-free variant of a generic enum take type arguments
    let generic = "@copy struct P[T](T v)\n@copy enum M[T](Just(T), Nothing)\n";
    ok(&format!("{generic}u8 main() {{ p := P[u16](1); u16 v = p.v; m := M::Nothing[u32]; 0 }}"));
    err(&format!("{generic}u8 main() {{ p := P[u16](1); u8 v = p.v; 0 }}"), "mismatched types");
    // brackets after a function name must hold a type
    err("T id[T](T x) { x }\nu8 main() { a := id[x.y](3); 0 }", "expected a type: the brackets after `id` hold its type arguments");
    // a value given for a type parameter (D164)
    err("T id[T](T x) { x }\nu8 main() { a := id[1](3); 0 }", "`T` of `id` takes a type, but the value `1` is given");
}

#[test]
fn explicit_type_arguments_of_methods() {
    let t = ok("@copy struct S(u8 x)\nimpl S { T .pick[T](T v) { v } }\nu8 main() { s := S(1); a := s.pick[u16](2); 0 }");
    assert_eq!(local_ty(&t, "a"), "u16");
}

#[test]
fn type_parameters_are_opaque() {
    err("T add[T](T a, T b) { a + b }\nu8 main() { 0 }", "cannot be applied to values of type `T`");
    err("i32 f[T](T a) { a.x }\nu8 main() { 0 }", "no field `x` on type `T`");
    err("u0 f[T](T a) { a.go() }\nu8 main() { 0 }", "no method `go` on type `T`");
    err("u0 f[T, T](T a) { }\nu8 main() { 0 }", "declared more than once");
}

#[test]
fn bounds_allow_trait_functions_and_operators() {
    ok("u1 lt[T: Ord](&T a, &T b) { *a < *b }\nu1 eq[T: Eq](T a, T b) { a == b }\nu8 main() { x := lt(&1, &2); 0 }");
    ok("trait Named { u8 .name(); }\nu8 f[T: Named](&T x) { x.name() }\nu8 main() { 0 }");
    // `T: Copy` makes a parameter a copy type; `T: Clone` gives `clone`
    ok("T dup[T: Copy](T x) { y := x; x }\nT c[T: Clone](&T x) { x.clone() }\nu8 main() { 0 }");
    err("u0 f[T: Nope](T x) { }\nu8 main() { 0 }", "cannot find trait `Nope`");
    err("@copy struct S(i32 x)\nu0 f[T: S](T x) { }\nu8 main() { 0 }", "`S` is not a trait");
}

#[test]
fn bounds_are_checked_at_instantiation() {
    err(
        "@copy struct P(i32 x)\nu1 lt[T: Ord](&T a, &T b) { *a < *b }\nu8 main() { x := lt(&P(1), &P(2)); 0 }",
        "the trait bound `P: Ord` is not satisfied",
    );
    // in generic code, a type parameter must carry the bound itself
    err("u1 lt[T: Ord](&T a, &T b) { *a < *b }\nu1 f[U](&U a) { lt(a, a) }\nu8 main() { 0 }", "add the bound to the type parameter: `U: Ord`");
    err("@copy struct S[T: Ord](T v)\n@copy struct P(i32 x)\nu0 f(S[P] s) { }\nu8 main() { 0 }", "`P: Ord` is not satisfied");
}

#[test]
fn generic_enums_and_patterns() {
    let t = ok(
        "@copy enum Opt[T](No, Yes(T))\n\
         T get[T](Opt[T] o, T d) { match o { Opt::Yes(v) => v, Opt::No => d } }\n\
         u8 main() { a := get(Opt::Yes(3u8), 4); Opt[u1] n = Opt::No; b := get(n, true); 0 }",
    );
    assert_eq!(local_ty(&t, "a"), "u8");
    assert_eq!(local_ty(&t, "b"), "u1");
    err("@copy enum Opt[T](No, Yes(T))\nu8 main() { n := Opt::No; 0 }", "cannot infer the type argument `T` of `Opt`");
}

#[test]
fn generic_impls() {
    ok("@copy struct S[T](T v)\nimpl S[T] { &T .get() { &this.v } u0 mut.set(T v) { this.v = v } }\n\
        u8 main() { mut s := S(1u8); s.set(2); u8 x = *s.get(); 0 }");
    err("@copy struct S(i32 v)\nimpl[T] S { }\nu8 main() { 0 }", "`impl[..]` was removed");
    // a second inherent impl with a bound adds methods only for the instances that satisfy it
    err(
        "@copy struct S[T](T v)\nimpl S[T: Ord] { u1 .big(&T o) { this.v > *o } }\n@copy struct P(i32 x)\n\
         u8 main() { s := S(P(1)); x := s.big(&P(2)); 0 }",
        "`P: Ord` is not satisfied",
    );
}

/// The type parameters of a copy struct are implicitly bounded by `Copy`, so every instance is a copy type
/// (`docs/language-reference/src/types/generics.md`); other structs have no such bound.
#[test]
fn generic_structs_take_copy_types() {
    ok("@copy struct W[T](T v)\nu8 main() { a := W(1); b := a; c := a; 0 }");
    ok("@copy struct W[T](T v, &T r)\n@copy struct P(i32 x)\nu8 main() { p := P(1); a := W(P(2), &p); b := a; c := a; 0 }");
    let not_copy = "the trait bound `*i32: Copy` is not satisfied [the type arguments of the copy type `W` must be copy \
                    types; hint: remove `@copy` from `W` to allow type arguments that are not copy types]";
    err("@copy struct W[T](T v)\nu8 main() { W[*i32] a = W(new 1); 0 }", not_copy);
    err("@copy struct W[T](T v)\nu0 f(W[*i32] w) { }\nu8 main() { 0 }", not_copy);
    err("@affine struct C(i32 v)\n@copy struct W[T](T v)\nu8 main() { a := W(C(1)); 0 }", "the trait bound `C: Copy` is not satisfied");
    err("@copy struct W[T](*T v)\nu8 main() { 0 }", "field `v` of the copy type `W` has type `*T`, which is not a copy type");
    ok("struct B[T](T v)\nu8 main() { a := B(new 1); b := B(1); 0 }");
    // the bound is implied by struct types in the header of an impl and in function signatures
    ok("@copy struct W[T](T v)\nimpl W[T] { T .get() { this.v } }\nu8 main() { a := W(1); b := a.get(); c := a; 0 }");
    ok("@copy struct W[T](T v)\nT get[T](W[T] w) { x := w; w.v }\nu8 main() { b := get(W(1)); 0 }");
    // ... but not elsewhere
    err("@copy struct W[T](T v)\nu0 f[T](T t) { w := W(t) }\nu8 main() { 0 }", "add the bound to the type parameter: `T: Copy`");
}

#[test]
fn impl_headers_introduce_type_parameters() {
    // the names in type-argument positions that do not resolve are parameters (D122)
    ok("@copy struct P[A, B](A a, B b)\nimpl P[B, A] { B .first() { this.a } }\nu8 main() { p := P(1u8, true); u8 x = p.first(); 0 }");
    ok("@copy struct S[T](T v)\nimpl S[T: Ord] { u1 .big(&T o) { this.v > *o } }\nu8 main() { s := S(3); u1 b = s.big(&2); 0 }");
    // concrete arguments stay concrete
    ok("trait Tr { }\n@copy struct S[T](T v)\n@copy struct Point(i32 x)\nimpl Tr for S[i32] { }\nimpl Tr for S[Point] { }\nu8 main() { 0 }");
    // bounds at a visible type
    err(
        "@copy struct S[T](T v)\n@copy struct Point(i32 x)\nimpl S[Point: Eq] { }\nu8 main() { 0 }",
        "`Point` is not a type parameter of the impl: the name is visible here",
    );
}

#[test]
fn impl_parameter_close_to_a_type_is_reported() {
    let src = "@copy struct S[T](T v)\n@copy struct Point(i32 x)\nimpl S[Pont] { }\nu8 main() { 0 }";
    warn(src, "`Pont` is a new type parameter of the impl, but a type `Point` exists");
    let (_, diags) = check(src);
    let d = diags.list.iter().find(|d| d.msg.contains("`Pont`")).expect("the warning");
    assert_eq!(d.fixed(src), src.replace("S[Pont]", "S[Point]"));
}

#[test]
fn type_arguments_on_the_type_of_a_path() {
    let decl = "struct S[T](?T v)\nimpl S[T] { Self empty() { S(none) } S[U] other[U](&Self s) { S(none) } }\n";
    ok(&format!("{decl}u8 main() {{ a := S[u8]::empty(); b := S[u8]::other[i32](&a); S[i32] c = b; 0 }}"));
    // the type's arguments given twice: more type arguments than `empty` takes
    err(&format!("{decl}u8 main() {{ a := S[u8]::empty[u8](); 0 }}"), "`empty` takes 1 type argument but 2 given");
}

#[test]
fn impls_for_some_instances() {
    // functions of an impl of a concrete or partially concrete instance exist only for matching instances (D131)
    let decl = "@copy struct Node[T](T v)\nimpl Node[T] { T .get() { this.v } }\nimpl Node[u32] { u32 .twice() { this.v * 2 } }\n\
                @copy struct Pair[A, B](A a, B b)\nimpl Pair[T, u8] { u8 .small() { this.b } }\n";
    ok(&format!("{decl}u8 main() {{ n := Node(3u32)\n u32 a = n.get() + n.twice()\n p := Pair(true, 1u8)\n u8 s = p.small()\n 0 }}"));
    let d = error_with(
        &format!("{decl}u8 main() {{ n := Node(3i64)\n i64 x = n.twice()\n 0 }}"),
        "`twice` is not defined for `Node[i64]`",
    );
    assert!(d.labels.iter().any(|l| l.msg.contains("defined only for `Node[u32]`")), "{d:#?}");
    err(&format!("{decl}u8 main() {{ p := Pair(true, 1u16)\n u8 s = p.small()\n 0 }}"), "`small` is not defined for `Pair[u1, u16]`");
    // the same name in overlapping impls
    err_labeled(
        "@copy struct Node[T](T v)\nimpl Node[T] { u8 .f() { 1 } }\nimpl Node[u32] { u8 .f() { 2 } }\nu8 main() { 0 }",
        "`f` is defined twice for the instances that `Node[T]` and `Node[u32]` have in common",
        &["`f` is defined here, for `Node[T]`"],
    );
    // disjoint instances may share names
    ok("@copy struct Node[T](T v)\nimpl Node[u8] { u8 .f() { 1 } }\nimpl Node[u32] { u8 .f() { 2 } }\n\
        u8 main() { a := Node(1u8)\n b := Node(1u32)\n u8 x = a.f() + b.f()\n 0 }");
    // associated functions through the instance on the path
    ok("@copy struct Node[T](T v)\nimpl Node[u32] { Self one() { Node(1) } }\nu8 main() { n := Node[u32]::one()\n 0 }");
    err("@copy struct Node[T](T v)\nimpl Node[u32] { Self one() { Node(1) } }\nu8 main() { n := Node[i8]::one()\n 0 }",
        "`one` is not defined for `Node[i8]`");
}

/// A type argument that only an untyped literal argument determines takes the expected type of the call.
#[test]
fn literal_arguments_take_the_expected_type() {
    let src = "T id[T](T x) { x }\nu8 main() { u8 a = id(200)\n a }";
    let t = ok(src);
    assert_eq!(call_ty_args(&t, "id", src), vec!["u8"]);
    ok("use cix.arith\nuse cix.num::{int}\nT one_at[T: int](u32 n) { T x = arith::shl_wrap(1, n)\n x }\nu8 main() { 0 }");
    // a literal that does not fit the expected type is reported against it
    err("T id[T](T x) { x }\nu8 main() { u8 a = id(300)\n a }", "integer literal `300` does not fit in `u8`");
}

/// `T: Ord` does not include `Eq` (not a supertrait of `Ord`): `==` on `T` names the bounds and offers to add `Eq`
/// there, in a function or in the header of its `impl` block.
#[test]
fn ord_does_not_include_eq() {
    let src = "u1 same[T: Ord](T a, T b) { a == b }\nu8 main() { 0 }";
    let d = error_with(src, "operator `==` cannot be applied to values of type `T`");
    assert_eq!(d.labels_by_line(src), vec!["1: `T` is bounded by `Ord` here"]);
    assert!(d.notes.iter().any(|n| n.starts_with("`Ord` does not include `Eq`")), "{:?}", d.notes);
    ok(&d.fixed(src));
    let src = "pub struct Tree[T](T key)\nimpl Tree[T: Ord] {\n    pub u1 .has(T k) { k == this.key }\n}\nu8 main() { 0 }";
    let d = error_with(src, "operator `==` cannot be applied");
    assert!(d.fixed(src).contains("impl Tree[T: Ord + Eq]"), "{}", d.fixed(src));
}

/// The names of primitive types are reserved for every kind of type declaration.
#[test]
fn primitive_type_names_cannot_be_declared() {
    for (declaration, what) in [
        ("struct u8(u32 x)", "a struct"),
        ("enum char(A, B)", "an enum"),
        ("trait never { u32 .id() }", "a trait"),
        ("u0 f[u64](u32 x) { }", "a generic parameter"),
        ("use u32 as f64", "an alias"),
    ] {
        err(&format!("{declaration}\nu8 main() {{ 0 }}"), &format!("is a primitive type and cannot name {what}"));
    }
}
