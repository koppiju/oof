//! Traits, trait impls, method resolution through traits, the orphan rule, `Eq`/`Ord` operators and `Clone`.

use super::*;
use crate::passes::resolver::{Library, load_source_with};

const SHAPE: &str = "trait Shape { f64 .area(); Self unit(); u1 .big() { this.area() > 10.0 } }\n\
                     @copy struct Sq(f64 s)\n";

#[test]
fn trait_impls_and_method_calls() {
    let t = ok(&format!(
        "{SHAPE}impl Shape for Sq {{ f64 .area() {{ this.s * this.s }} Self unit() {{ Sq(1.0) }} }}\n\
         u8 main() {{ q := Sq(2.0); a := q.area(); b := q.big(); u := Sq::unit(); c := Shape::area(&q); 0 }}"
    ));
    assert_eq!(local_ty(&t, "a"), "f64");
    assert_eq!(local_ty(&t, "b"), "u1");
    // trait calls are calls of the trait member with `Self` as type argument
    let calls = main_body(&t).exprs.iter().filter(|e| matches!(&e.kind, ExprKind::Call { ty_args, .. } if ty_args.len() == 1)).count();
    assert!(calls >= 4, "{calls}");
}

#[test]
fn impl_members_must_match_the_trait() {
    err(&format!("{SHAPE}impl Shape for Sq {{ f64 .area() {{ 1.0 }} }}\nu8 main() {{ 0 }}"), "missing `Sq unit()`");
    err(
        &format!("{SHAPE}impl Shape for Sq {{ i32 .area() {{ 1 }} Self unit() {{ Sq(1.0) }} }}\nu8 main() {{ 0 }}"),
        "the return types differ",
    );
    err(
        &format!("{SHAPE}impl Shape for Sq {{ f64 mut.area() {{ 1.0 }} Self unit() {{ Sq(1.0) }} }}\nu8 main() {{ 0 }}"),
        "different kind of function",
    );
    err(
        &format!("{SHAPE}impl Shape for Sq {{ f64 .area() {{ 1.0 }} Self unit() {{ Sq(1.0) }} u0 .extra() {{ }} }}\nu8 main() {{ 0 }}"),
        "`extra` is not a member of the trait `Shape`",
    );
    err(
        &format!("{SHAPE}impl Shape for Sq {{ pub f64 .area() {{ 1.0 }} Self unit() {{ Sq(1.0) }} }}\nu8 main() {{ 0 }}"),
        "`pub` is not allowed",
    );
}

#[test]
fn override_of_provided_functions() {
    ok(&format!(
        "{SHAPE}impl Shape for Sq {{ f64 .area() {{ 1.0 }} Self unit() {{ Sq(1.0) }} override u1 .big() {{ true }} }}\nu8 main() {{ 0 }}"
    ));
    err(
        &format!("{SHAPE}impl Shape for Sq {{ f64 .area() {{ 1.0 }} Self unit() {{ Sq(1.0) }} u1 .big() {{ true }} }}\nu8 main() {{ 0 }}"),
        "mark the redefinition `override`",
    );
    err(
        &format!("{SHAPE}impl Shape for Sq {{ override f64 .area() {{ 1.0 }} Self unit() {{ Sq(1.0) }} }}\nu8 main() {{ 0 }}"),
        "does not replace a provided function",
    );
}

#[test]
fn trait_declaration_rules() {
    err("trait T { u0 .f(); u0 .f(); }\nu8 main() { 0 }", "trait members cannot be overloaded");
    err("trait T { pub u0 .f(); }\nu8 main() { 0 }", "`pub` is not allowed here");
    err("trait T { }\nu0 f(T x) { }\nu8 main() { 0 }", "cannot be used as a type");
}

#[test]
fn method_resolution_prefers_inherent_methods_and_detects_ambiguity() {
    let src = "trait A { u8 .m(); }\ntrait B { u8 .m(); }\n@copy struct S(u8 v)\n\
               impl A for S { u8 .m() { 1 } }\nimpl B for S { u8 .m() { 2 } }\n";
    err(&format!("{src}u8 main() {{ S(0).m() }}"), "`m` is ambiguous");
    ok(&format!("{src}u8 main() {{ A::m(&S(0)) + B::m(&S(0)) }}"));
    // an inherent method wins over trait methods
    ok(&format!("{src}impl S {{ u8 .m() {{ 3 }} }}\nu8 main() {{ S(0).m() }}"));
    // through owners and links
    ok("trait A { u8 .m(); }\n@copy struct S(u8 v)\nimpl A for S { u8 .m() { this.v } }\nu8 main() { h := new S(1); l := &*h; h.m() + l.m() }");
}

#[test]
fn associated_trait_functions_through_types_and_parameters() {
    ok("trait Z { Self zero(); }\n@copy struct N(i32 v)\nimpl Z for N { Self zero() { N(0) } }\n\
        T make[T: Z]() { T::zero() }\nu8 main() { N a = make(); b := N::zero(); N c = Z::zero(); 0 }");
    err("trait Z { Self zero(); }\nu8 main() { x := Z::zero(); 0 }", "cannot infer the type argument `Self`");
}

#[test]
fn orphan_rule_and_conflicting_impls() {
    err("trait T { }\n@copy struct S()\nimpl T for S { }\nimpl T for S { }\nu8 main() { 0 }", "conflicting implementations of `T` for `S`");
    err(
        "trait T { }\n@copy struct B[X](X v)\nimpl T for B[X] { }\nimpl T for B[i32] { }\nu8 main() { 0 }",
        "conflicting implementations",
    );
    err("impl Ord for i32 { Ordering .cmp(&i32 o) { Ordering::Equal } }\nu8 main() { 0 }", "foreign trait `Ord` for the foreign type `i32`");
    // a generic trait with other declared arguments is another trait for the type; the same ones conflict
    let from = |arg: &str| format!("impl FromError[{arg}] for S {{ Self from_error({arg} e) {{ S() }} }}\n");
    let src = format!("@copy enum A(X)\n@copy enum B(Y)\n@copy struct S()\n{}{}u8 main() {{ 0 }}", from("A"), from("B"));
    ok(&src);
    let src = format!("@copy enum A(X)\n@copy struct S()\n{}{}u8 main() {{ 0 }}", from("A"), from("A"));
    err(&src, "conflicting implementations of `FromError[A]` for `S`");
    // a use that has only the type to go by cannot choose between several impls
    let iters = "@copy struct C(u32 n)\nimpl Iterator[u32] for C { ?u32 mut.next() { none } }\n\
                 impl Iterator[u8] for C { ?u8 mut.next() { none } }\n";
    err(
        &format!("{iters}u8 main() {{ for x in C(0) {{ u32 y = x }}\n 0 }}"),
        "`C` implements `Iterator` several times, so this use cannot tell which impl it means",
    );
    // a local trait may be implemented for any type
    ok("trait T { u8 .v(); }\nimpl T for i32 { u8 .v() { 1 } }\nimpl T for *u1 { u8 .v() { 2 } }\nu8 main() { 3.v() }");
}

#[test]
fn comparison_operators_use_eq_and_ord() {
    let src = "@copy struct P(i32 x)\n\
               impl Eq for P { u1 .eq(&P o) { this.x == o.x } }\n\
               impl Ord for P { Ordering .cmp(&P o) { if this.x < o.x { Ordering::Less } else { Ordering::Greater } } }\n\
               u8 main() { a := P(1) == P(2); b := P(1) < P(2); c := P(1) != P(2); 0 }";
    let t = ok(src);
    assert_eq!(local_ty(&t, "a"), "u1");
    err("@copy struct P(i32 x)\nu8 main() { a := P(1) == P(2); 0 }", "operator `==` cannot be applied");
    err("@copy enum C(A, B)\nimpl Eq for C { u1 .eq(&C o) { true } }\nu8 main() { 0 }", "implements `Eq` already");
}

#[test]
fn clone_and_copy() {
    ok("@impl(Clone) struct S(*i32 v, ?*S next)\nu8 main() { s := S(new 1, none); t := s.clone(); h := new 2; g := h.clone(); 0 }");
    err("struct N(*i32 v)\n@impl(Clone) struct S(N n)\nu8 main() { 0 }", "`@impl(Clone)` is not possible for `S`: field `n`");
    err("struct N(*i32 v)\nu8 main() { n := N(new 1); m := n.clone(); 0 }", "no method `clone`");
    err("@copy struct C(i32 v)\nimpl Clone for C { Self .clone() { C(1) } }\nu8 main() { 0 }", "copy type and cannot implement `Clone`");
    ok("@copy struct C(i32 v)\nu8 main() { a := C(1); b := a; c := a; 0 }");
    ok("@copy struct P(i32 x)\n@impl(Clone) struct C(P p, *P q, [P] r)\nu8 main() { c := C(P(1), new P(2), new [P]); d := c.clone(); 0 }");
    err("@copy struct C(i32 v)\nimpl Copy for C {}\nu8 main() { 0 }", "`Copy` cannot be implemented explicitly");
    err("struct C(i32 v)\nimpl Copy for C {}\nu8 main() { 0 }", "`Copy` cannot be implemented explicitly");
}

/// `@impl(Trait, ...)` asks the compiler to implement traits; it can implement `Clone`, `Fmt`, `Eq`, `Hash` and `Ord`
/// (`docs/language-reference/src/items/traits.md#impl-blocks`).
#[test]
fn impl_requests() {
    warn("@impl(Clone)\n@copy struct S(i32 v)\nu8 main() { 0 }", "`@impl(Clone)` is redundant: `S` is a copy type [every copy type implements `Copy` and `Clone`; hint: remove \
         `Clone` from `@impl`]");
    warn("@impl(Copy)\n@copy struct S(i32 v)\nu8 main() { 0 }", "`@impl(Copy)` is redundant");
    err("@impl(Copy)\nstruct C(i32 v)\nu8 main() { 0 }", "`Copy` cannot be requested with `@impl` [a type whose fields can all be copied is a copy type, unless it is declared \
         `@affine` or `@linear`; hint: write `@copy struct C` to make sure that it is one]");
    err("@impl(Affine)\nstruct C(i32 v)\nu8 main() { 0 }", "the compiler cannot implement `Affine` for `C` [only `Clone`, `Fmt`, `Eq`, `Hash`, `Ord` and the traits with a generator");
    // D143: `@impl(Eq)` compares the fields with `==`
    ok("@impl(Eq)\n@copy struct P(i32 x, u1 y)\nu8 main() { a := P(1, true) == P(1, true); 0 }");
    err("@impl(Clone, Nope)\nstruct C(i32 v)\nu8 main() { 0 }", "cannot find trait `Nope`");
    err("@copy struct P(i32 x)\n@impl(P)\nstruct C(i32 v)\nu8 main() { 0 }", "`P` is not a trait");
    err("@impl(Clone[i32])\nstruct C(i32 v)\nu8 main() { 0 }", "the arguments of `@impl` must be trait names");
    err("@impl\nstruct C(i32 v)\nu8 main() { 0 }", "`@impl` needs the traits to implement");
    err(
        "@impl(Clone)\nstruct C(*i32 v)\nimpl Clone for C { Self .clone() { C(new 1) } }\nu8 main() { 0 }",
        "`C` is declared `@impl(Clone)` and cannot implement `Clone` explicitly too",
    );
    err(
        "struct N(*i32 v)\n@impl(Clone)\nstruct C(i32 a, N n)\nu8 main() { 0 }",
        "`@impl(Clone)` is not possible for `C`: field `n` of type `N` does not implement `Clone`",
    );
    // a field of a move type that implements `Clone` itself
    ok("struct N(*i32 v)\nimpl Clone for N { Self .clone() { N(new 1) } }\n@impl(Clone)\nstruct C(N n)\n\
        u8 main() { c := C(N(new 1)); d := c.clone(); 0 }");
}

/// `@impl(Clone)` is an error for a type with a field that holds a link (D138), also inside optionals, arrays and
/// inline structs: the error is at the attribute and labels every such field.
#[test]
fn derived_clone_rejects_link_fields() {
    let node = "@impl(Clone)\nstruct Node(u32 value, ?*mut Node next, ?&mut Node prev)\nu8 main() { 0 }";
    let d = error_with(node, "`Clone` cannot be implemented for `Node`: it has fields that hold links");
    assert_eq!((d.span.lo, d.span.hi), (6, 11), "the error is at `Clone` in the attribute");
    assert!(d.hints().iter().any(|h| h.contains("implement `Clone` for `Node` by hand")), "{d:#?}");
    err_labeled(node, "it has fields that hold links", &["`prev` holds a link: `?&mut Node` stores `&mut Node`"]);
    err_labeled(
        "struct H(&i32 r)\n@impl(Clone)\nstruct O(i32 x, [H; 2] hs, []u8 bytes)\nu8 main() { 0 }",
        "`Clone` cannot be implemented for `O`",
        &["`hs` holds a link: `[H; 2]` stores `&i32`", "`bytes` holds a link (`[]u8`)"],
    );
    err("@impl(Clone)\nstruct R(&i32 r)\nu8 main() { 0 }", "`Clone` cannot be implemented for `R`");
    // owned objects are cloned by their own `Clone`
    ok("@impl(Clone)\nstruct L(i32 v, ?*L next)\nu8 main() { 0 }");
}

/// Derived `Fmt` (D156) writes optionals and owners of formattable types and links (shallowly, `&Node`), also a
/// doubly linked node; a field whose type has no `Fmt` stays an error, also inside an optional or owner. Optionals
/// implement `Fmt` when their payload does, so they can be written into a hole; `Clone` and `Eq` keep their rules.
#[test]
fn derived_fmt_through_optionals_owners_and_links() {
    let io = "use std.io\n";
    let node = "@impl(Fmt)\nstruct Node(u32 v, ?*mut Node next, ?&mut Node prev)\n";
    ok(&format!("{io}{node}u8 main() {{ n := Node(1, none, none); io::println(f\"{{n}} {{n:#}}\"); 0 }}"));
    ok(&format!("{io}struct P(i32 x)\n@impl(Fmt)\nstruct L(&P p, ?&mut P q, *u32 o)\nu8 main() {{ 0 }}"));
    ok(&format!("{io}u8 main() {{ ?u32 a = some(1); ?*i32 b = none; io::println(f\"{{a}} {{b:#}}\"); 0 }}"));
    err(
        "struct P(i32 x)\n@impl(Fmt)\nstruct C(?*P p)\nu8 main() { 0 }",
        "`@impl(Fmt)` is not possible for `C`: field `p` of type `?*P` does not implement `Fmt`",
    );
    err(&format!("{io}struct P(i32 x)\nu8 main() {{ ?P a = none; io::println(f\"{{a}}\"); 0 }}"), "cannot be formatted");
    err(
        "@impl(Fmt, Clone)\nstruct Node(u32 v, ?*mut Node next, ?&mut Node prev)\nu8 main() { 0 }",
        "`Clone` cannot be implemented for `Node`: it has fields that hold links",
    );
    // `Eq` keeps its rules: owners are not compared
    err("@impl(Fmt, Eq)\nstruct T(u32 v, ?*T left)\nu8 main() { 0 }", "field `left` of type `?*T` does not implement `Eq`");
}

/// `@impl(Tr)` on a generic type covers the instances whose fields implement `Tr`. A field that cannot implement it
/// for any type arguments is an error at the declaration; an instance that is not covered is explained at its use,
/// with labels at the request and the field, and never with a hint to add the `@impl` that is already there.
#[test]
fn derived_traits_of_generic_types() {
    let io = "use std.io\n";
    // the owner's `Vector`: a raw pointer is formatted as its address, so `@impl(Fmt)` covers every instance
    let vector = "@impl(Fmt) @linear\nstruct Vector[T](#own T buf, usize cap, usize len)\n";
    ok(&format!("{io}{vector}u8 main() {{ v := Vector[u32](unsafe 0usize as #own u32, 0, 0); io::println(v); buf, _, _ := v; ignore(buf); 0 }}"));
    // an owning raw pointer is never cloned: `Clone` would cover no instance
    let clone = "@impl(Clone) @linear\nstruct V[T](#own T buf)\nu8 main() { 0 }";
    err_labeled(
        clone,
        "`@impl(Clone)` is not possible for `V`: field `buf` of type `#own T` does not implement `Clone` for any type \
         arguments",
        &["`Clone` is requested here"],
    );
    let d = error_with(clone, "does not implement `Clone` for any type arguments");
    assert!(d.hints().iter().any(|h| h.contains("impl Clone for V[T: Clone] { Self .clone() { .. } }")), "{d:#?}");
    // an instance that the request does not cover
    let boxed = "@impl(Fmt, Eq, Clone)\nstruct Box[T](T x)\n@affine struct S(u32 v)\nu0 need_eq[T: Eq](T a) {}\n";
    let covers = "`@impl(Fmt)` of `Box` covers only the instances whose fields implement `Fmt`; field `x` of `Box[S]` has \
                  type `S`, which does not";
    let fmt = format!("{io}{boxed}u8 main() {{ io::println(Box(S(1))); 0 }}");
    err_labeled(&fmt, covers, &["`Box` asks for `Fmt` here", "field `x` is declared with type `T`"]);
    let d = error_with(&fmt, "a value of type `Box[S]` cannot be formatted");
    assert_eq!(d.hints(), ["implement `Fmt` for `S`"], "{d:#?}");
    let eq_covers = "`@impl(Eq)` of `Box` covers only the instances whose fields implement `Eq`";
    err(&format!("{boxed}u8 main() {{ b := Box(S(1)); c := b == b; 0 }}"), eq_covers);
    err(&format!("{boxed}u8 main() {{ need_eq(Box(S(1))); 0 }}"), eq_covers);
    err(&format!("{boxed}u8 main() {{ b := Box(S(1)); c := b.clone(); 0 }}"), "`@impl(Clone)` of `Box` covers only");
    // the innermost type to fix
    let nested = format!("{io}{boxed}u8 main() {{ io::println(Box(Box(S(1)))); 0 }}");
    assert_eq!(error_with(&nested, "cannot be formatted").hints(), ["implement `Fmt` for `S`"]);
    // the instances that are covered
    ok(&format!("{io}{boxed}u8 main() {{ b := Box[i32](3); io::println(b); c := b == b.clone(); need_eq(b); 0 }}"));
}

/// `@impl(Ord)` compares the fields lexicographically (enums: the variant first): every field must implement `Ord`,
/// the error labels the field and the request; `Ord` does not imply `Eq`, an explicit impl next to the request is an
/// error, and a generic type covers only the instances whose fields implement `Ord`.
#[test]
fn derived_ord() {
    let version = "@copy @impl(Ord)\nstruct V(u32 major, u32 minor)\n";
    ok(&format!("{version}u8 main() {{ a := V(1, 2); u1 b = a < V(1, 3) && a >= a; c := a.cmp(&a); d := a.max(V(0, 9)); 0 }}"));
    ok("@impl(Ord, Eq)\nenum E[T](N, S(T v))\nu8 main() { u1 b = E::S(1) > E[i32]::N && E::S(2) == E::S(2); 0 }");
    // nested: a field whose type is declared `@impl(Ord)` itself
    ok(&format!("{version}@impl(Ord)\nstruct R(V v, char c)\nu8 main() {{ u1 b = R(V(1, 2), 'a') < R(V(1, 2), 'b'); 0 }}"));
    err_labeled(
        "struct P(i32 x)\n@impl(Ord)\nstruct C(u32 a, P p)\nu8 main() { 0 }",
        "`@impl(Ord)` is not possible for `C`: field `p` of type `P` does not implement `Ord`",
        &["`Ord` is requested here"],
    );
    let d = error_with("@impl(Ord)\nstruct C(u32 a, *u32 o)\nu8 main() { 0 }", "field `o` of type `*u32` does not implement `Ord`");
    assert!(d.hints().iter().any(|h| h.contains("impl Ord for C { Ordering .cmp(&Self other) { .. } }")), "{d:#?}");
    assert!(d.notes.iter().any(|n| n.contains("declaration order (lexicographic order)")), "{d:#?}");
    err("@impl(Ord)\nenum E(A(*i32))\nu8 main() { 0 }", "payload 1 of variant `A` of type `*i32` does not implement `Ord`");
    // `Ord` does not imply `Eq`
    err(&format!("{version}u8 main() {{ u1 b = V(1, 2) == V(1, 2); 0 }}"), "operator `==` cannot be applied");
    err(
        &format!("use std.cmp\n{version}impl cmp::Ord for V {{ Ordering .cmp(&Self o) {{ Ordering::Equal }} }}\nu8 main() {{ 0 }}"),
        "`V` is declared `@impl(Ord)` and cannot implement `Ord` explicitly too",
    );
    let boxed = "@impl(Ord)\nstruct Box[T](T x)\nstruct S(u32 v)\n";
    ok(&format!("{boxed}u8 main() {{ u1 b = Box(1) < Box(2); 0 }}"));
    err(
        &format!("{boxed}u8 main() {{ u1 b = Box(S(1)) < Box(S(2)); 0 }}"),
        "`@impl(Ord)` of `Box` covers only the instances whose fields implement `Ord`",
    );
}

/// Arrays, growable arrays and slices (text among them) implement `Eq` and `Ord` when their elements do, like the
/// operators: records with text fields can request them, and text satisfies the bounds `T: Eq` and `T: Ord`. Explicit
/// impls for sequences are errors, and the derive error of a sequence field names the element type.
#[test]
fn sequences_implement_eq_and_ord() {
    let person = "@impl(Eq, Ord)\nstruct Person([char] name, u32 age)\n";
    ok(&format!(
        "{person}u8 main() {{ a := Person(\"ann\", 3); b := Person(\"bob\", 2); u1 x = a < b && a != b; c := a.cmp(&b); 0 }}"
    ));
    let generic = "u1 less[T: Ord](&T a, &T b) { *a < *b }\nu1 same[T: Eq](&T a, &T b) { *a == *b }\n";
    ok(&format!(
        "{generic}u8 main() {{ [char] s = \"a\"; [[]char] t = [\"x\"]; u1 a = less(&s, &s) && same(&t, &t); \
         u1 b = less(&[1, 2], &[1, 3]) && same(&[[1u8]], &[[1u8]]); 0 }}"
    ));
    // the elements decide
    err(&format!("{generic}struct P(i32 x)\nu8 main() {{ [P] p = []; u1 a = less(&p, &p); 0 }}"), "`[P]: Ord` is not satisfied");
    let d = error_with(
        "struct P(i32 x)\n@impl(Ord)\nstruct C([[P]] ps)\nu8 main() { 0 }",
        "field `ps` of type `[[P]]` does not implement `Ord`",
    );
    assert!(d.hints().iter().any(|h| h.starts_with("implement `Ord` for `P`,")), "{d:#?}");
    assert!(d.notes.iter().any(|n| n.contains("`[[P]]` is compared element by element, and `P` does not")), "{d:#?}");
    err(
        "use std.cmp\nstruct P(i32 x)\nimpl cmp::Eq for [P] { u1 .eq(&Self o) { true } }\nu8 main() { 0 }",
        "`[P]` cannot implement `Eq` explicitly",
    );
}

#[test]
fn replace_and_swap() {
    let t = ok("u8 main() { mut a := 1; mut b := 2; old := replace(&mut a, 5); swap(&mut a, &mut b); 0 }");
    assert_eq!(local_ty(&t, "old"), "i32");
    err_main("a := 1\nx := replace(&a, 2)", "must be a mutable link");
    err_main("mut a := 1\nx := replace(&mut a, true)", "mismatched types");
}

/// Trait and item errors name the declarations involved (D87).
#[test]
fn trait_and_item_errors_name_the_declarations() {
    let src = "trait Show {\n []char name(); }\n@copy struct P(i32 x)\nimpl Show for P {\n []char nmae() { \"p\" } }\n\
               u8 main() { 0 }";
    let d = error_with(src, "`nmae` is not a member of the trait `Show`");
    assert_eq!(d.labels_by_line(src), vec!["1: the trait `Show` is declared here"]);
    assert_eq!(d.hints(), vec!["a similar name exists: `name`"]);
    let src = "u32 f(u32 a, u1 a) { a }\nu8 main() { 0 }";
    let d = error_with(src, "duplicate parameter name `a`");
    assert_eq!(d.labels_by_line(src), vec!["1: `a` is first declared here"]);
    let src = "u8 main() {\n x := Shwo(1)\n 0 }\n@copy struct Show(i32 v)";
    let d = error_with(src, "cannot find function `Shwo`");
    assert_eq!(d.hints(), vec!["a similar name exists: `Show`"]);
    let src = "@copy struct Node(i32 v, Node next)\nu8 main() { 0 }";
    let d = error_with(src, "`Node` contains itself");
    assert!(d.hints()[0].contains("`*Node`"), "{:?}", d.hints());
}

/// The methods of a trait implemented for a slice type are found for slice receivers, and, like the methods the
/// standard library declares for slices, for arrays, growable arrays and string literals of its elements.
#[test]
fn trait_methods_apply_to_slices() {
    let size = "trait Size {\n usize .size()\n}\nimpl Size for []u8 {\n usize .size() { this.len }\n}\n";
    ok(&format!(
        "{size}u8 main() {{\n [u8; 3] a = [1, 2, 3]\n []u8 s = &a\n [u8] v = [4]\n n := s.size() + a.size() + v.size()\n 0\n}}"
    ));
    ok("use std.hash::{ Hash, Hasher }\nu8 main() {\n []char ab = \"ab\"\n mut h := Hasher()\n ab.hash(&mut h)\n \
        x := \"ab\".hash_code()\n 0\n}");
}

/// A method of a trait that is implemented for the receiver but not in scope is not found; the error names the trait
/// and its module, and its fix imports the trait after the last `use` item.
#[test]
fn methods_of_unimported_traits_are_named_with_the_import() {
    let src = "use std.hash\n\nu8 main() {\n x := 5u8\n h := x.hash_code()\n 0\n}\n";
    let d = error_with(src, "no method `hash_code` on type `u8`");
    assert!(d.notes.iter().any(|n| n.contains("the trait `Hash` of the module `std.hash`")), "{:#?}", d.notes);
    assert_eq!(d.hints(), vec!["import the trait: `use std.hash::{ Hash }`"]);
    let imported = fixed(src, "no method `hash_code`");
    assert!(imported.starts_with("use std.hash\nuse std.hash::{ Hash }\n\nu8 main()"), "{imported}");
    ok(&imported);
}

/// A method of a trait of a library module the program does not load, implemented there for the receiver, is named
/// with the import too (matched by the receiver's source form for a built-in type).
#[test]
fn methods_of_traits_of_unloaded_modules_are_named_with_the_import() {
    let src = "u8 main() {\n x := 5u8\n h := x.hash_code()\n 0\n}\n";
    assert_eq!(error_with(src, "no method `hash_code`").hints(), vec!["import the trait: `use std.hash::{ Hash }`"]);
    ok(&fixed(src, "no method `hash_code`"));
}

/// `Read` and `Write` are in the prelude (Q97): their methods need no `use`, and an explicit import stays valid.
#[test]
fn stream_traits_are_in_the_prelude() {
    let read = "use std.fs\nu8 main() {\n mut f := fs::File::open(\"a\")!!\n mut [u8] out = []\n f.read_to_end(&mut out)!!\n \
                f->close()\n 0\n}\n";
    ok(read);
    ok(&format!("use std.io::{{ Read }}\n{read}"));
    ok("use std.io\nu8 main() {\n mut out := io::stdout()\n out.write_text(\"hi\")!!\n 0\n}\n");
}

/// A type's own method wins over a trait method of the same name (Q97): `TcpStream::write_all` fails with
/// `NetErr`, `Write::write_all` with `IoErr`, so the call is deterministic and keeps the precise error type.
#[test]
fn inherent_methods_win_over_prelude_trait_methods() {
    let src = "use std.io\nstruct S(u32 n)\nimpl S {\n pub u0 mut.write_all([]u8 b) !io::ConsoleErr {}\n}\n\
               impl Write for S {\n usize mut.write([]u8 b) !io::ConsoleErr { b.len }\n}\n\
               u0 send(&mut S s, []u8 b) !io::ConsoleErr {\n s.write_all(b)!\n s.write_text(\"y\") catch {}\n}\n\
               u8 main() { 0 }\n";
    ok(src);
    // the trait's own methods fail with `IoErr`, which `ConsoleErr` does not contain
    let trait_only = src.replace(" s.write_text(\"y\") catch {}", " s.write_text(\"y\")!");
    err(&trait_only, "is not a subset of `ConsoleErr`");
}

/// The traits of unloaded modules are named only for the types their module implements them for: a type of the
/// program that happens to share the name of a library type is not one of them.
#[test]
fn traits_of_unloaded_modules_need_an_impl_for_the_receiver() {
    let src = "@copy struct File(u32 fd)\nu8 main() {\n f := File(1)\n mut [u8] out = []\n f.read_to_end(&mut out)\n 0\n}\n";
    let d = error_with(src, "no method `read_to_end` on type `File`");
    assert!(d.fixes.is_empty() && !d.notes.iter().any(|n| n.contains("std.io")), "{d:#?}");
}

/// The errors of the program `src` with the library module `std.probe` whose source is `module`.
fn errors_with_std_module(module: &str, src: &str) -> Vec<String> {
    let mut diags = Diags::default();
    let program = load_source_with(src, &Library::embedded().with_module("std.probe", module), &mut diags);
    check_program(&program, &mut diags);
    diags.errors().map(|d| d.msg.clone()).collect()
}

/// An inherent impl belongs to the module of its type. The exception: a module of `std` adds functions to a type of
/// `sal` that it re-exports (`File::open` in `std.fs`), but neither a constructor nor a destructor.
#[test]
fn inherent_impls_of_other_modules_types() {
    ok("use std.fs::{ File }\nu8 main() {\n f := File::create(\"a\")!!\n f->close()\n 0\n}\n");
    ok("use std.fs\nu8 main() {\n f := fs::File::append(\"a\")!!\n f->close()\n 0\n}\n");
    let foreign = "must be in the module that declares its type";
    err("use std.fs::{ File }\nimpl File { pub u0 touch() {} }\nu8 main() { 0 }", foreign);
    let program = "use std.probe::{ File }\nu8 main() { File::one() as u8 }\n";
    let probe = "pub use sal.fs::{ File }\nimpl File {\n    pub u32 one() { 1 }\n}\n";
    assert_eq!(errors_with_std_module(probe, program), Vec::<String>::new());
    // not re-exported
    let hidden = probe.replace("pub use", "use");
    assert!(errors_with_std_module(&hidden, "use std.probe\nu8 main() { 0 }").iter().any(|e| e.contains(foreign)));
    let ctor = probe.replace("pub u32 one() { 1 }", "pub Self init() { File::from_fd(0) }");
    let errors = errors_with_std_module(&ctor, "use std.probe\nu8 main() { 0 }");
    assert!(errors.contains(&"`init` of `File` must be declared in the module of the type".to_string()), "{errors:?}");
}

/// `@impl(Tr)` and an impl of `Tr` exclude each other for every trait that can be derived, also if the impl is only for some
/// instances: it would run for the others too.
#[test]
fn derived_and_explicit_impls_exclude_each_other() {
    for (tr, member) in [
        ("Fmt", "u0 .fmt(&mut Formatter out) {}"),
        ("Eq", "@pure u1 .eq(&Self other) { true }"),
        ("Hash", "u0 .hash(&mut Hasher h) {}"),
        ("Clone", "Self .clone() { loop {} }"),
        ("Ord", "@pure Ordering .cmp(&Self other) { Ordering::Less }"),
    ] {
        for (decl, covered) in [("@affine struct G[T](T x)", "G[T: Copy]"), ("@affine struct G[T](T x)", "G[u8]"), ("@affine enum G[T](A(T), B)", "G[T]")] {
            err(
                &format!(
                    "use std.cmp::Ordering\nuse std.hash::{{ Hash, Hasher }}\n@impl({tr})\n{decl}\n\
                     impl {tr} for {covered} {{ {member} }}\nu8 main() {{ 0 }}"
                ),
                &format!("is declared `@impl({tr})` and cannot implement `{tr}` explicitly too"),
            );
        }
    }
}

/// The function of an impl fails with the trait's errors or a part of them, however the trait's error type stores its
/// errors (`Mono::adapt_error_ty` converts them). One with other errors is rejected with both signatures.
#[test]
fn impl_functions_fail_with_a_part_of_the_errors_of_the_trait() {
    let with = |errors: &str| {
        format!(
            "struct S(u8 x)\nenum A(X, Y)\nenum B(Z([char]), W)\nenum C(V)\n\
             trait Tr {{ u8 .f() !A | B | u32 }}\nimpl Tr for S {{ u8 .f(){errors} {{ 1 }} }}\nu8 main() {{ 0 }}"
        )
    };
    for errors in ["", " !A", " !B", " !A | B", " !B | u32", " !u32 | B | A"] {
        ok(&with(errors));
    }
    for errors in [" !C", " !A | C", " !A | u8", " !u32"] {
        let d = format!("{:?}", error_with(&with(errors), "`f` does not match its declaration in `Tr`"));
        assert!(d.contains("its errors are not a part of the trait's"), "{errors}: {d}");
        assert!(d.contains("expected `u8 .f() !"), "{errors}: {d}");
    }
}
