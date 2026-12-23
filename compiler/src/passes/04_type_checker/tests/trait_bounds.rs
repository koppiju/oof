//! Supertraits (`trait Ord2: Eq2`) and bounds on the parameters of generic traits (`trait Show[T: Fmt]`).

use super::*;

/// `Same` (an equality) and `Order`, which requires it; `P` implements both.
const ORDER: &str = "trait Same { u1 .same(&Self o) }\n\
    trait Order: Same { u1 .before(&Self o)\n u1 .at_most(&Self o) { this.before(o) || this.same(o) } }\n\
    @copy struct P(u32 v)\n\
    impl Same for P { u1 .same(&P o) { this.v == o.v } }\n\
    impl Order for P { u1 .before(&P o) { this.v < o.v } }\n";

#[test]
fn a_bound_includes_the_supertraits() {
    ok(&format!("{ORDER}u1 eq_or_less[T: Order](&T a, &T b) {{ a.same(b) || a.before(b) }}\n\
                 u8 main() {{ x := P(1)\n y := P(2)\n eq_or_less(&x, &y) as u8 }}"));
}

#[test]
fn provided_functions_use_the_supertraits_through_self() {
    let t = ok(&format!("{ORDER}u8 main() {{ x := P(1)\n a := x.at_most(&x)\n 0 }}"));
    assert_eq!(local_ty(&t, "a"), "u1");
}

#[test]
fn supertraits_are_transitive() {
    ok(&format!("{ORDER}trait Sorted: Order {{ u1 .first() }}\n\
                 impl Sorted for P {{ u1 .first() {{ this.v == 0 }} }}\n\
                 u1 f[T: Sorted](&T a) {{ a.first() && a.same(a) }}\nu8 main() {{ 0 }}"));
}

#[test]
fn an_impl_needs_the_impls_of_the_supertraits() {
    let src = "trait Same { u1 .same(&Self o) }\ntrait Order: Same { u1 .before(&Self o) }\n@copy struct P(u32 v)\n\
               impl Order for P { u1 .before(&P o) { this.v < o.v } }\nu8 main() { 0 }";
    err_labeled(src, "`P` implements `Order` but not its supertrait `Same`", &["`Order` requires `Same` here"]);
    assert!(error_with(src, "not its supertrait").hints().iter().any(|h| h.contains("impl Same for P")));
}

#[test]
fn a_generic_impl_meets_the_supertraits_through_its_bounds() {
    ok("trait Same { u1 .same(&Self o) }\ntrait Order: Same { u1 .before(&Self o) }\n\
        @copy struct W[T](T v)\n\
        impl Same for W[T: Same] { u1 .same(&W[T] o) { this.v.same(&o.v) } }\n\
        impl Order for W[T: Order] { u1 .before(&W[T] o) { this.v.before(&o.v) } }\nu8 main() { 0 }");
}

#[test]
fn supertraits_cannot_form_a_cycle() {
    let src = "trait A: B { u0 .a() }\ntrait B: A { u0 .b() }\nu8 main() { 0 }";
    err_labeled(src, "the trait `A` is its own supertrait", &["`A` requires `B` here", "`B` requires `A` here"]);
    let (_, diags) = check(src);
    assert_eq!(diags.errors().filter(|d| d.msg.contains("own supertrait")).count(), 1);
    err("trait C: C { u0 .c() }\nu8 main() { 0 }", "the trait `C` is its own supertrait");
}

#[test]
fn supertraits_name_traits() {
    err("struct S(u8 v)\ntrait T: S { u0 .t() }\nu8 main() { 0 }", "`S` is not a trait");
    err("trait G[X] { X .g() }\ntrait T: G { u0 .t() }\nu8 main() { 0 }", "takes 1 type argument(s), but 0 are given");
    err("trait T: Eq[u8] { u0 .t() }\nu8 main() { 0 }", "takes 0 type argument(s), but 1 are given");
    err("trait T: Iterable[u32] { u0 .t() }\nu8 main() { 0 }", "cannot be a supertrait yet");
}

/// `Source[T]`, a generic trait, and `Counted` and `Pair[A, B]`, which require it with arguments; `Down` implements
/// all of them.
const SOURCE: &str = "trait Source[T] { ?T mut.pull() }\n\
    trait Counted: Source[u32] { u32 .total()\n u32 mut.drain() { mut u32 s = 0\n while some(x) = this.pull() { s += x }\n s } }\n\
    trait Pair[A, B]: Source[A] { ?A mut.first() { this.pull() } }\n\
    struct Down(u32 n)\n\
    impl Source[u32] for Down { ?u32 mut.pull() { if this.n == 0 { return none }\n this.n -= 1\n this.n } }\n\
    impl Counted for Down { u32 .total() { 1 } }\n\
    impl Pair[u32, u8] for Down {}\n";

#[test]
fn generic_supertraits_substitute_the_trait_parameters() {
    let t = ok(&format!("{SOURCE}u8 main() {{ mut d := Down(3)\n a := d.drain()\n b := d.first()\n 0 }}"));
    assert_eq!(local_ty(&t, "a"), "u32");
    assert_eq!(local_ty(&t, "b"), "?u32");
}

#[test]
fn a_bound_reaches_the_members_of_a_generic_supertrait() {
    let t = ok(&format!(
        "{SOURCE}trait Tally: Counted {{ }}\nimpl Tally for Down {{ }}\n\
         ?u32 next[C: Tally](&mut C c) {{ x := c.pull()\n x }}\nu8 main() {{ mut d := Down(1)\n discard next(&mut d)\n 0 }}"
    ));
    assert!(t.main.is_some());
}

#[test]
fn an_impl_needs_the_generic_supertrait_with_the_substituted_arguments() {
    let src = "trait Source[T] { ?T mut.pull() }\ntrait Counted: Source[u32] { u32 .total() }\nstruct Up(u8 n)\n\
               impl Source[u8] for Up { ?u8 mut.pull() { none } }\nimpl Counted for Up { u32 .total() { 1 } }\nu8 main() { 0 }";
    err_labeled(src, "`Up` implements `Counted` but not its supertrait `Source[u32]`", &["`Counted` requires `Source[u32]` here"]);
    let src = "trait Labeled[T: Fmt] { T .label() }\nstruct O(u8 v)\ntrait Tag[X]: Labeled[X] { }\nu8 main() { 0 }";
    err(src, "the argument `X` of `Labeled` does not implement `Fmt`");
}

/// `Show[T: Fmt]` formats its argument type in a provided function.
const SHOW: &str = "trait Show[T: Fmt] { T .item()\n u0 .show() { io::println(f\"{this.item()}\") } }\n";

#[test]
fn trait_parameters_can_be_used_through_their_bounds() {
    ok(&format!("use std.io\n{SHOW}struct Log(u32 n)\nimpl Show[u32] for Log {{ u32 .item() {{ this.n }} }}\n\
                 u8 main() {{ Log(3).show()\n 0 }}"));
}

#[test]
fn impl_arguments_must_satisfy_the_trait_parameter_bounds() {
    let src = format!("use std.io\n{SHOW}struct Opaque(u32 n)\nstruct Log(u32 n)\n\
                       impl Show[Opaque] for Log {{ Opaque .item() {{ Opaque(this.n) }} }}\nu8 main() {{ 0 }}");
    err_labeled(&src, "the argument `Opaque` of `Show` does not implement `Fmt`", &["bounds its parameter `T` here"]);
}

#[test]
fn trait_parameter_bounds_include_the_supertraits() {
    ok(&format!("{ORDER}trait Pick[T: Order] {{ T .a()\n u1 .same_twice() {{ this.a().same(&this.a()) }} }}\n\
                 struct Two(P p)\nimpl Pick[P] for Two {{ P .a() {{ this.p }} }}\nu8 main() {{ 0 }}"));
}
