//! Affine and linear move types (D82b, D137, `docs/language-reference/src/ownership/lifecycle.md#destructors`):
//! provided destructors, the modifier `linear`, `@implicit` destructors and the marker `Affine`.

use super::*;

/// A struct or enum declared `@linear` gets an explicit, private, field-wise destructor.
#[test]
fn linear_types_get_a_provided_explicit_destructor() {
    let (t, own) =
        ok_own("@linear struct H(i32 fd, *i32 buf)\n@linear enum M(A, B(*i32))\nu8 main() { H::drop(H(1, new 2)); M::drop(M::A); 0 }");
    let provided: Vec<_> = t.structs.iter().filter(|(d, _)| own.contains(d)).filter_map(|(_, s)| s.destructor).collect();
    assert!(!provided.is_empty() && provided.iter().all(|d| d.provided && !d.implicit), "{provided:?}");
    assert!(t.enums.values().filter_map(|e| e.destructor).any(|d| d.provided && !d.implicit));
    // a written destructor replaces the provided one
    let (t, own) = ok_own("@linear struct H(i32 fd)\nimpl H { u0 drop(Self self) {} }\nu8 main() { H::drop(H(1)); 0 }");
    assert!(t.structs.iter().filter(|(d, _)| own.contains(d)).filter_map(|(_, s)| s.destructor).all(|d| !d.provided));
    // generic linear types: no implicit bound on their type parameters
    ok("@linear struct Box[T](T v)\nu8 main() { Box::drop(Box(thread::spawn { 1 })); 0 }");
}

/// The provided destructor destroys the fields implicitly in the declaring module, so they must be affine there.
#[test]
fn provided_destructors_need_affine_fields() {
    err_labeled(
        "@linear struct Inner(i32 v)\n@linear struct Outer(Inner a, i32 b)\nu8 main() { 0 }",
        "the provided destructor of `Outer` cannot destroy field `a` [`Outer` is linear: the compiler provides the \
         explicit destructor `Outer::drop`, which destroys every member implicitly; hint: write `u0 drop(Self self) \
         { .. }` in an `impl Outer` that consumes field `a`, unpacking it: `a, .. := self`]",
        &["field `a` has type `Inner`, which is linear"],
    );
    err("@linear struct P(Future[i32] p)\nu8 main() { 0 }", "the provided destructor of `P` cannot destroy field `p`");
    err("@linear enum E(A(Future[i32]))\nu8 main() { 0 }", "the provided destructor of `E` cannot destroy payload 1 of variant `A`");
    // fields affine in the module (a private `@implicit` destructor) are fine
    ok("@linear struct Inner(i32 v)\nimpl Inner { @implicit u0 drop(Self self) {} }\n@linear struct Outer(Inner a)\nu8 main() { 0 }");
    // a written destructor consumes the linear fields itself, also a single optional one by unpacking
    ok("@linear struct C(i32 v)\n@linear struct P(?C idle)\nimpl P { u0 drop(Self self) { idle, .. := self\n\
        if some(c) = idle { C::drop(c) } } }\nimpl C { u0 drop(Self self) {} }\nu8 main() { P::drop(P(none)); 0 }");
    // a written destructor consumes the linear fields itself
    ok("@linear struct Inner(i32 v)\n@linear struct Outer(Inner a)\nimpl Outer { u0 drop(Self self) { Inner::drop(self.a) } }\n\
        u8 main() { Outer::drop(Outer(Inner(1))); 0 }");
}

/// An affine type (no modifier) without a written destructor: every field (payload) must be affine everywhere; the
/// fix declares the type `@linear`.
#[test]
fn affine_types_without_destructor_need_affine_fields() {
    ok("struct N(i32 v, ?*N next, [*N] kids, &N l)\nenum T(Leaf, Node(*T, *T))\nu8 main() { 0 }");
    err_labeled(
        "@linear struct L(i32 v)\nstruct A(i32 x, L l, ?Future[u8] p)\nu8 main() { 0 }",
        "the values of `A` cannot be destroyed implicitly: field `l`, field `p` cannot [`A` is declared without \
         `@linear`, so it is affine: the compiler destroys its values implicitly, field by field, which needs every \
         member to be affine; hint: declare `A` `@linear` so that its values are consumed explicitly; hint: or keep \
         `A` affine with an `@implicit pub u0 drop(Self self) { .. }` in an `impl A` that consumes field `l`, field `p`",
        &["field `l` has type `L`, which is linear", "field `p` has type `?Future[u8]`, which is linear"],
    );
    assert_eq!(
        fixed("@linear struct L(i32 v)\nstruct A(L l)\nu8 main() { 0 }", "cannot be destroyed implicitly"),
        "@linear struct L(i32 v)\n@linear\nstruct A(L l)\nu8 main() { 0 }"
    );
    // D128: an owning raw pointer must be consumed by code the programmer writes
    err(
        "struct Buf(#own u8 data)\nu8 main() { 0 }",
        "an owning raw pointer `#own T` must be freed, passed on or given up with `ignore(p)` explicitly",
    );
    ok("@linear struct Buf(#own u8 data)\nimpl Buf { u0 drop(Self self) { ignore(self.data) } }\nu8 main() { 0 }");
    err_labeled(
        "@linear struct L(i32 v)\nimpl L { @implicit u0 drop(Self self) {} }\nstruct A(*L l)\nu8 main() { 0 }",
        "the values of `A` cannot be destroyed implicitly: field `l` cannot",
        &["field `l` has type `*L`, which is affine only inside module `main`"],
    );
    err("@linear struct L(i32 v)\nenum E(A(L), B)\nu8 main() { 0 }", "cannot be destroyed implicitly: payload 1 of variant `A` cannot");
}

/// An affine type with a written destructor: it must be `@implicit pub`; a linear type's implicit destructor must be
/// private.
#[test]
fn affine_types_with_destructor_need_an_implicit_pub_one() {
    ok("@linear struct L(i32 v)\nstruct A(?L l)\nimpl A { @implicit pub u0 drop(Self self) { if some(l) = self.l { L::drop(l) } } }\n\
        u8 main() { a := A(L(1)); 0 }");
    err_labeled(
        "struct A(i32 v)\nimpl A { u0 drop(Self self) {} }\nu8 main() { 0 }",
        "the destructor of the affine type `A` must be `@implicit` [an explicit destructor runs only where \
         `A::drop(x)` is called; hint: write `@implicit pub u0 drop(Self self)`, or declare `A` `@linear` if values must \
         be destroyed explicitly]",
        &["`A` is declared without `@linear`, so its values are destroyed implicitly"],
    );
    err_labeled(
        "struct A(i32 v)\nimpl A { @implicit u0 drop(Self self) {} }\nu8 main() { 0 }",
        "the implicit destructor of the affine type `A` must be `pub`",
        &["`A` is declared without `@linear`, so its values are destroyed implicitly"],
    );
    err_labeled(
        "@linear struct A(i32 v)\nimpl A { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }",
        "the linear type `A` cannot have a public implicit destructor",
        &["`A` is declared `@linear` here"],
    );
    assert_eq!(
        fixed("@linear struct A(i32 v)\nimpl A { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }", "public implicit"),
        "struct A(i32 v)\nimpl A { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }"
    );
}

/// `@affine` was removed (D137): an error whose fix deletes it.
#[test]
fn the_affine_attribute_is_removed() {
    err("@affine struct A(i32 v)\nu8 main() { 0 }", "the attribute `@affine` does not exist any more");
    assert_eq!(fixed("@affine struct A(i32 v)\nu8 main() { 0 }", "`@affine`"), "struct A(i32 v)\nu8 main() { 0 }");
    err_labeled(
        "@affine @linear enum E(A)\nu8 main() { 0 }",
        "the attribute `@affine` does not exist any more",
        &["`@linear` asks for the opposite: values that must be consumed explicitly"],
    );
    err("@affine\nu8 main() { 0 }", "the attribute `@affine` does not exist any more");
}

/// The type parameters of an affine type without a written destructor are implicitly bounded by `Affine`; the
/// bound is implied in impl headers and function signatures.
#[test]
fn affine_type_parameters_are_bounded_by_affine() {
    ok("struct Box[T](T v)\nimpl Box[T] { T get(Self b) { b.v } }\nT open[T](Box[T] b) { b.v }\n\
        u8 main() { b := Box(new 1); c := Box(Box(2)); 0 }");
    err(
        "struct Box[T](T v)\nu8 main() { b := Box(thread::spawn { 1 }); 0 }",
        "the trait bound `Future[i32]: Affine` is not satisfied [the type arguments of the affine type `Box` must be \
         affine",
    );
    err("@linear struct L(i32 v)\nstruct Box[T](T v)\nu8 main() { b := Box(L(1)); 0 }", "the trait bound `L: Affine`");
    // with a written destructor, there is no implicit bound
    ok("struct Box[T](?T v)\nimpl Box[T] { @implicit pub u0 drop(Self self) {} }\n\
        u8 main() { b := Box(some(thread::spawn { 1 })); 0 }");
}

/// `Affine` holds for copy types and types declared without `@linear` (with a provided or `@implicit pub` destructor); it is never
/// implemented by hand.
#[test]
fn the_affine_marker() {
    ok("struct A(i32 v)\nstruct P(i32 v)\nimpl P { @implicit pub u0 drop(Self self) {} }\n\
        u0 f[T: Affine](T x) {}\nu8 main() { f(1); f(A(1)); f(P(1)); f(new A(2)); f(some(A(3))); 0 }");
    err("@linear struct L(i32 v)\nu0 f[T: Affine](T x) {}\nu8 main() { f(L(1)); 0 }", "the trait bound `L: Affine` is not satisfied");
    err(
        "@linear struct L(i32 v)\nimpl L { @implicit u0 drop(Self self) {} }\nu0 f[T: Affine](T x) {}\nu8 main() { f(L(1)); 0 }",
        "the trait bound `L: Affine` is not satisfied",
    );
    err("u0 f[T: Affine](T x) {}\nu8 main() { f(thread::spawn { 1 }); 0 }", "the trait bound `Future[i32]: Affine`");
    err("@linear struct L(i32 v)\nimpl Affine for L {}\nu8 main() { 0 }", "`Affine` cannot be implemented explicitly");
}

/// `@linear(R)` (Q98b): the type is linear exactly for the instances whose argument for `R` is linear; `R` gets no
/// implicit `Affine` bound, and the type has no destructor.
#[test]
fn types_can_be_linear_through_their_type_parameters() {
    let wrap = "@linear struct H(i32 fd)\n@linear(T)\nstruct Wrap[T](T inner, u32 n)\n";
    // an affine argument: the instance is affine (it may be dropped, and it satisfies `Affine`)
    ok(&format!("{wrap}u0 keep[X: Affine](X x) {{}}\nu8 main() {{ keep(Wrap(1u8, 2)); 0 }}"));
    // a linear argument is allowed, and the instance is linear: it does not satisfy `Affine`
    ok(&format!("{wrap}u8 main() {{ w := Wrap(H(1), 2); h, _ := w; H::drop(h); 0 }}"));
    err(&format!("{wrap}u0 keep[X: Affine](X x) {{}}\nu8 main() {{ keep(Wrap(H(1), 2)); 0 }}"), "Affine");
    // the arguments must name type parameters
    let bad = "@linear(U)\nstruct Wrap[T](T inner)\nu8 main() { 0 }";
    err(bad, "`@linear(..)` names type parameters of `Wrap` [the type parameters of `Wrap` are `T`");
    // no destructor
    let dtor = "@linear(T)\nstruct Wrap[T](T inner)\nimpl Wrap[T] { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }";
    err(dtor, "`Wrap` is linear through its type parameters and cannot have a destructor");
}
