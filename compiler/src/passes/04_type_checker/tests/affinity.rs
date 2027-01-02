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
        &["`a` is a `@linear` `Inner`: it must be consumed explicitly"],
    );
    err("@linear struct P(Future[i32] p)\nu8 main() { 0 }", "the provided destructor of `P` cannot destroy field `p`");
    // the fields are unpacked by position
    err("@linear struct L(i32 v)\n@linear struct P(i32 x, L l)\nu8 main() { 0 }", "unpacking it: `_, l := self`");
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

/// An affine type (no modifier) without a written destructor: every field (payload) must be affine everywhere. The
/// error says what each member needs, shows a destructor that does it and offers `@linear` as the fix.
#[test]
fn affine_types_without_destructor_need_affine_fields() {
    ok("struct N(i32 v, ?*N next, [*N] kids, &N l)\nenum T(Leaf, Node(*T, *T))\nu8 main() { 0 }");
    // a field of a `@linear` type: its destructor consumes it
    err_labeled(
        "@linear struct L(i32 v)\nimpl L { u0 drop(Self self) {} }\nstruct A(i32 x, L l)\nu8 main() { 0 }",
        "`A` cannot be destroyed implicitly: its field `l` (a `@linear` `L`) must be consumed by code you write \
         [hint: give `A` a destructor that consumes `l`: `impl A { @implicit pub u0 drop(Self self) { _, l := self; \
         L::drop(l) } }`; hint: or declare `A` `@linear`: then every `A` must be consumed explicitly and is never \
         destroyed implicitly; types without `@linear` are destroyed implicitly when their values go out of scope; that \
         only works if every field can be destroyed implicitly too]",
        &["an `A` that goes out of scope is destroyed field by field", "`l` is a `@linear` `L`: it must be consumed explicitly"],
    );
    assert_eq!(
        fixed("@linear struct L(i32 v)\nstruct A(L l)\nu8 main() { 0 }", "cannot be destroyed implicitly"),
        "@linear struct L(i32 v)\n@linear\nstruct A(L l)\nu8 main() { 0 }"
    );
    // D128: an owning raw pointer is freed by code the programmer writes, with a function visible here
    err_labeled(
        "struct Buf(#own u8 data, usize len)\nu8 main() { 0 }",
        "`Buf` cannot be destroyed implicitly: its field `data` must be freed by code you write",
        &["`data` is an owning raw pointer (`#own u8`): the compiler never frees it on its own"],
    );
    err(
        "u0 release(#own u8 p) { ignore(p) }\nstruct Buf(usize len, #own u8 data)\nu8 main() { 0 }",
        "hint: give `Buf` a destructor that frees `data`: `impl Buf { @implicit pub u0 drop(Self self) { _, data := \
         self; release(data) } }`",
    );
    ok("@linear struct Buf(#own u8 data)\nimpl Buf { u0 drop(Self self) { ignore(self.data) } }\nu8 main() { 0 }");
    // several fields of different kinds; `..` where the destructor's code is the programmer's
    err_labeled(
        "@linear struct L(i32 v)\nstruct A(i32 x, L l, ?Future[u8] p, #own u8 b, i32 y)\nu8 main() { 0 }",
        "`A` cannot be destroyed implicitly: its fields `l`, `p` and `b` must be freed or consumed by code you write \
         [hint: give `A` a destructor that frees or consumes `l`, `p` and `b`: `impl A { @implicit pub u0 drop(Self \
         self) { _, l, p, b, .. := self;",
        &["`p` has type `?Future[u8]`, which is linear", "`b` is an owning raw pointer (`#own u8`)"],
    );
    err_labeled(
        "@linear struct L(i32 v)\nimpl L { @implicit u0 drop(Self self) {} }\nstruct A(*L l)\nu8 main() { 0 }",
        "`A` cannot be destroyed implicitly: its field `l` must be consumed by code you write",
        &["`l` has type `*L`, which is affine only inside module `main`"],
    );
    // enum payloads
    err_labeled(
        "@linear struct L(i32 v)\nenum E(A(L), B(#own u8), C)\nu8 main() { 0 }",
        "`E` cannot be destroyed implicitly: its payload 1 of variant `A` and payload 1 of variant `B` must be freed or \
         consumed by code you write [hint: give `E` a destructor that frees or consumes payload 1 of variant `A` and \
         payload 1 of variant `B`: `impl E { @implicit pub u0 drop(Self self) { .. } }`",
        &["an `E` that goes out of scope is destroyed with its payload", "payload 1 of variant `A` is a `@linear` `L`"],
    );
    err("@linear struct L(i32 v)\nenum E(A(L), B)\nu8 main() { 0 }", "its payload 1 of variant `A` (a `@linear` `L`) must be consumed");
}

/// The destructor the error shows for a generic type has its type parameters, and the one it shows for the owner's
/// `Vector` compiles.
#[test]
fn the_destructor_shown_for_a_generic_type_compiles() {
    let vector = "use sal.heap\npub struct Vector[T](#own T buf, usize cap, usize len)\n";
    let dtor = "impl Vector[T] { @implicit pub u0 drop(Self self) { buf, .. := self; unsafe heap::dealloc(buf) } }";
    err(
        &format!("{vector}u8 main() {{ 0 }}"),
        &format!("`Vector` cannot be destroyed implicitly: its field `buf` must be freed by code you write [hint: give \
                  `Vector` a destructor that frees `buf`: `{dtor}`"),
    );
    ok(&format!("{vector}{dtor}\nu8 main() {{ v := Vector[u8](unsafe 0usize as #own u8, 0, 0); 0 }}"));
    // a single field is unpacked with `..` (`x := self` would bind `self`)
    err("struct P[K, V](K k, #own V v)\nu8 main() { 0 }", "`impl P[K, V] { @implicit pub u0 drop(Self self) { _, v := self;");
    err("struct S(#own u8 one)\nu8 main() { 0 }", "{ one, .. := self;");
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
}

/// The destructor of a linear type is always private (implicit or not): a public one would let every module destroy
/// the values. The error is at the `pub`, labels the `@linear` and fixes it by removing `pub` (or `@linear`, for an
/// implicit destructor).
#[test]
fn linear_types_have_private_destructors() {
    ok("@linear struct A(i32 v)\nimpl A { u0 drop(Self self) {}\n pub u0 close(Self self) { Self::drop(self) } }\n\
        u8 main() { A(1)->close()\n 0 }");
    let implicit = "@linear struct A(i32 v)\nimpl A { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }";
    err_labeled(
        implicit,
        "the destructor of the linear type `A` cannot be `pub` [a public `@implicit` destructor would destroy values \
         of `A` implicitly in every module, so `@linear` would gain nothing: `A` would be affine; hint: remove `pub` \
         to keep `A` linear outside of its module (and affine inside), or remove `@linear` to make it affine \
         everywhere; hint: remove `pub`; hint: remove `@linear`]",
        &["`A` is declared `@linear` here", "the destructor `A::drop` is declared here"],
    );
    assert_eq!(
        fixed(implicit, "cannot be `pub`"),
        "@linear struct A(i32 v)\nimpl A { @implicit u0 drop(Self self) {} }\nu8 main() { 0 }"
    );
    let explicit = "@linear struct A(i32 v)\nimpl A {\n    pub u0 drop(Self self) {}\n}\nu8 main() { 0 }";
    err_labeled(
        explicit,
        "the destructor of the linear type `A` cannot be `pub` [a public destructor would let every module destroy a \
         value of `A` (`x->drop()`), so `@linear` would gain nothing over an affine type: the values of a linear type \
         end only in the consuming functions its module offers; hint: remove `pub` and offer public consuming \
         functions instead, e.g. `pub u0 close(Self self) { Self::drop(self) }`; or remove `@linear` and mark the \
         destructor `@implicit` to make `A` affine; hint: remove `pub`]",
        &["`A` is declared `@linear` here"],
    );
    assert_eq!(fixed(explicit, "cannot be `pub`"), explicit.replace("pub u0", "u0"));
    // the error is at the keyword, also after attributes on the same line
    let (_, diags) = check(explicit);
    let d = diags.errors().find(|d| d.msg.contains("cannot be `pub`")).expect("the error");
    assert_eq!(&explicit[d.span.lo..d.span.hi], "pub");
    err(
        "@linear struct A(i32 v)\nimpl A { @implicit(on_error) pub u0 drop(Self self) {} }\nu8 main() { 0 }",
        "hint: remove `pub` and mark a public consuming method `@implicit(on_error)` instead, e.g. \
         `@implicit(on_error) pub u0 abort(Self self) { Self::drop(self) }`",
    );
    // a public error-path destructor with another name is fine
    ok("@linear struct A(i32 v)\nimpl A { @implicit(on_error) pub u0 give_up(Self self) {} }\nu8 main() { 0 }");
}

/// `@affine`: moved even if every field could be copied, and destroyed implicitly like any other affine type.
#[test]
fn affine_types() {
    ok("@affine struct A(i32 v)\nu8 main() { a := A(1); b := a; 0 }");
    ok("@affine enum E(A, B)\nu8 main() { e := E::A; 0 }");
    ok("@affine struct F(i32 fd)\nimpl F { @implicit pub u0 drop(Self self) {} }\nu8 main() { 0 }");
    err("@affine\nu8 main() { 0 }", "`@affine` cannot be written on functions");
    err("@affine(4, \"x\")\nenum E(A, B)\nu8 main() { 0 }", "`@affine` takes no arguments");
    err("@copy(T)\nstruct S[T](T v)\nu8 main() { 0 }", "`@copy` takes no arguments");
    err(
        "@affine struct F(i32 fd)\nimpl F { u0 drop(Self self) {} }\nu8 main() { 0 }",
        "the destructor of the affine type `F` must be `@implicit`",
    );
    err("@linear struct L(i32 v)\n@affine struct A(L l)\nu8 main() { 0 }", "`A`");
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
