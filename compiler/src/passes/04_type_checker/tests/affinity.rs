//! Affine and linear move types (D82b, `docs/language-reference/src/ownership/lifecycle.md#destructors`): provided destructors,
//! `@affine`, `@implicit` destructors and the marker `Affine`.

use super::*;

/// A struct or enum without `copy` and `@affine` gets an explicit, private, field-wise destructor.
#[test]
fn linear_types_get_a_provided_explicit_destructor() {
    let t = ok("struct H(i32 fd, *i32 buf)\nenum M { A, B(*i32) }\nu8 main() { H::drop(H(1, new 2)); M::drop(M::A); 0 }");
    let provided: Vec<_> = t.structs.values().filter_map(|s| s.destructor).collect();
    assert!(provided.iter().all(|d| d.provided && !d.implicit), "{provided:?}");
    assert!(t.enums.values().filter_map(|e| e.destructor).any(|d| d.provided && !d.implicit));
    // a written destructor replaces the provided one
    let t = ok("struct H(i32 fd)\nimpl H { u0 drop(Self self) {} }\nu8 main() { H::drop(H(1)); 0 }");
    assert!(t.structs.values().filter_map(|s| s.destructor).all(|d| !d.provided));
    // generic linear types: no implicit bound on their type parameters
    ok("struct Box[T](T v)\nu8 main() { Box::drop(Box(context { 1 })); 0 }");
}

/// The provided destructor destroys the fields implicitly in the declaring module, so they must be affine there.
#[test]
fn provided_destructors_need_affine_fields() {
    err_labeled(
        "struct Inner(i32 v)\nstruct Outer(Inner a, i32 b)\nu8 main() { 0 }",
        "the provided destructor of `Outer` cannot destroy field `a` [`Outer` is linear (declared without `copy` and \
         `@affine`): the compiler provides the explicit destructor `Outer::drop`, which destroys every member \
         implicitly; hint: write `u0 drop(Self self) { .. }` in an `impl Outer` that consumes field `a`]",
        &["field `a` has type `Inner`, which is linear"],
    );
    err("struct P(Promise[i32] p)\nu8 main() { 0 }", "the provided destructor of `P` cannot destroy field `p`");
    err("enum E { A(Promise[i32]) }\nu8 main() { 0 }", "the provided destructor of `E` cannot destroy payload 1 of variant `A`");
    // fields affine in the module (a private `@implicit` destructor) are fine
    ok("struct Inner(i32 v)\nimpl Inner { @implicit u0 drop(Self self) {} }\nstruct Outer(Inner a)\nu8 main() { 0 }");
    // a written destructor consumes the linear fields itself
    ok("struct Inner(i32 v)\nstruct Outer(Inner a)\nimpl Outer { u0 drop(Self self) { Inner::drop(self.a) } }\n\
        u8 main() { Outer::drop(Outer(Inner(1))); 0 }");
}

/// `@affine` without a written destructor: every field (payload) must be affine everywhere.
#[test]
fn affine_types_without_destructor_need_affine_fields() {
    ok("@affine struct N(i32 v, ?*N next, [*N] kids, &N l)\n@affine enum T { Leaf, Node(*T, *T) }\nu8 main() { 0 }");
    err_labeled(
        "struct L(i32 v)\n@affine struct A(i32 x, L l, ?Promise[u8] p)\nu8 main() { 0 }",
        "the `@affine` type `A` has members that cannot be destroyed implicitly: field `l`, field `p` [the compiler \
         provides an implicit field-wise destructor only if every member is affine; hint: write `@implicit pub u0 \
         drop(Self self) { .. }` that consumes field `l`, field `p`",
        &[
            "field `l` has type `L`, which is linear",
            "field `p` has type `?Promise[u8]`, which is linear",
            "`@affine` promises that values may be destroyed implicitly everywhere",
        ],
    );
    err_labeled(
        "struct L(i32 v)\nimpl L { @implicit u0 drop(Self self) {} }\n@affine struct A(*L l)\nu8 main() { 0 }",
        "the `@affine` type `A` has members that cannot be destroyed implicitly: field `l`",
        &["field `l` has type `*L`, which is affine only inside module `src`"],
    );
    err("struct L(i32 v)\n@affine enum E { A(L), B }\nu8 main() { 0 }", "members that cannot be destroyed implicitly: payload 1 of variant `A`");
}

/// `@affine` with a written destructor: it must be `@implicit pub`.
#[test]
fn affine_types_with_destructor_need_an_implicit_pub_one() {
    ok("struct L(i32 v)\n@affine struct A(?L l)\nimpl A { @implicit pub u0 drop(Self self) { if some(l) = self.l { L::drop(l) } } }\n\
        u8 main() { a := A(L(1)); 0 }");
    err_labeled(
        "@affine struct A(i32 v)\nimpl A { u0 drop(Self self) {} }\nu8 main() { 0 }",
        "the destructor of the `@affine` type `A` must be `@implicit` [an explicit destructor runs only where \
         `A::drop(x)` is called; hint: write `@implicit pub u0 drop(Self self)`, or remove `@affine` to make `A` linear]",
        &["`@affine` promises that values may be destroyed implicitly everywhere"],
    );
    err_labeled(
        "@affine struct A(i32 v)\nimpl A { @implicit u0 drop(Self self) {} }\nu8 main() { 0 }",
        "`@affine` promises implicit destruction everywhere: make `drop` `pub`, or remove `@affine` to make the type \
         affine only inside its module",
        &["`A` is declared `@affine` here"],
    );
}

/// The type parameters of an `@affine` type without a written destructor are implicitly bounded by `Affine`; the
/// bound is implied in impl headers and function signatures.
#[test]
fn affine_type_parameters_are_bounded_by_affine() {
    ok("@affine struct Box[T](T v)\nimpl[T] Box[T] { T get(Self b) { b.v } }\nT open[T](Box[T] b) { b.v }\n\
        u8 main() { b := Box(new 1); c := Box(Box(2)); 0 }");
    err(
        "@affine struct Box[T](T v)\nu8 main() { b := Box(context { 1 }); 0 }",
        "the trait bound `Promise[i32]: Affine` is not satisfied [the type arguments of the `@affine` type `Box` must be \
         affine",
    );
    err("struct L(i32 v)\n@affine struct Box[T](T v)\nu8 main() { b := Box(L(1)); 0 }", "the trait bound `L: Affine`");
    // with a written destructor, there is no implicit bound
    ok("@affine struct Box[T](?T v)\nimpl[T] Box[T] { @implicit pub u0 drop(Self self) {} }\n\
        u8 main() { b := Box(some(context { 1 })); 0 }");
}

/// `Affine` holds for copy types, `@affine` types and types with an `@implicit pub` destructor; it is never
/// implemented by hand.
#[test]
fn the_affine_marker() {
    ok("@affine struct A(i32 v)\nstruct P(i32 v)\nimpl P { @implicit pub u0 drop(Self self) {} }\n\
        u0 f[T: Affine](T x) {}\nu8 main() { f(1); f(A(1)); f(P(1)); f(new A(2)); f(some(A(3))); 0 }");
    err("struct L(i32 v)\nu0 f[T: Affine](T x) {}\nu8 main() { f(L(1)); 0 }", "the trait bound `L: Affine` is not satisfied");
    err(
        "struct L(i32 v)\nimpl L { @implicit u0 drop(Self self) {} }\nu0 f[T: Affine](T x) {}\nu8 main() { f(L(1)); 0 }",
        "the trait bound `L: Affine` is not satisfied",
    );
    err("u0 f[T: Affine](T x) {}\nu8 main() { f(context { 1 }); 0 }", "the trait bound `Promise[i32]: Affine`");
    err("struct L(i32 v)\nimpl Affine for L {}\nu8 main() { 0 }", "`Affine` cannot be implemented explicitly");
}
