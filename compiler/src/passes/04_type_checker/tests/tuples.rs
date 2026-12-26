//! Tuples (D153): types, values, elements, unpacking, patterns and the kind of a tuple type.

use super::*;

#[test]
fn tuple_values_take_the_expected_element_types() {
    let t = ok_main("(u8, u1) p = (1, true)\nq := (2u16, 'c')\nr := ((1, 2), p)");
    assert_eq!(local_ty(&t, "p"), "(u8, u1)");
    assert_eq!(local_ty(&t, "q"), "(u16, char)");
    assert_eq!(local_ty(&t, "r"), "((i32, i32), (u8, u1))");
    err_main("(u8, u1) p = (1, 2)", "mismatched types: expected `u1`");
    err_main("(u8, u1) p = (1, true, 3)", "mismatched types: expected `(u8, u1)`, found `({integer}, u1, {integer})`");
    err("u0 f() { }\nu8 main() { t := (f(), 1); 0 }", "a tuple element cannot have type `u0`");
}

#[test]
fn elements_are_accessed_by_index() {
    let t = ok_main("t := (1u8, (2u16, 'c'))\na := t.0\nb := t.1.1\nmut m := (1, 2)\nm.1 = 5");
    assert_eq!(local_ty(&t, "a"), "u8");
    assert_eq!(local_ty(&t, "b"), "char");
    ok_main("t := (1u8, 2u8)\nr := &t\nx := r.1");
    let src = "u8 main() { t := (1, 2)\nx := t.2\n0 }";
    err_labeled(src, "no element 2 in the tuple type `(i32, i32)`", &["this tuple has 2 elements"]);
    err_main("t := (1, 2)\nx := t.first", "no field `first` on the tuple type `(i32, i32)`");
    err_main("t := (1, 2)\nt.0 = 3", "not declared `mut`");
}

#[test]
fn functions_return_several_values() {
    let src = "(u32, u1) divmod(u32 a, u32 b) { (a / b, a % b == 0) }\nu8 main() { q, exact := divmod(7, 2); 0 }";
    let t = ok(src);
    assert_eq!(local_ty(&t, "q"), "u32");
    assert_eq!(local_ty(&t, "exact"), "u1");
    ok("(u8, u8) f() { return (1, 2) }\nu8 main() { _, b := f(); b }");
}

#[test]
fn unpacking_a_tuple() {
    let t = ok_main("a, _, mut c := (1u8, 'x', true)\nc = false\nx, .. := (1u16, 2, 3)");
    assert_eq!(local_ty(&t, "a"), "u8");
    assert_eq!(local_ty(&t, "x"), "u16");
    err_main("a, b, c := (1, 2)", "3 targets for 2 elements");
    // through a link, the targets link to the elements (D145)
    let t = ok_main("mut p := (1u8, 2u8)\nx, y := &mut p\n*x = 3");
    assert_eq!(local_ty(&t, "x"), "&mut u8");
    let t = ok_main("p := (1u8, 2u8)\nx, _ := &p");
    assert_eq!(local_ty(&t, "x"), "&u8");
}

#[test]
fn tuple_patterns() {
    ok_main("t := (1u8, true)\nx := match t { (0, _) => 1, (n, true) => n, (_, false) => 2 }");
    ok_main("t := (1u8, (2u8, 3u8))\nif (1, (b, _)) = t { discard b }");
    // through a link, copy elements are copied, move elements linked
    ok_main("t := (1u8, 2u8)\nr := &t\nmatch r { (a, b) => discard (a + b) }");
    let t = ok_main("t := (new 1u8, 2u8)\nr := &t\nmatch r { (a, _) => discard *a }");
    assert_eq!(local_ty(&t, "a"), "&u8");
    err_main("t := (1u8, true)\nmatch t { (0, _) => {}, (_, true) => {} }", "non-exhaustive match: `(1, false)` not covered");
    err_main("t := (1, 2)\nmatch t { (a, b, c) => {} }", "the tuple has 2 elements, but the pattern has 3 sub-patterns");
    err_main("x := 5\nmatch x { (a, b) => {} }", "mismatched types: expected `i32`, found a tuple pattern");
}

#[test]
fn for_loops_unpack_tuple_elements() {
    let t = ok_main("mut s := 0u32\nfor (a, b) in [(1u32, 2u32), (3, 4)] { s += a * b }");
    assert_eq!(local_ty(&t, "a"), "u32");
    let t = ok_main("ps := [(1u8, 'a')]\nfor &(n, c) in ps { discard *n }");
    assert_eq!(local_ty(&t, "c"), "&char");
    err_main("for mut (a, b) in [(1, 2)] { }", "`mut` cannot be applied to an unpacked loop variable");
    err_main("for (a, b) in [1, 2] { }", "unpacking requires a struct or tuple value, found `i32`");
}

#[test]
fn the_kind_of_a_tuple_follows_its_elements() {
    // linear if an element is linear: a struct of it cannot be destroyed implicitly
    err(
        "@linear\nstruct Tok(u8 v)\nstruct Holder((Tok, u8) t)\nu8 main() { 0 }",
        "the values of `Holder` cannot be destroyed implicitly",
    );
    ok("struct Holder((*u8, u8) t)\nu8 main() { 0 }");
    // copy if every element is copy
    ok("@copy\nstruct C((u8, char) t)\nu8 main() { 0 }");
    err("@copy\nstruct C((*u8, u8) t)\nu8 main() { 0 }", "has type `(*u8, u8)`, which is not a copy type");
}

#[test]
fn generic_tuple_aliases_and_inference() {
    let src = "use (A, B) as Pair[A, B]\nPair[B, A] swap[A, B](Pair[A, B] p) { a, b := p; (b, a) }\n\
               u8 main() { p := swap((1u8, true)); 0 }";
    let t = ok(src);
    assert_eq!(local_ty(&t, "p"), "(u1, u8)");
}

#[test]
fn tuples_implement_fmt_eq_and_clone_element_wise() {
    ok("use std.io\nu8 main() { t := (1, (true, 'c'))\nio::println(f\"{t} {t:#}\")\nb := t == (1, (false, 'c'))\n0 }");
    ok_main("t := (new 1u8, 2)\nu := t.clone()");
    // a sequence element implements `Eq` when its elements do
    ok_main("t := ([1], 2)\nb := t == t");
    err(
        "struct P(i32 x)\nu8 main() { t := ([P(1)], 2)\nb := t == t\n0 }",
        "a tuple is compared element by element, and `[P; 1]` cannot be compared",
    );
    err(
        "use std.io\nstruct S(u8 v)\nu8 main() { t := (S(1), 2)\nio::println(f\"{t}\")\n0 }",
        "a value of type `(S, i32)` cannot be formatted",
    );
    err(
        "trait Show { u0 .show() }\nimpl Show for (A, B) { u0 .show() { } }\nimpl Clone for (u8, u8) { Self .clone() { *this } }\nu8 main() { 0 }",
        "tuples cannot implement `Clone` explicitly",
    );
    ok("trait Show { u0 .show() }\nimpl Show for (A, B) { u0 .show() { } }\nu8 main() { (1, 2).show(); 0 }");
}
