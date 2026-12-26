//! Growable arrays moved to another name while links lead into their elements (`element_origins`): what is known about
//! an element ends when it changes under its other name.

use super::conditions::{proven, rejected};
use super::*;

const UNPROVEN: &str = "is not known to hold";

/// Functions that take, return and exchange arrays.
const HELPERS: &str = "[[u32]] same([[u32]] x) { x }\n\
     [[u32]] shrunk([[u32]] x) { mut y := x\n discard y[0].pop()\n y }\n\
     [[u32]] filled([[u32]] x) { mut y := x\n y[0] = [1]\n y }\n\
     u0 exchange(&mut [[u32]] a, &mut [[u32]] b) { old := replace(a, new [[u32]])\n *a = replace(b, old) }\n\
     struct Bag([[u32]] rows, u32 n)\n\
     u0 other() {}\n";

/// The bounds checks of `f(mut [[u32]] v, usize k, usize i)`, which tests `i < w[k].len` for the array that `moved`
/// gives the name `w`, runs `change` and reads `w[k][i]`.
fn checks(moved: &str, w: &str, change: &str) -> usize {
    let src = format!(
        "{HELPERS}u32 f(usize k, usize i) {{\n mut v := new [[u32]]\n v.push([1, 2, 3])\n l := &mut v[0]\n {moved}\n \
         if k < {w}.len && i < {w}[k].len {{\n {change}\n return {w}[k][i]\n }}\n 0\n}}\nu8 main() {{ 0 }}"
    );
    remaining(&src)
}

/// The number of bounds checks of `f` that stay.
fn remaining(src: &str) -> usize {
    let verdicts = run(src).verdicts("f", RtKind::BoundsCheck);
    verdicts.iter().filter(|v| **v != Verdict::Proven).count()
}

/// The check of the read stays if the array is changed through the old link, and only then.
fn follows(moved: &str, w: &str) {
    let before = checks(moved, w, "");
    let after = checks(moved, w, "discard l.pop()");
    assert_eq!(after, before + 1, "{moved}");
}

#[test]
fn links_follow_a_moved_array() {
    follows("mut w := v", "w");
    follows("mut x := v\n mut w := x", "w");
    follows("mut w := new [[u32]]\n w = v", "w");
    follows("mut w := same(v)", "w");
    follows("mut b := Bag(v, 1)", "b.rows");
    follows("mut b := Bag(new [[u32]], 1)\n b.rows = v", "b.rows");
    follows("b := Bag(v, 1)\n mut w := b.rows", "w");
    follows("mut a := new [[[u32]]]\n a.push(v)\n mut w := a.pop()?!", "w");
}

#[test]
fn links_follow_an_array_moved_on_one_path() {
    follows("mut w := new [[u32]]\n if k == 1 { w = v }", "w");
    follows("mut w := new [[u32]]\n mut u := new [[u32]]\n for j in 0..i { u, w = w, u\n if j == 3 { w = v\n break } }", "w");
}

#[test]
fn links_follow_exchanged_arrays() {
    follows("mut w := new [[u32]]\n v, w = w, v", "w");
    follows("mut w := new [[u32]]\n exchange(&mut v, &mut w)", "w");
    follows("mut w := new [[u32]]\n w = replace(&mut v, w)", "w");
}

/// A callee that is given the array by value and returns it changes elements its caller links into.
#[test]
fn callees_change_the_elements_of_arrays_they_return() {
    let length = |call: &str| {
        let src = format!(
            "{HELPERS}u32 f(usize i) {{\n mut v := new [[u32]]\n v.push([1, 2, 3])\n l := &v[0]\n if i < l.len {{\n \
             w := {call}\n x := l[i]\n return x + w.len as u32\n }}\n 0\n}}\nu8 main() {{ 0 }}"
        );
        remaining(&src)
    };
    assert_eq!(length("new [[u32]]"), 0);
    assert_eq!(length("shrunk(v)"), 1);
    assert_eq!(length("filled(v)"), 1);
}

/// The caller of a function may hold links into an array it passes by value.
#[test]
fn parameters_may_be_linked_by_the_caller() {
    let f = |change: &str| {
        let src = format!(
            "u32 f(mut [[u32]] w, &mut [u32] l, usize k, usize i) {{ if k < w.len && i < w[k].len {{ {change}\n \
             return w[k][i] }}\n 0 }}\nu8 main() {{ 0 }}"
        );
        run(&src).all_proven("f", RtKind::BoundsCheck)
    };
    assert!(f(""));
    assert!(!f("discard l.pop()"));
}

/// An array made by the body whose elements no link leads to keeps its facts at every write and call.
#[test]
fn unlinked_arrays_keep_their_facts() {
    let src = format!(
        "{HELPERS}u32 f(&mut [u32] l, usize k, usize i) {{\n mut v := new [[u32]]\n v.push([1, 2, 3])\n mut w := v\n \
         if k < w.len && i < w[k].len {{\n discard l.pop()\n other()\n return w[k][i]\n }}\n 0\n}}\nu8 main() {{ 0 }}"
    );
    assert!(run(&src).all_proven("f", RtKind::BoundsCheck));
}

const OPAQUE: &str = "@pure\nu1 small([]u32 p) { mut r := true\n for x in p { if x > 9 { r = false } }\n r }\n\
     u0 need([]u32 p: small(p)) {}\n";

fn program(decls: &str, f: &str) -> String {
    format!("{decls}{f}\nu8 main() {{ 0 }}")
}

/// A call of a `@pure` function reads the elements of its slice, whatever the array is called when they change.
#[test]
fn pure_calls_end_at_writes_to_the_moved_array() {
    let f = |change: &str| {
        program(
            OPAQUE,
            &format!("u0 f() {{ mut v := new [u32]\n v.push(7)\n s := v[..]\n if small(s) {{ {change}\n need(s) }} }}"),
        )
    };
    proven(&f("discard v.len"));
    rejected(&f("mut w := v\n w[0] = 70"), UNPROVEN);
    // (the move alone changes no element, but it counts as a write to `v`, which `s` was taken of)
    rejected(&f("w := v\n discard w.len"), UNPROVEN);
}

/// Bytes may be a part of any value: a link to a byte of an integer ends with the integer, in the body and through a
/// callee.
#[test]
fn links_to_bytes_may_lead_into_any_value() {
    let decls = "&u8 low(&u32 x) { unsafe { p := x as #u32 as #u8\n &*p } }\n\
                 &mut u8 low_mut(&mut u32 x) { unsafe { p := x as #mut u32 as #mut u8\n &mut *p } }\n\
                 u0 set(&mut u8 b) { *b = 9 }\nu0 byte(&u8 b: *b == 7) {}\nu0 word(&u32 x: *x == 7) {}\n";
    proven(&program(decls, "u0 f() { mut x := 7u32\n mut y := 1u32\n b := low(&x)\n if *b == 7 { y += 1\n byte(b) } }"));
    rejected(&program(decls, "u0 f() { mut x := 7u32\n b := low(&x)\n if *b == 7 { x = 1\n byte(b) } }"), UNPROVEN);
    rejected(&program(decls, "u0 f(&mut u32 x) { b := low_mut(x)\n if *x == 7 { set(b)\n word(x) } }"), UNPROVEN);
}
