//! The empty list literal `[]`, which takes its type from the context (`empty_list.rs`).

use super::*;

/// The types of the expressions of `main` of the given kind, in creation order.
fn tys_of(t: &Typed, kind: fn(&ExprKind) -> bool) -> Vec<String> {
    main_body(t).exprs.iter().filter(|e| kind(&e.kind)).map(|e| ty_name(t, e.ty)).collect()
}

fn empty_sequences(t: &Typed) -> Vec<String> {
    tys_of(t, |k| matches!(k, ExprKind::EmptySequence))
}

#[test]
fn takes_the_declared_type() {
    let t = ok_main("[]u32 s = []\n[]mut u32 m = []\n&[u32] r = []\n[u32] b = []\n&mut [u32] w = []\n&[]u32 z = []");
    assert_eq!(empty_sequences(&t), ["[]u32", "[]mut u32", "&[u32]", "[]u32"]);
    // the growable array is a new one; the mutable link links to a new one in a temporary
    assert_eq!(tys_of(&t, |k| matches!(k, ExprKind::NewBuffer)), ["[u32]", "[u32]"]);
    assert_eq!(tys_of(&t, |k| matches!(k, ExprKind::Link { .. })), ["&mut [u32]", "&[]u32"]);
    // no slice of an array: the literal is typed directly
    let slices = tys_of(&t, |k| matches!(k, ExprKind::Coerce { kind: Coercion::ToSlice, .. }));
    assert!(slices.is_empty(), "{slices:?}");
}

#[test]
fn takes_an_empty_array_type() {
    let t = ok("T id[T](T x) { x }\nu8 main() { discard id[[u32; 0]]([])\n0 }");
    assert_eq!(tys_of(&t, |k| matches!(k, ExprKind::List(xs) if xs.is_empty())), ["[u32; 0]"]);
}

#[test]
fn is_the_right_operand_of_else() {
    // the owner's pattern: a missing entry of a map of growable arrays is an empty sequence
    let src = "?&[u32] find(u8 k) { none }\n\
               usize count([]u32 xs) { xs.len }\n\
               &[u32] get(u8 k) { find(k) else [] }\n\
               u8 main() {\n\
               n := count(find(1) else [])\n\
               &[u32] r = find(2) else []\n\
               0\n}";
    let t = ok(src);
    assert_eq!(empty_sequences(&t), ["&[u32]", "&[u32]"]);
}

#[test]
fn meets_the_other_branch() {
    let src = "?&[u32] find(u8 k) { none }\n\
               usize count([]u32 xs) { xs.len }\n\
               u8 main() {\n\
               n := count(if some(l) = find(1) { l[..] } else { [] })\n\
               s := if some(l) = find(1) { l[..] } else { [] }\n\
               r := if some(l) = find(1) { l } else { [] }\n\
               e := match find(2) { some(l) => l[..], none => [] }\n\
               f := if true { [] } else { e }\n\
               0\n}";
    let t = ok(src);
    assert_eq!(local_ty(&t, "s"), "[]u32");
    assert_eq!(local_ty(&t, "r"), "&[u32]");
    assert_eq!(local_ty(&t, "e"), "[]u32");
    assert_eq!(local_ty(&t, "f"), "[]u32");
}

#[test]
fn without_a_type_asks_for_the_element_type() {
    err_main("x := []", "give the element type: `[u8] x = []` for a growable array, or `[]u8 x = []`");
    err_main("x := if true { [] } else { [] }", "cannot infer the type of `x`");
}

#[test]
fn empty_arrays_are_no_variable_type() {
    err_main(
        "[u32; 0] e = []",
        "a variable cannot have type `[u32; 0]` [an array of length 0 stores nothing",
    );
    let d = error_with("u8 main() {\n[u32; 0] e = []\n0\n}\n", "cannot have type `[u32; 0]`");
    assert!(d.notes.iter().any(|n| n.contains("the growable array `[u32]` or the slice `[]u32`")), "{:?}", d.notes);
}

#[test]
fn does_not_convert_to_other_types() {
    err_main("u32 x = []", "mismatched types: expected `u32`, found `[never; 0]`");
    err_main("[u32; 2] a = []", "mismatched types: expected `[u32; 2]`, found `[u32; 0]`");
    err_main("?[]u32 o = []", "mismatched types: expected `?[]u32`, found `[never; 0]`");
}

/// `new []` takes the expected element type like `[]`, and has none without one.
#[test]
fn a_new_empty_list_takes_the_expected_type() {
    ok("struct S([u32] xs)\n[u8] f([u32] _xs) { new [] }\nT id[T](T x, [T] _xs) { x }\n\
        u8 main() {\n[u32] a = new []\nmut s := S(new [])\ns.xs = new []\ndiscard f(new [])\n\
        discard id('c', new [])\n[u32] x = if a.len == 0 { new [] } else { [1] }\n(s.xs.len + x.len) as u8\n}\n");
    err_main("x := new []", "cannot infer the element type of an empty growable array");
}
