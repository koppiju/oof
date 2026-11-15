//! Optionals, owners, links, arrays, slices and growable arrays.

use super::*;

// ------------------------------------------------------------------------------------------------
// optionals
// ------------------------------------------------------------------------------------------------

// ------------------------------------------------------------------------------------------------
// owners, links, slices, arrays, buffers
// ------------------------------------------------------------------------------------------------

#[test]
fn optional_owner_to_optional_link() {
    let t =
        ok("class Node(i32 value, ?*Node next)\ni64 sum(&Node n) { mut ?&Node cur = n.next; 0 }\nu8 main() { 0 }");
    assert!(has_coercion(&t, Coercion::OptionalOwnerToLink));
}

#[test]
fn arrays_and_slices() {
    let t = ok_main(
        "[u32; 5] a = [1, 2, 3, 4, 5]\n[]u32 all = &a\n[]u32 mid = a[1..4]\nu32 x = a[2]\nusize n = a.len\nn2 := mid.len\nz := [0u8; 64]\nmut [i32; 3] m = [1, 2, 3]\nm[0] = 5\n[]mut i32 ms = &mut m\nms[1] = 3",
    );
    assert!(has_coercion(&t, Coercion::ToSlice));
    assert_eq!(local_ty(&t, "z"), "[u8; 64]");
    assert_eq!(local_ty(&t, "n2"), "usize");
    err_main("[u32; 3] a = [1, 2, 3]\nx := a[3]", "index out of bounds: the length is 3 but the index is 3");
    err_main("[u32; 3] a = [1, 2, 3]\nx := &a[1..2]", "a slice is not created with `&`");
    let t = ok_main("mut [u32; 3] a = [1, 2, 3]\nall := a[..]\ntail := a[1..]\n[]mut u32 m = a[..2]");
    assert_eq!(local_ty(&t, "all"), "[]u32");
    assert_eq!(local_ty(&t, "tail"), "[]u32");
    assert_eq!(local_ty(&t, "m"), "[]mut u32");
    err_main("[u32; 3] a = [1, 2, 3]\na[0] = 1", "not declared `mut`");
    err_main("a := [1, true]", "same type");
    err_main("[u32; 3] a = [1, 2, 3]\n[]mut u32 s = a[0..1]", "cannot create a mutable slice");
}

#[test]
fn buffer_literal_takes_expected_element_type() {
    let t = ok_main("[u8] v = new [1, 2]\nx := [none, some(1)]");
    assert_eq!(local_ty(&t, "v"), "[u8]");
    assert_eq!(local_ty(&t, "x"), "[?i32; 2]");
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Lit(Lit::Int(1))) && ty_name(&t, e.ty) == "u8"));
}

#[test]
fn optional_link_weakening() {
    let t = ok("struct N(i32 v, ?&mut N prev)\ni32 f(&N n) { ?&N p = n.prev; 0 }\nu8 main() { 0 }");
    assert!(has_coercion(&t, Coercion::LinkWeaken));
}

#[test]
fn dereference() {
    ok_main("mut i32 a = 1\n&mut i32 r = &mut a\n*r = 2\ni32 b = *r + 1\np := new 5\ni32 c = *p");
    err_main("i32 a = 1\nb := *a", "cannot dereference a value of type `i32`");
}
