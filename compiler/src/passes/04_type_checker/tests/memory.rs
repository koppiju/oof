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
