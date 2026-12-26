//! Conditions on struct fields (D240) and joint assignments.

use super::*;
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase, TermStep};

const SPAN: &str = "@copy struct Span(u32 lo, u32 hi: lo < hi)\n";

/// The condition of the field `field` of the only struct with field conditions.
fn field_cond(t: &Typed, field: &str) -> Option<CondExpr> {
    let sig = t.structs.values().find(|s| s.fields.iter().any(|f| f.cond.is_some()))?;
    sig.fields.iter().find(|f| f.name == field)?.cond.as_ref().map(|c| c.expr.clone())
}

#[test]
fn field_conditions_read_the_fields_of_the_struct_value() {
    let t = ok(&format!("{SPAN}u8 main() {{ 0 }}"));
    let Some(CondExpr::Cmp(CmpOp::Lt, Term::Place { base: TermBase::Var, path: lo, .. }, Term::Place { path: hi, .. })) =
        field_cond(&t, "hi")
    else {
        panic!("{:?}", field_cond(&t, "hi"))
    };
    assert_eq!(lo, vec![TermStep::Field { index: 0, name: "lo".into() }]);
    assert_eq!(hi, vec![TermStep::Field { index: 1, name: "hi".into() }]);
    assert!(field_cond(&t, "lo").is_none());
    let buf = ok("struct Buf([u8] data, usize n: n <= data.len)\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Le, _, Term::Place { path, .. })) = field_cond(&buf, "n") else { panic!() };
    assert_eq!(path.last(), Some(&TermStep::Len));
}

#[test]
fn field_conditions_read_neither_links_nor_unknown_names() {
    err("struct N(&u32 limit, u32 v: v < *limit)\nu8 main() { 0 }", "cannot read through a link or an owner");
    err("@copy struct S(u32 lo, u32 hi: lo < w)\nu8 main() { 0 }", "cannot find `w` in this condition");
}

#[test]
fn fields_with_conditions_are_never_linked_mutably() {
    let clear = "u0 clear(&mut u32 v) { *v = 0 }\n";
    err(
        &format!("{SPAN}{clear}u8 main() {{ mut s := Span(1, 5)\n clear(&mut s.lo)\n 0 }}"),
        "takes a mutable link to the field `Span.lo`, which a condition reads",
    );
    err(
        "struct B([u8] data, usize n: n <= data.len)\nu8 main() { mut b := B(new [u8], 0)\n b.data.push(1)\n 0 }",
        "takes a mutable link to the field `B.data`",
    );
    // a link to the whole value, or to a field no condition reads, is fine
    ok(&format!("{SPAN}u0 f(&mut Span s) {{ }}\nu8 main() {{ mut s := Span(1, 5)\n f(&mut s)\n 0 }}"));
}

#[test]
fn joint_assignments_write_one_struct_value() {
    ok(&format!("{SPAN}u0 f(&mut Span s) {{ s.lo, s.hi = 1, 2 }}\nu8 main() {{ 0 }}"));
    err_main("mut a := 1\n mut b := 2\n a, b = 3, 4, 5", "this assignment writes 2 places with 3 values");
    err_main("mut xs := [1, 2]\n mut a := 0\n a, xs[a + 1] = 1, 9", "this place of a joint assignment computes a value");
    err(
        &format!("{SPAN}u8 main() {{ mut a := Span(1, 5)\n mut b := Span(1, 5)\n a.lo, b.hi = 2, 6\n 0 }}"),
        "lies in another struct value than an earlier place",
    );
    err(&format!("{SPAN}u8 main() {{ mut a := Span(1, 5)\n a.lo, a.lo = 2, 3\n 0 }}"), "may overlap an earlier place");
    // no other place may write the struct value or what it is reached by
    let outside = "lies in no field with a condition, but another does";
    err(&format!("{SPAN}u8 main() {{ mut a := Span(1, 5)\n a, a.hi = Span(1, 2), 6\n 0 }}"), outside);
    err(&format!("{SPAN}u0 f(&mut Span a, &mut Span b) {{ *a, b.hi = Span(1, 2), 6 }}\nu8 main() {{ 0 }}"), outside);
    err(&format!("{SPAN}u8 main() {{ mut ss := [Span(1, 5)]\n mut i := 0usize\n i, ss[i].hi = 0, 6\n 0 }}"), outside);
    // any number of values of move types: their old values are destroyed after the last write
    let buf = "struct B([u8] a, [u8] b, usize n: n <= a.len && n <= b.len)\n";
    ok(&format!("{buf}u8 main() {{ mut x := B(new [u8], new [u8], 0)\n x.a, x.b = new [u8], new [u8]\n 0 }}"));
}
