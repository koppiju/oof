//! Overflow and bounds checks that the facts of the conditions prove (`conditions::checks`): what the range and
//! bounds analyses do not know, such as the conditions of struct fields.

use super::*;
use crate::datastructures::ir::ast::BinOp::{Mul, Sub};

/// Structs with field conditions: an order between two fields, and bounds of one field.
const STRUCTS: &str = "@copy struct Q(u32 x, u32 z: z > x)\n@copy struct B(usize n: n > 0 && n <= 64)\n";

/// Compiles `src` after [`STRUCTS`], with an empty `main`.
fn compile(src: &str) -> Out {
    run(&format!("{STRUCTS}{src}\nu8 main() {{ 0 }}"))
}

#[test]
fn field_conditions_prove_overflow_checks() {
    // two fields related by a condition, read from a value, through a link and in an element
    assert!(compile("u32 f(Q q) { q.z - q.x }").all_unchecked("f"));
    assert!(compile("u32 f(&Q q) { q.z - q.x }").all_unchecked("f"));
    assert!(compile("u32 f([Q; 4] qs, usize i: i < 4) { qs[i].z - qs[i].x }").all_unchecked("f"));
    // the bounds of one field
    assert!(compile("usize f(B b) { b.n - 1 }").all_unchecked("f"));
    assert!(compile("usize f(B b) { b.n * 1000 + b.n }").all_unchecked("f"));
    // copies of the fields keep the conditions
    assert!(compile("u32 f(&Q q) { z := q.z\n x := q.x\n z - x }").all_unchecked("f"));
}

/// The results of `@pure` calls are values: `n.max(1)` is at least the `n` it was computed from, after `n` changed.
#[test]
fn pure_calls_relate_their_results() {
    let src = "usize f(usize n0) { mut n := n0\n v := n\n n = n.max(1)\n n - v }";
    assert!(compile(src).all_unchecked("f"));
    assert_eq!(compile("usize f(usize n0) { mut n := n0\n v := n\n n = n.min(5)\n n - v }").checked("f"), vec![Sub]);
}

#[test]
fn field_conditions_prove_bounds_checks() {
    let o = compile("u8 f([u8; 64] a, B b) { a[b.n - 1] }");
    assert!(o.all_proven("f", RtKind::BoundsCheck));
    assert!(o.all_unchecked("f"));
    let o = compile("u8 f([u8; 64] a, B b) { a[b.n] }");
    assert!(!o.all_proven("f", RtKind::BoundsCheck), "`n` may be 64");
}

/// The conditions relate the fields of one struct value at one time: values of other struct values, of other
/// elements and of fields that changed in between are not related.
#[test]
fn unrelated_values_keep_their_checks() {
    assert_eq!(compile("u32 f(Q p, Q q) { p.z - q.x }").checked("f"), vec![Sub]);
    let elements = "u32 f([Q; 4] qs, usize i: i < 4, usize j: j < 4) { qs[i].z - qs[j].x }";
    assert_eq!(compile(elements).checked("f"), vec![Sub]);
    // the field changes through the link after its copy
    let bump = "u0 bump(&mut Q q) { if q.z < 1000 { q.x, q.z = q.z, q.z + 1 } }\n";
    assert_eq!(compile(&format!("{bump}u32 f(&mut Q q) {{ z := q.z\n bump(q)\n z - q.x }}")).checked("f"), vec![Sub]);
    let rewritten = "u32 f(&mut Q q, u32 v) { z := q.z\n if v < 1000 { q.x, q.z = v, v + 1 }\n z - q.x }";
    assert_eq!(compile(rewritten).checked("f"), vec![Sub]);
}

/// A condition with `||` gives no order, and a bound one disjunct gives is not one of the condition.
#[test]
fn disjunctions_give_no_facts() {
    let src = "@copy struct R(u32 a, u32 b: b > a || b == 0)\nu32 f(R r) { r.b - r.a }";
    assert_eq!(compile(src).checked("f"), vec![Sub]);
    // the fact engine does not multiply unknown values
    assert_eq!(compile("usize f(B b, usize k) { b.n * k }").checked("f"), vec![Mul]);
}

