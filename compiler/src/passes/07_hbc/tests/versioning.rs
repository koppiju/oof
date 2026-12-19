//! Loop versioning.

use super::*;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{BasicBlock, Local, LocalDecl, RtOpKind, Rvalue, StatementKind, TerminatorKind};
use crate::passes::hbc::dataflow::loop_heads;
use crate::passes::hbc::versioning::definitely_assigned;

/// What the blocks of a function contain.
#[derive(Debug, Default, PartialEq)]
struct Shape {
    /// guard tests (`Rvalue::Overflows`)
    overflow_tests: usize,
    /// checked `Mul`
    checked: usize,
    /// loop body blocks (ending in a jump) with unchecked `Mul` and no checked one
    fast_blocks: usize,
    bounds_checks: usize,
}

fn shape(o: &Out, f: &str) -> Shape {
    let mut shape = Shape::default();
    let count = |bb: &BasicBlock, pred: &dyn Fn(&StatementKind) -> bool| {
        bb.statements.iter().filter(|st| pred(&st.kind)).count()
    };
    for bb in &o.mir.bodies[&o.def(f)].blocks {
        let checked = count(bb, &|st| matches!(st, StatementKind::Assign(_, Rvalue::Binary(BinOp::Mul, ..))));
        let unchecked_mul = count(bb, &|st| {
            matches!(st, StatementKind::Assign(_, Rvalue::UncheckedBinary(BinOp::Mul, ..)))
        });
        let jumps = matches!(bb.terminator.kind, TerminatorKind::Goto(_));
        shape.overflow_tests += count(bb, &|st| matches!(st, StatementKind::Assign(_, Rvalue::Overflows(..))));
        shape.checked += checked;
        shape.fast_blocks += usize::from(unchecked_mul > 0 && checked == 0 && jumps);
        shape.bounds_checks += count(bb, &|st| {
            matches!(st, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckBounds { .. }))
        });
    }
    shape
}

/// The shape of `f` in `src` (followed by an empty `main`).
fn shape_of(src: &str) -> Shape {
    shape(&run(&format!("u1 any() {{ true }}\nu0 bump(&mut usize p) {{ *p += 1 }}\n{src}\nu8 main() {{ 0 }}")), "f")
}

/// Nothing was versioned: no guard, no fast copy.
fn unversioned(src: &str) -> bool {
    let shape = shape_of(src);
    shape.overflow_tests == 0 && shape.fast_blocks == 0 && shape.checked > 0
}

const ROW_SUM: &str = "f64 f([]f64 a, usize i, usize n) { mut s := 0.0\n for j in 0..n { s += a[i * n + j] }\n s }";

#[test]
fn versioning_of_an_affine_index() {
    // the guard tests `i * n` and `i * n + (n - 1)` and the bounds check of the last index; the original loop keeps
    // its checked operations and its bounds check, the copy has none
    let expected = Shape { overflow_tests: 2, checked: 1, fast_blocks: 1, bounds_checks: 1 };
    assert_eq!(shape_of(ROW_SUM), expected);
}

#[test]
fn versioning_shares_terms_and_bounds() {
    // `i * n` and `j * n` are computed once in the guard; `+ j` and `+ i` are terms of their own
    let transpose = "u0 f([]f64 m, []mut f64 t, usize n) { for i in 0..n { for j in 0..n { \
                     t[j * n + i] = m[i * n + j] + m[i * n + j] } } }";
    let shape = shape_of(transpose);
    assert_eq!((shape.overflow_tests, shape.fast_blocks), (4, 1));
    // two bounds checks stay in the original inner loop only (the second `m[i * n + j]` computes the same index
    // again: the first check subsumes it)
    assert_eq!(shape.bounds_checks, 2);
}

#[test]
fn versioning_only_of_innermost_loops() {
    // `i * n + k` belongs to the outer loop: checked once (not copied), the inner loop is versioned
    let src = "f64 f([]f64 a, usize n) { mut s := 0.0\n for i in 0..n { s += a[i * n + i]\n \
               for j in 0..n { s += a[j * n + i] } }\n s }";
    let shape = shape_of(src);
    assert_eq!((shape.overflow_tests, shape.fast_blocks), (2, 1));
    assert_eq!(shape.checked, 2);
}

#[test]
fn versioning_needs_invariant_unsigned_operands() {
    // signed arithmetic is not monotone in general
    assert!(unversioned("i64 f(i64 i, i64 n) { mut i64 s = 0\n for j in 0..n { s = (i * n + j) % 7 }\n s }"));
    // `m` changes in the loop
    assert!(unversioned(
        "usize f(usize i, usize n) { mut m := n\n mut s := 0usize\n for j in 0..n { s = i * m + j\n m = s % 5 }\n s }"
    ));
    // `m` may change through a link
    let linked = "usize f(usize i, usize n) { mut m := n\n mut s := 0usize\n \
                  for j in 0..n { s = i * m + j\n bump(&mut m) }\n s }";
    assert!(unversioned(linked));
    // a difference shrinks as the counter grows: only `i * n` is a term
    let difference = "usize f(usize i, usize n) { mut s := 0usize\n for j in 0..n { s = i * n - j }\n s }";
    assert_eq!(shape_of(difference).overflow_tests, 1);
    // operands that are not locals (a field) may change by calls
    assert!(unversioned(
        "@copy struct P(usize w)\nusize f(&P p, usize n) { mut s := 0usize\n for j in 0..n { s = p.w * n + j }\n s }"
    ));
}

#[test]
fn versioning_of_bounds_checks_needs_a_fixed_length() {
    // a growable array behind a link: its length may change, the overflow checks are versioned all the same
    let src = "f64 f(&[f64] a, usize i, usize n) { mut s := 0.0\n for j in 0..n { s += a[i * n + j] }\n s }";
    let shape = shape_of(src);
    assert_eq!((shape.overflow_tests, shape.fast_blocks, shape.bounds_checks), (2, 1, 2));
}

#[test]
fn versioning_only_of_range_loops() {
    let src = "usize f(usize i, usize n) { mut s := 0usize\n mut j := 0usize\n \
               while j < n { s = i * n + j\n j += 2 }\n s }";
    assert!(unversioned(src));
}

#[test]
fn full_mode_versions_nothing() {
    let o = run_in_mode(&format!("{ROW_SUM}\nu8 main() {{ 0 }}"), HbcMode::Full);
    assert_eq!(shape(&o, "f"), Shape { overflow_tests: 0, checked: 1, fast_blocks: 0, bounds_checks: 1 });
}

/// The guard reads only locals that hold a value on every path to the loop: a local assigned on some paths only is
/// not definitely assigned at the loop header (and so no invariant), parameters and locals assigned before are.
#[test]
fn versioning_reads_only_definitely_assigned_locals() {
    let o = run("usize f(usize i, usize n, u1 c) { mut usize m\n if c { m = n }\n mut s := 0usize\n \
                 for j in 0..n { s = i * n + j }\n s }\nu8 main() { 0 }");
    let body = &o.mir.bodies[&o.def("f")];
    let header = loop_heads(body).iter().position(|head| *head).expect("a loop");
    let assigned = definitely_assigned(body)[header].clone().expect("the loop is reachable");
    let local = |name: &str| {
        let named = |decl: &LocalDecl| decl.name.as_deref() == Some(name);
        Local(body.locals.iter().position(named).expect("a local of that name") as u32)
    };
    assert!(!assigned.contains(&local("m")));
    assert!(["i", "n", "c", "s"].iter().all(|name| assigned.contains(&local(name))));
    // the loop variable gets its value in the loop
    assert!(!assigned.contains(&local("j")));
}
