//! Conditions proven where they are written (D215): `ensure c` and loop invariants.

use super::*;
use crate::datastructures::ir::hir::Claim;
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase};

/// The claims (`ensure` conditions and loop invariants) of `main`, in the order of their expressions.
fn claims(t: &Typed) -> Vec<Claim> {
    main_body(t).exprs.iter().filter_map(|e| e.kind.clone().claim_mut().cloned()).collect()
}

/// The names of the locals a claim reads, in the order of its arguments.
fn read_names(t: &Typed, c: &Claim) -> Vec<String> {
    let b = main_body(t);
    c.reads
        .iter()
        .map(|r| match b.expr(*r).kind {
            ExprKind::Local(l) => b.local(l).name.clone(),
            ref k => panic!("not a local: {k:?}"),
        })
        .collect()
}

/// `ensure c` reads the visible variables as the arguments of its condition, each once.
#[test]
fn ensure_reads_variables_as_arguments() {
    let t = ok_main("n := 3u32\nm := 4u32\nensure n < m && n > 0 && m != n");
    let cs = claims(&t);
    let [c] = cs.as_slice() else { panic!("{cs:?}") };
    assert_eq!(read_names(&t, c), vec!["n", "m"]);
    let CondExpr::And(first, _) = &c.cond.expr else { panic!("{:?}", c.cond.expr) };
    assert!(matches!(
        **first,
        CondExpr::And(ref lt, _) if matches!(**lt, CondExpr::Cmp(CmpOp::Lt, Term::Place { base: TermBase::Arg(0), .. }, Term::Place { base: TermBase::Arg(1), .. }))
    ));
    assert_eq!(c.cond.text, "n < m && n > 0 && m != n");
    // fields, lengths, arithmetic and globals are part of the fragment
    ok("u32 LIMIT = 9\nstruct P(u32 x)\nu8 main() {\n p := P(2)\n xs := [1u32, 2]\n ensure p.x * 2 < LIMIT && xs.len == 2\n 0\n}");
}

/// The condition of `ensure` stays in the fragment of conditions and names visible variables.
#[test]
fn ensure_conditions_are_in_the_fragment() {
    err_main("ensure k > 0", "cannot find `k` in this condition");
    err_main("xs := [1u32]\nensure xs[0] > 0", "this part of an `ensure` condition indexes a sequence");
    err("u32 f[T](T x) { 1 }\nu8 main() {\n ensure f(2u32) > 0\n 0\n}", "`f` is not `@pure`, so a condition cannot call it");
    ok("u32 f() { 1 }\nu8 main() {\n ensure f() > 0\n 0\n}");
    err_main("n := 3u32\nensure n", "this condition is a value of type `u32`, not a `u1`");
    // a condition in a lambda reads only the lambda's own variables, not its captures
    err_main("n := 3u32\nf := (u32 a) => { ensure n > 0\n a }", "a condition in a lambda cannot read `n`");
}

/// A loop invariant reads the variables visible before the loop, and the variable of a `for` loop over a range.
#[test]
fn loop_invariants_read_variables_before_the_loop() {
    let t = ok_main("mut s := 0u32\nfor i in 0..10u32 ensure s <= i { s = i }");
    let cs = claims(&t);
    let [c] = cs.as_slice() else { panic!("{cs:?}") };
    assert_eq!(read_names(&t, c), vec!["s", "i"]);
    ok_main("mut i := 0u32\nwhile i < 9 ensure i <= 9 { i += 1 }");
    ok_main("mut i := 0u32\nloop ensure i <= 9 { if i == 9 { break }\n i += 1 }");
    ok_main("r := 0u32..4\nmut s := 0u32\nfor i in r ensure s <= i { s = i }");
}

/// Variables that each iteration binds anew have no value at the loop's head.
#[test]
fn loop_invariants_cannot_read_iteration_variables() {
    let msg = "the loop invariant cannot read `x`, which each iteration binds anew";
    err_labeled("u8 main() {\n xs := [1u32, 2]\n for x in xs ensure x > 0 { }\n 0\n}", msg, &["`x` is bound here"]);
    err_main("xs := [(1u32, 2u32)]\nfor (x, y) in xs ensure x > 0 { }", msg);
    err_main("mut o := some(3u32)\nwhile some(x) = o ensure x > 0 { o = none }", msg);
    // the body's own variables are not visible at the head
    err_main("for i in 0..3u32 ensure k > 0 { k := 1u32 }", "cannot find `k` in this condition");
}
