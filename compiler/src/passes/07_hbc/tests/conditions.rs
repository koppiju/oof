//! Conditions (D86): obligations of preconditions at calls, facts in callees.

use super::*;
use crate::datastructures::instrumentation::{HbcMode, ReasonKind, SolverSettings};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{RtKind, Rvalue, StatementKind, TerminatorKind};
use crate::passes::hbc::Settings;

/// Compiles `src` and returns the messages of the precondition errors and of the precondition checks that remain
/// (as static mode reports them).
pub(super) fn condition_errors(src: &str) -> Vec<String> {
    run(src).errors().into_iter().filter(|m| m.contains("precondition")).collect()
}

#[track_caller]
pub(super) fn proven(src: &str) {
    let errors = condition_errors(src);
    assert!(errors.is_empty(), "unexpected: {errors:#?}\nin:\n{src}");
}

#[track_caller]
pub(super) fn rejected(src: &str, needle: &str) {
    let errors = condition_errors(src);
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}\nin:\n{src}");
}

const DIV: &str = "i32 div(i32 a, i32 b: b != 0) { a / b }\n";

#[test]
fn dominating_tests_prove_preconditions() {
    proven(&format!("{DIV}i32 f(i32 x) {{ if x != 0 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}i32 f(i32 x) {{ if x == 0 {{ return 0 }}\n div(1, x) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}i32 f(i32 x) {{ if x > 3 && x < 9 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}i32 f(i32 x) {{ y := x\n if y < 0 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    rejected(
        &format!("{DIV}i32 f(i32 x) {{ if x > 0 || x < -5 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"),
        "is not known to hold",
    );
}

/// `!c` implies with the other value what `c` implies: the parts of `a && b` hold on the `false` edge of `!(a && b)`.
#[test]
fn negated_conjunctions_prove_preconditions() {
    let any = "u1 any() { true }\n";
    proven(&format!("{DIV}{any}i32 f(i32 x) {{ if !(x != 0 && any()) {{ return 0 }}\n div(1, x) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}{any}i32 f(i32 x) {{ if x == 0 || any() {{ return 0 }}\n div(1, x) }}\nu8 main() {{ 0 }}"));
    rejected(
        &format!("{DIV}{any}i32 f(i32 x) {{ if !(x != 0 || any()) {{ return 0 }}\n div(1, x) }}\nu8 main() {{ 0 }}"),
        "is not known to hold",
    );
}

#[test]
fn facts_end_at_writes() {
    let src = format!("{DIV}i32 f(i32 x) {{ mut y := x\n if y != 0 {{ y = x - 1\n div(1, y) }} else {{ 0 }} }}\nu8 main() {{ 0 }}");
    rejected(&src, "the precondition `y != 0` of `div` is not known to hold here");
    // a call may change a global
    let src = format!("@tls mut i32 g = 1\nu0 h() {{ g = 0 }}\n{DIV}i32 f() {{ if g != 0 {{ h()\n div(1, g) }} else {{ 0 }} }}\nu8 main() {{ 0 }}");
    rejected(&src, "the precondition `g != 0` of `div` is not known to hold here");
}

/// A shared link cannot write its target: facts about a local survive the calls its shared links are passed to,
/// but not those a `mut` link to it is passed to.
#[test]
fn shared_links_keep_the_facts_of_their_target() {
    let fib = "usize peek(&usize p) { *p }\nu0 bump(&mut usize p) { *p = 1000 }\n\
               usize fib(usize n: n <= 100) {\n if n <= 1 { return n }\n discard peek(&n)\n fib(n - 1) + fib(n - 2) }";
    proven(&format!("{fib}\nu8 main() {{ 0 }}"));
    let bumped = "usize bump_fib(usize n: n <= 100) {\n if n <= 1 { return n }\n mut m := n\n bump(&mut m)\n fib(m - 1) }";
    rejected(&format!("{fib}\n{bumped}\nu8 main() {{ 0 }}"), "the precondition `(m - 1) <= 100` of `fib`");
}

/// A link to a place reached through another link keeps pointing to the old place when that link is assigned:
/// what is read through it is no longer the value at the place as it is written.
#[test]
fn link_targets_end_when_the_link_they_are_reached_through_changes() {
    let get = "struct S(usize n)\ni32 get([]i32 xs, usize i: i < xs.len) { xs[i] }\n";
    let stale = "i32 g(&S a, &S b, []i32 xs) { mut &S p = a\n q := &p.n\n p = b\n \
                 if *q < xs.len { return get(xs, p.n) }\n 0 }";
    rejected(&format!("{get}{stale}\nu8 main() {{ 0 }}"), "is not known to hold");
    let same = "i32 g(&S a, []i32 xs) { p := a\n q := &p.n\n if *q < xs.len { return get(xs, p.n) }\n 0 }";
    proven(&format!("{get}{same}\nu8 main() {{ 0 }}"));
}

/// The facts that hold depending on a condition end with the condition's temporary, those about values stay: a test
/// before many unwrapped optionals (each a condition that dies at the end of its statement) still proves the
/// precondition after them, and the parts of a later `a && b` still hold where it is true.
#[test]
fn facts_outlive_the_conditions_of_later_statements() {
    let unwraps: String = (0..12).map(|k| format!(" y{k} := o else {k}\n")).collect();
    proven(&format!("{DIV}i32 f(i32 x, ?i32 o) {{ if x == 0 {{ return 0 }}\n{unwraps} div(1, x) }}\nu8 main() {{ 0 }}"));
    let both = format!("i32 f(i32 x, ?i32 o) {{\n{unwraps} if x != 0 && o != none {{ div(1, x) }} else {{ 0 }} }}");
    proven(&format!("{DIV}{both}\nu8 main() {{ 0 }}"));
}

#[test]
fn callers_use_their_own_preconditions_and_arithmetic() {
    proven(&format!("{DIV}i32 f(i32 x: x > 2) {{ div(1, x) + div(1, x - 2) }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{DIV}i32 f(i32 x: x > 2) {{ div(1, x - 3) }}\nu8 main() {{ 0 }}"), "does not hold");
    rejected(&format!("{DIV}i32 f(i32 x: x > 2) {{ div(1, x - 5 + 2) }}\nu8 main() {{ 0 }}"), "does not hold");
}

#[test]
fn constants_refute_preconditions() {
    rejected(&format!("{DIV}u8 main() {{ discard div(1, 0)\n 0 }}"), "the precondition `0 != 0` of `div` never holds here");
    proven(&format!("{DIV}u8 main() {{ discard div(1, 2)\n 0 }}"));
}

#[test]
fn lengths_of_arrays_and_slices() {
    let get = "u32 get([]u32 xs, usize i: i < xs.len) { xs[i] }\n";
    proven(&format!("{get}u32 f([]u32 v) {{ if v.len > 0 {{ get(v, 0) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{get}u32 f() {{ a := [1u32, 2]\n get(a[..], 1) }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{get}u32 f() {{ a := [1u32, 2]\n get(a[..], 2) }}\nu8 main() {{ 0 }}"), "never holds");
}

/// The divisions of the function `f`, each with whether it keeps its check.
pub(super) fn divisions(out: &Out, f: &str) -> Vec<bool> {
    let statements = out.mir.bodies[&out.def(f)].blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(BinOp::Div, ..)) => Some(true),
            StatementKind::Assign(_, Rvalue::UncheckedBinary(BinOp::Div, ..)) => Some(false),
            _ => None,
        })
        .collect()
}

#[test]
fn preconditions_remove_bounds_and_division_checks() {
    let out = run("u32 get([]u32 xs, usize i: i < xs.len) { xs[i] }\nu32 per(u32 t, u32 n: n > 0) { t / n }\nu8 main() { 0 }");
    assert!(out.all_proven("get", RtKind::BoundsCheck));
    assert_eq!(divisions(&out, "per"), vec![false]);
}

/// A value that differs from an end of its type's range lies inside it: `i != 0` of an unsigned `i` is `i >= 1`, which
/// the result of `d.max(i)` keeps. The fact engine knows it (without the solver, which would find it too).
#[test]
fn differences_from_the_ends_of_a_range_are_orders() {
    let facts_only = |src: String| {
        let solver = SolverSettings { enabled: false, ..SolverSettings::default() };
        run_with(&format!("{src}\nu8 main() {{ 0 }}"), Settings { solver, ..HbcMode::Optimized.into() })
    };
    let div = |c: &str| format!("u32 f(u32 t, u32 d, u32 i) {{ if i == {c} {{ return 0 }}\n t / d.max(i) }}");
    assert_eq!(divisions(&facts_only(div("0")), "f"), vec![false]);
    assert_eq!(divisions(&facts_only(div("1")), "f"), vec![true]);
    // as a precondition, and at the upper end of a signed type
    let per = "u32 per(u32 t, u32 k: k > 0) { t / k }\n";
    let call = facts_only(format!("{per}u32 f(u32 t, u32 d, u32 i) {{ if i == 0 {{ return 0 }}\n per(t, d.max(i)) }}"));
    assert!(call.hbc.diags.iter().all(|d| !d.msg.contains("precondition")), "{:?}", call.hbc.diags);
    assert!(call.unproven_preconditions().is_empty(), "{:?}", call.unproven_preconditions());
    let add = |c: &str| format!("i8 f(i8 x, u32 k: k > 0) {{ if x == {c} {{ return 0 }}\n x.max(-5) + 1 }}");
    assert!(facts_only(add("127")).all_unchecked("f"));
    assert!(!facts_only(add("126")).all_unchecked("f"));
}

/// A cast keeps the value, and with it the facts, where the value fits the target type: always for a widening cast,
/// for a narrowing or sign-changing one where the facts bound the value to the target's range. A value that may wrap
/// keeps nothing.
#[test]
fn casts_keep_facts_where_the_value_fits() {
    let needs = "u32 need(u32 n: n > 0) { n }\nu8 need8(u8 n: n > 0) { n }\nu64 big(u64 n: n > 100) { n }\n";
    let with = |f: &str| format!("{needs}{f}\nu8 main() {{ 0 }}");
    proven(&with("u64 f(u32 k) { if k > 200 { big(k as u64) } else { 101 } }"));
    proven(&with("u32 f([]u32 xs: xs.len > 0 && xs.len <= 1000) { need(xs.len as u32) }"));
    proven(&with("u64 f(i32 x) { if x > 100 { big(x as u64) } else { 101 } }"));
    proven(&with("u8 f(u32 k) { if k > 0 && k < 256 { need8(k as u8) } else { 1 } }"));
    proven(&with("u8 f(u1 b) { if b { need8(b as u8) } else { 1 } }"));
    let unknown = "is not known to hold";
    // the value may wrap: 256 as u8 is 0, a negative i32 is a large u64, 2^32 as u32 is 0
    rejected(&with("u8 f(u32 k) { if k > 0 { need8(k as u8) } else { 1 } }"), unknown);
    rejected(&with("u8 f(u32 k: k == 256) { need8(k as u8) }"), unknown);
    rejected(&with("u64 f(i32 x) { if x != 0 { big(x as u64) } else { 101 } }"), unknown);
    rejected(&with("u32 f(i64 x: x > 0) { need(x as u32) }"), unknown);
    rejected(&with("u32 f([]u32 xs: xs.len > 0) { need(xs.len as u32) }"), unknown);
    // the divisor of a division, also through a copy (without the solver)
    let facts_only = |src: String| {
        let solver = SolverSettings { enabled: false, ..SolverSettings::default() };
        run_with(&format!("{src}\nu8 main() {{ 0 }}"), Settings { solver, ..HbcMode::Optimized.into() })
    };
    let out = facts_only("u64 f([]u32 xs: xs.len > 0, u64 t) { t / xs.len as u64 }\n\
                          u64 g(u32 k, u64 t) { if k > 0 { d := k as u64\n t / d } else { 0 } }\n\
                          u32 h(u64 k, u32 t) { if k > 0 { t / k as u32 } else { 0 } }".to_string());
    assert_eq!(divisions(&out, "f"), vec![false]);
    assert_eq!(divisions(&out, "g"), vec![false]);
    assert_eq!(divisions(&out, "h"), vec![true]);
}

/// A branch that the facts show not to be taken leads to no state (the joins after it would lose what the other
/// paths know); its divisions are never run.
#[test]
fn divisions_after_edges_that_are_not_taken_need_no_check() {
    let out = run("u32 f(u32 t, u32 n) { c := true\n if c { return 0 }\n t / n }\n\
                   u32 g(u32 t, u32 n, u1 c) { if c { return 0 }\n t / n }\nu8 main() { 0 }");
    assert_eq!(divisions(&out, "f"), vec![false]);
    assert_eq!(divisions(&out, "g"), vec![true]);
}

#[test]
fn signed_divisions_need_more_than_a_nonzero_divisor() {
    let out = run("i32 f(i32 a, i32 b: b != 0) { a / b }\ni32 g(i32 a, i32 b: b > 0) { a / b }\nu8 main() { 0 }");
    let checked = |f: &str| {
        out.mir.bodies[&out.def(f)]
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .any(|st| matches!(st.kind, StatementKind::Assign(_, Rvalue::Binary(BinOp::Div, ..))))
    };
    // `i32::MIN / -1` overflows
    assert!(checked("f"));
    assert!(!checked("g"));
}

const SUM: &str = "i64 sum([]i64 a: n * n <= a.len, usize n) {\n mut i64 s = 0\n \
                   for i in 0..n {\n for j in 0..n { s += a[i * n + j] }\n }\n s }\n";

/// The arithmetic of a precondition (Q101) is known where its value was computed before: by a test or an `assume`,
/// or by the caller's own precondition.
#[test]
fn arithmetic_preconditions_are_proven_by_computations_before_the_call() {
    proven(&format!("{SUM}i64 f([]i64 a, usize n) {{ if n * n <= a.len {{ sum(a, n) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{SUM}i64 f([]i64 a, usize n) {{ assume n * n <= a.len\n sum(a, n) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{SUM}i64 f([]i64 a: n * n <= a.len, usize n) {{ m := n\n sum(a, m) }}\nu8 main() {{ 0 }}"));
    // the products of two tests are the same value
    proven(&format!(
        "{SUM}i64 f([]i64 a, []i64 b, usize n) {{ if n * n <= a.len && n * n <= b.len {{ sum(a, n) + sum(b, n) }} else {{ 0 }} }}\n\
         u8 main() {{ 0 }}"
    ));
    rejected(&format!("{SUM}i64 f([]i64 a, usize n) {{ sum(a, n) }}\nu8 main() {{ 0 }}"), "`n * n <= a.len` of `sum` is not known");
    // the product of other values is another one; the solver could relate them (`(n - 1) * (n - 1) <= n * n`), but
    // the product of the own precondition is computed unchecked at entry, and the solver does not take it as exact
    rejected(
        &format!("{SUM}i64 f([]i64 a: n * n <= a.len, usize n) {{ if n > 1 {{ sum(a, n - 1) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"),
        "is not known to hold",
    );
    rejected(
        &format!("{SUM}i64 f([]i64 a: n * n <= a.len, usize n) {{ sum(a, n + 1) }}\nu8 main() {{ 0 }}"),
        "is not known to hold",
    );
}

#[test]
fn arithmetic_of_constants_is_folded() {
    proven(&format!("{SUM}i64 f() {{ xs := [1i64, 2, 3, 4]\n sum(&xs, 2) }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{SUM}i64 f() {{ xs := [1i64, 2, 3, 4]\n sum(&xs, 3) }}\nu8 main() {{ 0 }}"), "`3 * 3 <= xs.len` of `sum` never holds");
    // a product computed from values known as constants is the constant
    proven(&format!("{SUM}i64 f([]i64 a) {{ usize n = 3\n if n * n <= a.len {{ sum(a, n) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
}

/// `x + c` and `x - c` are offsets of `x`: they are known wherever `x` is, if they fit into their type.
#[test]
fn offsets_are_known_where_they_are_defined() {
    let next = "i64 next([]i64 xs, usize i: i + 1 < xs.len) { xs[i + 1] }\n";
    proven(&format!("{next}i64 f([]i64 xs, usize i) {{ if i + 1 < xs.len {{ next(xs, i) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{next}i64 f([]i64 xs, usize i) {{ if i < xs.len - 1 && xs.len > 0 {{ next(xs, i) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{next}i64 f([]i64 xs, usize i) {{ if i < xs.len {{ next(xs, i) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"), "is not known");
    // `n - 1` is undefined for `n == 0`: the precondition is not known to hold, although `0 - 1 < 10` would be true
    let below = "u0 below(usize n: n - 1 < 10) { }\n";
    rejected(&format!("{below}u0 f(usize n) {{ if n < 5 {{ below(n) }} }}\nu8 main() {{ 0 }}"), "is not known to hold");
    proven(&format!("{below}u0 f(usize n) {{ if n < 5 && n > 0 {{ below(n) }} }}\nu8 main() {{ 0 }}"));
}

/// In the function, the arithmetic of its preconditions is computed without checks at its start: the bounds of
/// `a[i * n + j]` follow from the product rule, and neither the index nor its parts can overflow.
#[test]
fn arithmetic_preconditions_remove_bounds_and_overflow_checks() {
    let out = run(&format!("{SUM}u8 main() {{ 0 }}"));
    assert!(out.all_proven("sum", RtKind::BoundsCheck));
    let checked_index_arithmetic = out.mir.bodies[&out.def("sum")]
        .blocks
        .iter()
        .flat_map(|bb| &bb.statements)
        .any(|st| matches!(st.kind, StatementKind::Assign(_, Rvalue::Binary(BinOp::Mul, ..))));
    assert!(!checked_index_arithmetic);
}

/// A precondition the analysis does not prove keeps its runtime check, residual with the reason; a proven one
/// leaves no check and no evaluation of the condition, also not of a `@pure` call in it (D-2026-12-22l).
#[test]
fn unproven_preconditions_keep_their_checks() {
    let src = format!("{DIV}i32 f(i32 x) {{ div(1, x) }}\ni32 g(i32 x) {{ if x != 0 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}");
    let out = run(&src);
    assert!(out.hbc.diags.is_empty(), "{:?}", out.hbc.diags);
    assert_eq!(out.reasons("f", RtKind::PreconditionCheck), vec![ReasonKind::UnprovenPrecondition]);
    assert_eq!(out.remaining_ops("f"), vec![RtKind::PreconditionCheck]);
    // (the solver finds the input `x = 0`: static mode would say that the precondition does not hold)
    assert_eq!(out.unproven_preconditions(), vec!["the precondition `x != 0` of `div` does not hold here"]);
    assert!(out.all_proven("g", RtKind::PreconditionCheck));
    assert!(out.remaining_ops("g").is_empty());
    let pure = "@pure\nu1 even(u32 n) { n % 2 == 0 }\nu32 half(u32 n: even(n)) { n / 2 }\n\
                u32 h(u32 n: even(n)) { half(n) }\nu8 main() { 0 }";
    let out = run(pure);
    assert!(out.all_proven("h", RtKind::PreconditionCheck));
    let calls = out.mir.bodies[&out.def("h")].blocks.iter().filter(|bb| {
        matches!(&bb.terminator.kind, TerminatorKind::Call { .. })
    });
    assert_eq!(calls.count(), 1, "only the call of `half` is left");
}

/// The full mode keeps every precondition check, the proven ones too; a refuted precondition is an error in every
/// mode.
#[test]
fn full_mode_keeps_precondition_checks() {
    let src = format!("{DIV}i32 g(i32 x) {{ if x != 0 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}");
    assert_eq!(run_in_mode(&src, HbcMode::Full).remaining_ops("g"), vec![RtKind::PreconditionCheck]);
}

#[test]
fn obligations_are_checked_in_full_mode_too() {
    let out = run_in_mode(&format!("{DIV}u8 main() {{ discard div(1, 0)\n 0 }}"), HbcMode::Full);
    assert!(out.hbc.diags.iter().any(|d| d.msg.contains("never holds")));
}

/// The messages of the errors of conditions of variables.
fn variable_errors(src: &str) -> Vec<String> {
    run(src).hbc.diags.iter().map(|d| d.msg.clone()).filter(|m| m.contains("the condition")).collect()
}

#[test]
fn writes_establish_the_conditions_of_variables() {
    let ok = "u8 main() {\n mut u32 y: y > 3 = 4\n y += 2\n y = y - 1\n u32 x: x > 9 = 10\n y = x\n 0\n}";
    assert!(variable_errors(ok).is_empty(), "{:?}", variable_errors(ok));
    let src = "u8 main() {\n mut u32 y: y > 3 = 4\n y -= 1\n 0\n}";
    assert_eq!(variable_errors(src), vec!["the condition `y > 3` of `y` never holds after this assignment"]);
    let src = "u32 any(u32 n) { n }\nu8 main() {\n mut u32 y: y > 3 = 4\n y = any(7)\n 0\n}";
    assert_eq!(variable_errors(src), vec!["the condition `y > 3` of `y` is not known to hold after this assignment"]);
    // (the result range summary of a function returning 7 proves it)
    assert!(variable_errors(&src.replace("u32 any(u32 n) { n }", "u32 any(u32 n) { 7 }")).is_empty());
    let src = "u32 any(u32 n) { n }\nu8 main() {\n mut u32 y: y > 3 = 4\n v := any(7)\n if v > 5 { y = v }\n 0\n}";
    assert!(variable_errors(src).is_empty());
    assert_eq!(variable_errors("u32 g: g > 1 = 0\nu8 main() { 0 }"), vec!["the condition `g > 1` of `g` never holds after this assignment"]);
}

#[test]
fn conditions_of_variables_are_facts_where_they_are_read() {
    let per = "u32 per(u32 t, u32 k: k > 0) { t / k }\n";
    // a global's condition holds after any call: every write establishes it
    proven(&format!("{per}@tls mut u32 g: g > 2 = 3\nu0 h() {{ g = 9 }}\nu32 f() {{ h()\n per(1, g) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{per}u32 f() {{ mut u32 x: x != 0 = 1\n x = 5\n per(1, x) }}\nu8 main() {{ 0 }}"));
    // facts about values captured by a context carry over into it
    proven(&format!("{per}u8 main() {{ u32 b = 4\n p := thread::spawn {{ per(8, b) }}\n discard p->join()\n 0 }}"));
}

/// A link to a place reached through another link (`c = &*count` for a captured `count`) does not take the address
/// of that link: the link keeps its target while values are written through it, so the write establishes the
/// condition of the target.
#[test]
fn writes_through_a_link_to_a_captured_variable_keep_its_target() {
    let src = "u8 main() {\n sync u32 count: count > 0 = 1\n p := thread::spawn {\n lock count as mut c { c += 1 }\n }\n \
               p->join()\n lock count as c { if c == 0 { return 1 } }\n 0\n}";
    assert_eq!(variable_errors(src), Vec::<String>::new());
}

#[test]
fn verdicts_do_not_depend_on_the_order_of_facts() {
    // `q` is 0 and `assume q > 0` holds after the assumption: the rest of `main` is unreachable, so the condition of
    // `c` holds there. The facts reach the write of `c` only if every path represents them the same way (the call
    // renames the facts about `cs` to its copies `q` and `x.f`; the loop and the `if` join paths). Each run uses
    // differently seeded hash sets, so an order-dependent choice shows up as runs that disagree.
    let src = "struct S(i32 v, i32 f)\ni32 id(i32 x) { x }\nu8 main() {\n mut i32 cs = 0\n x := new S(32, cs)\n \
               q := cs\n assume q > 0\n mut [i32] xs = new [i32]\n for y in xs {\n }\n cs = id(cs)\n \
               mut i32 c: c > 0 = 2\n w := x.v\n if w > 0 {\n c = w\n }\n c = c - 1\n 0\n}";
    for _ in 0..24 {
        assert_eq!(variable_errors(src), Vec::<String>::new());
    }
}

/// The length rules of the bounds analysis (`lengths`): a write into an element, a call and a copy of the link keep
/// a length; a remainder by the length is below it; a growable array passed as a slice has its length.
#[test]
fn lengths_survive_what_cannot_change_them() {
    proven("u0 q([]mut i64 a, usize hi: hi <= a.len) { if hi < 2 { return }\n a[0] = 1\n q(a, hi - 1)\n a[1] = 2\n \
            q(a, hi) }\nu8 main() { 0 }");
    proven("u0 r(&mut [i64] v, usize i: i < v.len) { v[i] = 0 }\n\
            u0 m(&mut [i64] v, usize x) { if v.len < 1 { return }\n n := v.len\n k := x % n\n r(v, k) }\n\
            u8 main() { 0 }");
    proven("u0 q([]mut i64 a, usize hi: hi <= a.len) { }\n\
            u8 main() { mut w := new [1 as i64, 2]\n if 2 <= w.len { q(&mut w, 2) }\n 0 }");
}

/// What may change a length still ends the fact: a `pop` through the link, a callee given a link to the array.
#[test]
fn lengths_end_where_they_may_change() {
    rejected(
        "u0 r(&mut [i64] v, usize i: i < v.len) { v[i] = 0 }\n\
         u0 m(&mut [i64] v) { if v.len < 1 { return }\n n := v.len - 1\n discard v.pop()\n r(v, n) }\nu8 main() { 0 }",
        "is not known to hold",
    );
    rejected(
        "u0 r(&mut [i64] v, usize i: i < v.len) { discard v.pop() }\n\
         u8 main() { mut w := new [1 as i64, 2]\n n := w.len\n for i in 0..n { r(&mut w, i) }\n 0 }",
        "is not known to hold",
    );
}

/// A condition read through a link argument is written as the program would write it: `ents.len`, not
/// `(&mut ents).len`.
#[test]
fn conditions_through_link_arguments_read_as_written() {
    rejected(
        "u0 r(&mut [i64] v, usize i: i < v.len) { v[i] = 0 }\n\
         u8 main() { mut ents := new [1 as i64, 2]\n r(&mut ents, 5)\n 0 }",
        "the precondition `5 < ents.len` of `r`",
    );
}

/// The facts of every part of `a && b && c` reach the body of a `while` (whose condition is joined again in every
/// round of the analysis), and the later parts see the earlier ones; the `else` side learns nothing.
#[test]
fn facts_of_all_parts_of_a_conjunction_reach_a_loop_body() {
    let r = "u0 r([]mut i64 a, usize i: i < a.len) { a[i] = 0 }\n";
    proven(&format!(
        "{r}u0 f([]mut i64 a, usize lo, usize i, i64 x) {{ mut j := i\n \
         while j > lo && j <= a.len && a[j - 1] > x {{ r(a, j - 1)\n j -= 1 }} }}\nu8 main() {{ 0 }}"
    ));
    proven(&format!(
        "{r}u0 f([]mut i64 a, usize i) {{ mut j := i\n while j > 0 && j <= a.len {{ r(a, j - 1)\n j -= 1 }} }}\n\
         u8 main() {{ 0 }}"
    ));
    rejected(
        &format!("{r}u0 f([]mut i64 a, usize j) {{ if j > 0 && j <= a.len {{ }} else {{ r(a, j - 1) }} }}\n\
                  u8 main() {{ 0 }}"),
        "is not known to hold",
    );
}

/// A caller knows the length of a growable array it built by pushes (a literal, a loop pushing once per round of its
/// counter), and loses it where a round may push nothing.
#[test]
fn callers_know_lengths_from_pushes() {
    let r = "u0 r(&mut [i64] v, usize i: i < v.len) { v[i] = 0 }\n";
    proven(&format!(
        "{r}u8 main() {{ mut w := new [i64]\n for i in 0..10 {{ w.push(0) }}\n r(&mut w, 9)\n \
         mut z := new [1 as i64, 2, 3]\n r(&mut z, 2)\n 0 }}"
    ));
    rejected(
        &format!(
            "{r}u8 main() {{ mut w := new [i64]\n for i in 0..10 {{ if i > 3 {{ w.push(0) }} }}\n r(&mut w, 9)\n 0 }}"
        ),
        "is not known to hold",
    );
}

/// A caller knows that `lo + (hi - lo) / 2` lies between `lo` and `hi` (merge sort's recursive calls).
#[test]
fn callers_know_midpoints() {
    proven("u0 ms([]mut i64 a, usize lo, usize hi: hi <= a.len) { if hi - lo < 2 { return }\n \
            mid := lo + (hi - lo) / 2\n ms(a, lo, mid)\n ms(a, mid, hi) }\nu8 main() { 0 }");
    // `(lo + hi) / 2 + 1` is at most `hi` for `hi >= lo + 2`: the solver shows it (D216), `+ 2` is one too many
    proven(
        "u0 ms([]mut i64 a, usize lo, usize hi: hi <= a.len) { if hi < lo + 2 { return }\n \
         mid := (lo + hi) / 2 + 1\n ms(a, lo, mid) }\nu8 main() { 0 }",
    );
    rejected(
        "u0 ms([]mut i64 a, usize lo, usize hi: hi <= a.len) { if hi < lo + 2 { return }\n \
         mid := (lo + hi) / 2 + 2\n ms(a, lo, mid) }\nu8 main() { 0 }",
        "is not known to hold",
    );
}

/// `w[..]` has the length of the growable array `w`, and a push to another local array (of the same type, with its
/// address taken) keeps it.
#[test]
fn slices_of_arrays_have_their_length() {
    proven(
        "u0 r([]i64 a, usize i: i < a.len) { }\nu0 look(&[i64] v) { }\n\
         u8 main() { mut w := new [i64]\n mut z := new [i64]\n for i in 0..10 { w.push(0)\n z.push(1) }\n \
         s := w[..]\n r(s, 9)\n look(&w)\n look(&z)\n 0 }",
    );
}

/// A caller's precondition check keeps a length across a call whose length summary does not resize the array.
#[test]
fn callers_use_length_summaries() {
    let r = "u0 r(&mut [u64] v, usize i: i < v.len) { v[i] = 0 }\n";
    proven(&format!(
        "{r}u0 look(&mut [u64] v) {{ v[0] = 1 }}\n\
         u8 main() {{ mut v := new [1 as u64, 2, 3]\n look(&mut v)\n r(&mut v, 2)\n 0 }}"
    ));
    rejected(
        &format!(
            "{r}u0 shrink(&mut [u64] v) {{ discard v.pop() }}\n\
             u8 main() {{ mut v := new [1 as u64, 2, 3]\n shrink(&mut v)\n r(&mut v, 2)\n 0 }}"
        ),
        "is not known to hold",
    );
}

/// A link parameter passed on to a callee is copied into a temporary and then ends: the facts about the places
/// reached through it are kept through the copy, so the callee's precondition over them is proven.
#[test]
fn facts_through_link_parameters_reach_calls_that_pass_them_on() {
    let ts = "struct Ts([u32] tokens, usize pointer)\nu32 next(&mut Ts ts: ts.pointer < ts.tokens.len) { 0 }\n";
    let bump = "u0 bump(&mut Ts ts) { ts.pointer += 1 }\n";
    let f = |body: &str| format!("{ts}{bump}u32 f(&mut Ts ts) {{\n{body}\n0 }}\nu8 main() {{ 0 }}");
    proven(&f("assume ts.pointer < ts.tokens.len\ndiscard next(ts)"));
    proven(&f("if ts.pointer < ts.tokens.len { discard next(ts) }"));
    proven(&f("ts.pointer += 1\nif ts.pointer >= ts.tokens.len { return 0 }\ndiscard next(ts)"));
    proven(&f("x := if ts.pointer < ts.tokens.len { next(ts) } else { 0 }\ndiscard x"));
    // recursion: the callee is the function itself
    proven(&format!(
        "{ts}u32 rec(&mut Ts ts: ts.pointer < ts.tokens.len) {{\n ts.pointer += 1\n \
         if ts.pointer < ts.tokens.len {{ rec(ts) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"
    ));
    let unproven = "the precondition `ts.pointer < ts.tokens.len` of `next` is not known to hold here";
    rejected(&f("if ts.pointer < ts.tokens.len { ts.pointer += 1\ndiscard next(ts) }"), unproven);
    rejected(&f("if ts.pointer < ts.tokens.len { bump(ts)\ndiscard next(ts) }"), unproven);
    // a write through a copy of the link
    rejected(&f("if ts.pointer < ts.tokens.len { t := ts\nt.pointer += 1\ndiscard next(ts) }"), unproven);
}

/// Facts about places behind links survive the calls whose write summaries (`writes`) cannot write them: a call
/// that writes no value of an overlapping type keeps `ts.pointer < ts.tokens.len` (a lookup in a map and a clone of
/// its value, as a parser's operator loop does).
#[test]
fn facts_behind_links_survive_calls_that_cannot_write_them() {
    let ts = "use std.collections::Map\nstruct Ts([u32] tokens, usize pointer)\n\
              u32 parse_operator(&mut Ts ts, [char] op: ts.pointer < ts.tokens.len) { ts.pointer += 1\n 0 }\n";
    proven(&format!(
        "{ts}u32 parse(&mut Ts ts, &Map[u32, [char]] precedence) {{\n mut n := 0u32\n \
         while ts.pointer < ts.tokens.len {{\n op := parse_operator(ts, precedence.get(&n)?!.clone())\n \
         n += op }}\n n }}\n\
         u8 main() {{ 0 }}"
    ));
}

/// The calls that may write a place behind a link end the facts about it: one given the link, one writing a value
/// of the place's type through another link, through a link held by a `@tls` global, in a destructor it runs, or in
/// a recursion; a call through a function pointer, whose callee is not known.
#[test]
fn facts_behind_links_end_at_calls_that_may_write_them() {
    let ts = "struct Ts([u32] tokens, usize pointer)\nu32 next(&mut Ts ts: ts.pointer < ts.tokens.len) { 0 }\n\
              @tls\nmut ?&mut Ts G = none\n\
              struct Bumper(&mut usize p)\nimpl Bumper { @implicit pub u0 drop(Self self) { *self.p = 100 } }\n";
    let callees = [
        ("u0 c(&mut Ts t) { t.pointer += 1 }", "c(ts)"),
        ("u0 c(&mut usize p) { *p = 0 }", "mut k := 0usize\n c(&mut k)"),
        ("u0 c() { if some(t) = G { t.pointer = 9 } }", "c()"),
        ("u0 c() { if some(t) = G { b := Bumper(&mut t.pointer) } }", "c()"),
        (
            "u0 c(&mut Ts t, u32 k) { if k > 0 { d(t, k - 1) } }\nu0 d(&mut Ts t, u32 k) { t.pointer = 0\n c(t, k) }",
            "c(ts, 3)",
        ),
        ("u0 c() { }", "fn u0 () p = c\n p()"),
    ];
    let unproven = "the precondition `ts.pointer < ts.tokens.len` of `next` is not known to hold here";
    let program = |callee: &str, call: &str| {
        format!(
            "{ts}{callee}\nu32 f(&mut Ts ts) {{\n if ts.pointer < ts.tokens.len {{\n {call}\n discard next(ts) }}\n \
             0 }}\nu8 main() {{ 0 }}"
        )
    };
    for (callee, call) in callees {
        rejected(&program(callee, call), unproven);
    }
    // the control: a call that writes nothing keeps the fact
    proven(&program("u0 c(&Ts t) { }", "c(ts)"));
}

/// Printing runs user `fmt` code only through explicit calls of `Fmt::fmt`, which the f-string lowers to: a `fmt`
/// that writes a `@tls` global ends the facts about it (by the `fmt`'s write summary); one that does not keeps them.
#[test]
fn printing_with_a_user_fmt_that_writes_a_global_ends_its_facts() {
    let src = "use std.io\n@tls\nmut u32 N = 1\nstruct Loud(u32 v)\n\
               impl Fmt for Loud { u0 .fmt(&mut Formatter out) { N = 0\n out.write(f\"{this.v}\") } }\n\
               u32 d(u32 x: N != 0) { x / N }\n\
               u32 f(Loud l) {\n if N != 0 { io::println(f\"{l}\")\n d(1) } else { 0 } }\nu8 main() { 0 }";
    rejected(src, "the precondition `N != 0` of `d` is not known to hold here");
    proven(&src.replace("N = 0\n ", ""));
}

/// The integer results of the compiler-known functions are known from their arguments (`known_results`): `n.max(1)`
/// is at least 1, `n.clamp(2, 9)` at least 2, a power of 10 is positive. A result that may be 0 (`min`, a base
/// that may be 0) or -1 (a negative base, a signed divisor) keeps the check.
#[test]
fn results_of_known_functions_prove_divisors() {
    let out = run("u32 fa(u32 t, u32 n) { t / n.max(1) }\nu32 fb(u32 t, u32 n) { t / n.clamp(2, 9) }\n\
                   u64 fc(u64 t, u32 k) { t / 10u64.saturating_pow(k) }\n\
                   u32 fd(u32 t, u32 n) { mut m := n\n m = m.max(1)\n t / m }\ni32 fe(i32 t, i32 n) { t / n.max(1) }\n\
                   u32 ff(u32 t, u32 n) { t / n.min(1) }\nu32 fg(u32 t, u32 n, u32 x) { t / x.saturating_pow(n) }\n\
                   i32 fh(i32 t, u32 k) { t / (-1i32).saturating_pow(k) }\nu8 main() { 0 }");
    for f in ["fa", "fb", "fc", "fd", "fe"] {
        assert_eq!(divisions(&out, f), vec![false], "{f}");
    }
    for f in ["ff", "fg", "fh"] {
        assert_eq!(divisions(&out, f), vec![true], "{f}");
    }
}

/// A write to a variable that a link with an unknown target may read (`l := ids(&b)`) ends the facts about `*l`
/// also where it shifts the variable (`b -= 1`), and a fact about the new value never relates it to a value the write
/// changes as well (`*l` after `b = *l + 1`, or `*m` after `*r += 1` of two links that may point to the same place).
/// A fact about `*l` that is also about `b` (`*l == b`) is kept as one about `b`, and shifted with it.
#[test]
fn shifts_end_the_facts_of_links_that_may_reach_the_shifted_value() {
    let ids = "&u8 ids(&u8 p) { p }\n&mut u8 idm(&mut u8 p) { p }\n";
    let checked = [
        "u8 f(u8 a, mut u8 b) { l := ids(&b)\n if *l > 0 { b -= 1\n return a / *l }\n a }",
        "u8 f(u8 a, mut u8 b) { l := idm(&mut b)\n if *l > 0 { b = b - 1\n return a / *l }\n a }",
        "@tls mut u8 B = 1\nu8 f(u8 a) { l := ids(&B)\n if *l > 0 { B -= 1\n return a / *l }\n a }",
        "u8 f(u8 a, mut u8 b) { l := ids(&b)\n t := *l > 0\n c := t\n b = b - 1\n if c { return a / *l }\n a }",
        "u8 f(u8 a, mut u8 b, u8 z) { l := ids(&b)\n \
         if *l == b { b += 1\n if *l < b { return a }\n return a / z }\n a }",
        "u8 f(u8 a, mut u8 b, u8 z) { l := ids(&b)\n b = *l + 1\n if *l < b { return a }\n a / z }",
        "u8 f(u8 a, mut u8 b, u8 z) { m := ids(&b)\n r := idm(&mut b)\n \
         if *m == *r { *r += 1\n if *m < *r { return a }\n return a / z }\n a }",
    ];
    for f in checked {
        let out = run(&format!("{ids}{f}\nu8 main() {{ 0 }}"));
        assert_eq!(divisions(&out, "f"), vec![true], "{f}");
    }
    let proven = [
        // the target of `l` is known: `*l` is `b`, shifted with it
        "u8 f(u8 a, mut u8 b) { l := &b\n if *l > 0 { b += 1\n return a / *l }\n a }",
        // the facts about `b` itself are shifted
        "u8 f(u8 a, mut u8 b) { l := ids(&b)\n if b > 0 { b += 1\n return a / b }\n a }",
        // `*l > 0` is also about `b` where `*l == b`
        "u8 f(u8 a, mut u8 b) { l := ids(&b)\n if *l == b && *l > 0 { b += 1\n return a / b }\n a }",
    ];
    for f in proven {
        let out = run(&format!("{ids}{f}\nu8 main() {{ 0 }}"));
        assert_eq!(divisions(&out, "f"), vec![false], "{f}");
    }
}

/// A value read through a raw pointer may lie in storage of any type (a cast may have changed the pointer's target
/// type): a direct write to a variable whose address is taken ends the facts about it, and so does a call that
/// writes through a link, whatever the types written.
#[test]
fn writes_of_any_type_end_the_facts_of_values_read_through_raw_pointers() {
    let day = "u32 day(i32 d: d < 7) { d as u32 }\nu0 reset(&mut u32 a) { *a = 100 }\nu0 keep(&mut u32 a) { }\n";
    let direct = "u32 f(mut u32 x) { rp := (&mut x as #mut u32) as #mut i32\n \
                  unsafe { if *rp < 7 { WRITE\n return day(*rp) } }\n 0 }";
    let call = "u32 f(#mut i32 rp, &mut u32 a) { unsafe { if *rp < 7 { WRITE\n return day(*rp) } }\n 0 }";
    for (src, kept, write) in [(direct, "", "x = 100"), (call, "keep(a)", "reset(a)")] {
        let src = format!("{day}{src}\nu8 main() {{ 0 }}");
        proven(&src.replace("WRITE", kept));
        rejected(&src.replace("WRITE", write), "is not known to hold");
    }
}

/// A `push` or `pop` of an array in a local that links point into changes the length read through a link with an
/// unknown target (`r := idv(&v)`); it keeps knowing the array's own length.
#[test]
fn resizes_end_the_lengths_of_links_that_may_reach_the_array() {
    let idv = "&[u8] idv(&[u8] p) { p }\n";
    let out = run(&format!(
        "{idv}usize f(usize a) {{ mut [u8] v := [1u8]\n r := idv(&v)\n \
         if (*r).len > 0 {{ discard v.pop()\n return a / (*r).len }}\n a }}\n\
         usize g(usize a) {{ mut [u8] v := [1u8]\n r := idv(&v)\n \
         if (*r).len == v.len {{ v.push(2)\n if (*r).len < v.len {{ return a }}\n \
         return a / (v.len - v.len) }}\n a }}\n\
         usize h(usize a) {{ mut [u8] v := [1u8]\n r := idv(&v)\n v.push(2)\n a / v.len }}\nu8 main() {{ 0 }}"
    ));
    assert_eq!(divisions(&out, "f"), vec![true]);
    assert_eq!(divisions(&out, "g"), vec![true]);
    assert_eq!(divisions(&out, "h"), vec![false]);
}

const DAY: &str = "u32 day(u32 d: d < 7) { d }\n";

/// A call's result is in the range its callee's result range summary gives (`ranges::result_ranges`): the values
/// the callee returns on every path, with the summaries of its own callees.
#[test]
fn results_of_calls_are_in_the_range_their_callee_returns() {
    proven(&format!("{DAY}u32 two() {{ 2 }}\nu8 main() {{ discard day(two())\n 0 }}"));
    // the range reaches callers of callers, and through branches and remainders
    proven(&format!("{DAY}u32 two() {{ 2 }}\nu32 next() {{ two() + 1 }}\nu8 main() {{ discard day(next())\n 0 }}"));
    proven(&format!("{DAY}u32 pick(u1 b) {{ if b {{ 1 }} else {{ 6 }} }}\nu8 main() {{ discard day(pick(true))\n 0 }}"));
    proven(&format!("{DAY}u32 wd(u32 n) {{ n % 7 }}\nu8 main() {{ discard day(wd(100))\n 0 }}"));
    // a constant outside the range refutes the precondition
    rejected(&format!("{DAY}u32 nine() {{ 9 }}\nu8 main() {{ discard day(nine())\n 0 }}"), "never holds");
}

/// A result that depends on a parameter is any value of the type (the summary is not specialised to the
/// arguments), and so is that of a recursion whose rounds of summaries do not bound it.
#[test]
fn results_without_a_summary_prove_nothing() {
    let unproven = "is not known to hold";
    rejected(&format!("{DAY}u32 id(u32 x) {{ x }}\nu8 main() {{ discard day(id(2))\n 0 }}"), unproven);
    rejected(&format!("{DAY}u32 r(u32 n) {{ if n == 0 {{ 2 }} else {{ r(n - 1) + 1 }} }}\nu8 main() {{ discard day(r(3))\n 0 }}"), unproven);
    // a summary is an over-approximation of every path, not of the path taken by the call
    rejected(&format!("{DAY}u32 pick(u1 b) {{ if b {{ 1 }} else {{ 9 }} }}\nu8 main() {{ discard day(pick(true))\n 0 }}"), unproven);
}

/// A recursion whose every path returns a bounded value has a summary (each round of summaries assumes those of the
/// previous one, which hold).
#[test]
fn bounded_recursions_have_result_ranges() {
    proven(&format!("{DAY}u32 r(u32 n) {{ if n == 0 {{ 2 }} else {{ r(n - 1).min(5) }} }}\nu8 main() {{ discard day(r(3))\n 0 }}"));
}

/// The result range summaries also prove divisors (`t / count()` of a `count` that returns at least 1).
#[test]
fn results_of_calls_prove_divisors() {
    let out = run("u32 count() { 3 }\nu32 any(u32 n) { n }\nu32 fa(u32 t) { t / count() }\nu32 fb(u32 t) { t / any(3) }\nu8 main() { 0 }");
    assert_eq!(divisions(&out, "fa"), vec![false]);
    assert_eq!(divisions(&out, "fb"), vec![true]);
}

/// The elements of an array local that only literals are assigned to, and of the shared slices and links taken of
/// it, are in the range of the literals' constants (`elements`): indexing, iteration and slices.
#[test]
fn elements_of_constant_arrays_are_in_the_range_of_their_literals() {
    let main = |body: &str| format!("{DAY}u8 main() {{\n slots := [3u32, 5, 6]\n {body}\n 0\n}}");
    proven(&main("discard day(slots[0])"));
    proven(&main("for i in 0..slots.len { discard day(slots[i]) }"));
    proven(&main("for s in slots { discard day(s) }"));
    proven(&main("tail := slots[1..]\n for s in tail { discard day(s) }"));
    proven(&main("[]u32 all = &slots\n for s in all { discard day(s) }"));
    // an array assigned literals on two paths has the hull of both
    proven(&format!("{DAY}u32 f(u1 b) {{ mut a := [1u32, 2]\n if b {{ a = [4, 6] }}\n day(a[1]) }}\nu8 main() {{ 0 }}"));
    // the constant index reads the constant at that index
    rejected(&main("x := [3u32, 9]\n discard day(x[1])"), "never holds");
    proven(&main("x := [3u32, 9]\n discard day(x[0])"));
}

/// An array whose elements may change by anything but a literal assigned to the whole local has no element range:
/// an element written, a `mut` link or slice taken, a call result stored, a parameter.
#[test]
fn elements_of_arrays_that_may_change_are_unknown() {
    let unproven = "is not known to hold";
    let main = |body: &str| format!("{DAY}u0 poke([]mut u32 s) {{ s[0] = 9 }}\nu8 main() {{\n {body}\n 0\n}}");
    rejected(&main("mut slots := [3u32, 5, 6]\n slots[2] = 9\n discard day(slots[0])"), unproven);
    rejected(&main("mut slots := [3u32, 5, 6]\n poke(slots[..])\n discard day(slots[0])"), unproven);
    rejected(&main("mut slots := [3u32, 5, 6]\n s := &mut slots\n discard day(slots[1])"), unproven);
    rejected(&format!("{DAY}[u32; 2] two() {{ [1, 2] }}\nu8 main() {{ a := two()\n discard day(a[0])\n 0 }}"), unproven);
    rejected(&format!("{DAY}u32 f([u32; 2] a) {{ day(a[0]) }}\nu8 main() {{ 0 }}"), unproven);
    // a parameter slice says nothing about the elements of the arrays its callers pass
    rejected(&format!("{DAY}u32 f([]u32 s) {{ day(s[0]) }}\nu8 main() {{ 0 }}"), unproven);
    // an element that is not a constant
    rejected(&format!("{DAY}u32 f(u32 x) {{ a := [1u32, x]\n day(a[0]) }}\nu8 main() {{ 0 }}"), unproven);
}

/// A function that returns an element of a slice (or array link) parameter it never reassigns, directly or through
/// locals that hold only such elements, returns an element of the sequence its caller passes: a constant array (or
/// a view of one) bounds the result (`elements::element_results`).
#[test]
fn results_that_are_elements_of_a_parameter_are_in_the_range_of_the_argument() {
    let main = |callee: &str, call: &str| {
        format!("{DAY}{callee}\nu8 main() {{\n slots := [3u32, 5, 6]\n for i in 0..2 {{ discard day({call}) }}\n 0\n}}")
    };
    proven(&main("u32 slot([]u32 s, usize i) { s[i] }", "slot(slots[..], i)"));
    proven(&main("u32 slot([]u32 s, usize i) { x := s[i]\n y := x\n y }", "slot(&slots, i)"));
    proven(&main("u32 slot(&[u32; 3] s, usize i) { s[i] }", "slot(&slots, i)"));
    proven(&main("u32 slot(usize i, []u32 s) { if i > 0 { s[i] } else { s[0] } }", "slot(i, slots[1..])"));
    let unproven = "is not known to hold";
    // computed from an element, or an element on one path only
    rejected(&main("u32 slot([]u32 s, usize i) { s[i] + 1 }", "slot(slots[..], i)"), unproven);
    rejected(&main("u32 slot([]u32 s, usize i) { if i > 0 { s[i] } else { 9 } }", "slot(slots[..], i)"), unproven);
    // an element of another sequence (a copy of the parameter that is reassigned)
    rejected(&main("u32 slot([]u32 s, usize i) { mut t := s\n t = [9u32, 9][..]\n t[i] }", "slot(slots[..], i)"), unproven);
    // the parameter is made another slice through a `mut` link to it
    let redirected = "u32 slot(mut []u32 s, usize i) { o := [9u32, 9, 9]\n q := &mut s\n *q = o[..]\n s[i] }";
    rejected(&main(redirected, "slot(slots[..], i)"), unproven);
    // the argument is not a constant array
    rejected(&format!("{DAY}u32 slot([]u32 s, usize i) {{ s[i] }}\nu32 f([]u32 v) {{ day(slot(v, 0)) }}\nu8 main() {{ 0 }}"), unproven);
}

const UDIV: &str = "u32 udiv(u32 a, u32 b: b != 0) { a / b }\n";

/// A counter that the loop only increments keeps its lower bound at the loop head (`facts::weakening`): the body of
/// `for d in lo..hi` knows `lo <= d < hi`.
#[test]
fn loop_counters_keep_their_lower_bounds() {
    let f = |body: &str| format!("{UDIV}u32 f(u32 x, u32 a, u32 n) {{ mut u32 s = 0\n {body}\n s }}\nu8 main() {{ 0 }}");
    proven(&f("for d in 2..n { s = udiv(x, d) }"));
    proven(&f("for d in 1..=n { s = udiv(x, d) }"));
    proven(&f("if a < 1 { return 0 }\n for d in a..n { s = udiv(x, d) }"));
    proven(&f("mut i := 1u32\n while i <= n { s = udiv(x, i)\n i += 2 }"));
    // `continue` and `break`, and an inner counter starting at the outer one
    proven(&f("for d in 2..n { if d == a { continue }\n if d > x { break }\n s = udiv(x, d) }"));
    proven(&f("for i in 1..n { for j in i..n { s = udiv(x, j) } }"));
    // signed counters, and the upper bound of the test of the head
    let signed = |pre: &str, range: &str| {
        format!(
            "i32 sdiv(i32 a, i32 b: {pre}) {{ a / b }}\n\
             i32 f(i32 x) {{ mut i32 s = 0\n for i in {range} {{ s = sdiv(x, i) }}\n s }}\nu8 main() {{ 0 }}"
        )
    };
    proven(&signed("b > 0 && b < 10", "1..10"));
    let unproven = "is not known to hold";
    // the lower bound may be 0, or ends with a write to it
    rejected(&f("for d in a..n { s = udiv(x, d) }"), unproven);
    rejected(&f("mut lo := 1u32\n mut i := lo\n while i < n { s = udiv(x, i)\n lo = 0\n i = lo }"), unproven);
    // the counter is decreased or reset in the loop, or the variable is changed in the body
    rejected(&f("for mut d in 2..n { d -= 2\n s = udiv(x, d) }"), unproven);
    rejected(&f("mut i := 3u32\n while i < n { s = udiv(x, i)\n i -= 3 }"), unproven);
    rejected(&f("mut i := 2u32\n while i < n { s = udiv(x, i)\n i = 0 }"), unproven);
    rejected(&f("mut i := 2u32\n while i < n { s = udiv(x, i)\n i = a }"), unproven);
    // a wrapping increment, and a write through a link to the counter
    rejected(&f("mut i := 1u32\n while i < n { s = udiv(x, i)\n i +%= 4294967295 }"), unproven);
    rejected(&f("mut i := 2u32\n while i < n { q := &mut i\n *q = a\n s = udiv(x, i)\n i += 1 }"), unproven);
    // a signed range that includes 0
    rejected(&signed("b != 0", "-3..3"), unproven);
}

/// A sum, difference or product of operands with constant bounds is bounded by the corners (`conditions::computed`):
/// `(i + 1) * 5000` for `i < 16` is at most 80000.
#[test]
fn products_of_bounded_values_are_bounded() {
    let g = "u64 g(u64 x: x <= 100000) { x }\n";
    let f = |body: &str| format!("{g}u64 f(u64 n) {{ mut u64 s = 0\n {body}\n s }}\nu8 main() {{ 0 }}");
    proven(&f("for i in 0..16u64 { s = g((i + 1) * 5000) }"));
    proven(&f("if n < 21 { s = g(n * 5000 - 5000) }"));
    proven(&f("if n < 7 { m := n + 3\n s = g(m * m * 1000) }"));
    let unproven = "is not known to hold";
    rejected(&f("for i in 0..21u64 { s = g((i + 1) * 5000) }"), unproven);
    rejected(&f("for i in 0..n { s = g((i + 1) * 5000) }"), unproven);
    // the bound of the loop changes in the body
    rejected(&f("mut m := 16u64\n mut i := 0u64\n while i < m { s = g((i + 1) * 5000)\n m = 100\n i += 1 }"), unproven);
}
