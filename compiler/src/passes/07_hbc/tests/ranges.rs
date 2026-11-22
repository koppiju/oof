//! Overflow checks: integer ranges.

use super::*;
use crate::datastructures::ir::ast::BinOp::{self, Add, Mul, Sub};
use crate::datastructures::ir::mir::{Rvalue, StatementKind};
use crate::passes::hbc::dataflow::loop_heads;

/// Functions whose results are not known.
const ANY: &str = "bool any() { true }\nusize pick(usize x) { x }\n";

impl Out {
    /// The integer `Add`, `Sub` and `Mul` operations of a function that keep their overflow check, in MIR order.
    fn checked(&self, f: &str) -> Vec<BinOp> {
        self.arithmetic(f).into_iter().filter_map(|(op, checked)| checked.then_some(op)).collect()
    }

    /// Whether the function has arithmetic and none of it keeps an overflow check.
    fn all_unchecked(&self, f: &str) -> bool {
        let ops = self.arithmetic(f);
        !ops.is_empty() && ops.iter().all(|(_, checked)| !checked)
    }

    /// The `Add`, `Sub` and `Mul` operations of a function, each with whether it is checked.
    fn arithmetic(&self, f: &str) -> Vec<(BinOp, bool)> {
        let statements = self.mir.bodies[&self.def(f)].blocks.iter().flat_map(|bb| &bb.statements);
        statements
            .filter_map(|st| match &st.kind {
                StatementKind::Assign(_, Rvalue::Binary(op @ (Add | Sub | Mul), ..)) => Some((*op, true)),
                StatementKind::Assign(_, Rvalue::UncheckedBinary(op, ..)) => Some((*op, false)),
                _ => None,
            })
            .collect()
    }
}

/// The operations of `f` in `src` (followed by an empty `main`) that keep their overflow check.
fn checked(src: &str) -> Vec<BinOp> {
    run(&format!("{ANY}{src}\nu8 main() {{ 0 }}")).checked("f")
}

/// Whether `f` in `src` has arithmetic and all of it is proven not to overflow.
fn proven(src: &str) -> bool {
    run(&format!("{ANY}{src}\nu8 main() {{ 0 }}")).all_unchecked("f")
}

// ---- proven ----

#[test]
fn ranges_counter_below_a_bound() {
    assert!(proven("u0 f(usize n) { mut i := 0usize\n while i < n { i += 1 } }"));
    assert!(proven("u0 f(u8 n) { mut u8 i = 0\n while n > i { i += 1 } }"));
    assert!(proven("u0 f(i32 n) { for i in 0..n { x := any() } }"));
    assert!(proven("u0 f(i32 n) { for i in 0..=n { x := any() } }"));
    // the bound survives calls and an inner loop
    assert!(proven("u0 f(usize n) { for i in 0..n { for j in 0..n { x := pick(0) } } }"));
}

#[test]
fn ranges_decrement_above_a_bound() {
    assert!(proven("u0 f(usize n) { mut i := 0usize\n mut j := n\n while i < j { i += 1\n j -= 1 } }"));
    assert!(proven("u0 f(usize n) { mut i := n\n while i > 0 { i -= 1 } }"));
    assert!(proven("usize f(usize x) { if x != 0 { return x - 1 }\n 0 }"));
}

#[test]
fn ranges_hash_modulo_a_constant() {
    let hash = "i64 f([]u8 w) { mut i64 h = 7\n for i in 0..w.len { h = (h * 131 + w[i] as i64) % 1000000007 }\n h }";
    assert!(proven(hash));
    // the modulus is an immutable global constant
    assert!(proven(&format!("i64 MOD = 1000000007\n{}", hash.replace("1000000007", "MOD"))));
    // a linear congruential generator in a local
    assert!(proven(
        "u64 f(usize n) { mut u64 s = 7\n for i in 0..n { s = (s * 1103515245 + 12345) % 2147483648 }\n s }"
    ));
    // the remainder of a possibly negative value is negative at worst
    assert!(proven("i64 f(i64 x) { mut i64 h = 0\n for i in 0..10 { h = (h * 17) % 1000 + x % 3 }\n h }"));
}

#[test]
fn ranges_casts_from_narrower_types() {
    assert!(proven("i64 f(u8 a, u8 b) { a as i64 + b as i64 * 1000 }"));
    assert!(proven("u32 f(u16 a, u16 b) { a as u32 * b as u32 }"));
    assert!(proven("i32 f(bool a, bool b) { a as i32 - 48 + b as i32 }"));
    assert!(proven("i64 f(i32 a) { a as i64 - 1 }"));
}

#[test]
fn ranges_masks_and_divisions() {
    assert!(proven("u32 f(u32 x) { (x & 255) * 1000 + 1 }"));
    assert!(proven("i64 f(i64 x) { (x & 1023) - 1024 }"));
    assert!(proven("u64 f(u64 x) { x / 2 + x / 3 }"));
}

#[test]
fn ranges_branches_on_comparisons() {
    assert!(proven("i32 f(i32 x) { if x < 100 { if x >= -100 { return x * 2 + 1 } }\n 0 }"));
    assert!(proven("i32 f(i32 x) { if x == 5 { return x + 1 }\n 0 }"));
    assert!(proven("u8 f(u8 x) { if x != 255 { return x + 1 }\n 0 }"));
    assert!(proven("u8 f(u8 x, u8 y) { if x < y { return x + 1 }\n 0 }"));
    // the negation of a comparison holds on the other edge
    assert!(proven("u8 f(u8 x) { if x >= 200 { return 0 }\n x + 55 }"));
}

/// The value of `a && b` is `false` where `b` was not evaluated, so `a` holds where it is `true`.
#[test]
fn ranges_short_circuit_conditions() {
    assert!(proven("u0 f(usize n) { mut i := 0usize\n while i < n && any() { i += 1 } }"));
    assert!(proven("u8 f(u8 x) { if any() && x < 10 { return x + 1 }\n 0 }"));
    // `a || b`: on the false edge both are false
    assert!(proven("u8 f(u8 x) { if x >= 10 || any() { return 0 }\n x + 1 }"));
}

/// Intervals do not relate two unknown values; order facts from branches do.
#[test]
fn ranges_differences_of_ordered_locals() {
    assert!(proven("usize f(usize a, usize b) { if a > b { return a - b }\n 0 }"));
    assert!(proven("usize f(usize a, usize b) { if a < b { return 0 }\n a - b }"));
    assert!(proven("usize f(usize lo, usize hi) { mut n := 0usize\n for i in lo..hi { n = hi - i }\n n }"));
    // the wrong way round, and after one of them changed
    assert_eq!(checked("usize f(usize a, usize b) { if a > b { return b - a }\n 0 }"), vec![Sub]);
    let changed = "usize f(usize a, usize b) { mut x := a\n if x > b { x = pick(0)\n return x - b }\n 0 }";
    assert_eq!(checked(changed), vec![Sub]);
    // signed differences of ordered values still overflow (`MAX - MIN`)
    assert_eq!(checked("i8 f(i8 a, i8 b) { if a > b { return a - b }\n 0 }"), vec![Sub]);
}

#[test]
fn ranges_of_returned_values() {
    let o = run("i64 digit(i64 x) { x % 10 }\n\
                 i64 f(i64 x) { digit(x) * 100 + digit(x + 1) }\n\
                 i64 twice(i64 x) { f(x) * 2 }\nu8 main() { 0 }");
    // `x + 1` is the only operation that may overflow
    assert_eq!(o.checked("f"), vec![Add]);
    // the range of `f` reaches its caller, too
    assert!(o.all_unchecked("twice"));
}

// ---- not proven ----

#[test]
fn ranges_unbounded_values_stay_checked() {
    assert_eq!(checked("i32 f(i32 x) { x + 1 }"), vec![Add]);
    assert_eq!(checked("usize f(usize a, usize b) { a - b }"), vec![Sub]);
    assert_eq!(checked("u8 f(u8 a) { a * 2 }"), vec![Mul]);
    assert_eq!(checked("usize f() { x := pick(0)\n x + 1 }"), vec![Add]);
    // a counter without a bound, also a narrow one
    assert_eq!(checked("usize f() { mut c := 0usize\n while any() { c += 1 }\n c }"), vec![Add]);
    assert_eq!(checked("u8 f() { mut u8 c = 0\n while any() { c += 1 }\n c }"), vec![Add]);
}

/// The bound of a loop condition does not bound steps other than the one it was tested for.
#[test]
fn ranges_widened_values_stay_checked() {
    assert_eq!(checked("u0 f(u64 n) { mut x := 1u64\n while x < n { x *= 2 } }"), vec![Mul]);
    assert_eq!(checked("u0 f(usize n) { mut i := 0usize\n while i < n { i += 2 } }"), vec![Add]);
    assert_eq!(checked("u0 f(usize n) { mut i := 0usize\n while i <= n { i += 1 } }"), vec![Add]);
    // the sum of a bounded number of bounded values is not bounded by the analysis (no trip counts)
    assert_eq!(checked("i64 f([]u8 w) { mut i64 s = 0\n for i in 0..w.len { s += w[i] as i64 }\n s }"), vec![Add]);
}

/// An assignment or a call result ends what is known about a local.
#[test]
fn ranges_end_at_assignments() {
    assert_eq!(checked("u0 f(usize n) { mut i := 0usize\n if i < n { i = pick(0)\n i += 1 } }"), vec![Add]);
    assert_eq!(checked("u8 f(u8 n) { mut u8 x = 1\n if any() { x = n }\n x + 1 }"), vec![Add]);
    // the comparison was about the old value
    assert_eq!(
        checked("u8 f(u8 n) { mut u8 x = 0\n c := x < n\n x = n\n if c { return x + 1 }\n 0 }"),
        vec![Add]
    );
}

/// A local whose address is taken may change through the link: nothing is known about it.
#[test]
fn ranges_of_linked_locals_are_unknown() {
    let through_call = "u0 bump(&mut usize p) { *p = 18446744073709551615 }\n\
                        u0 f(usize n) { mut i := 0usize\n if i < n { bump(&mut i)\n i += 1 } }";
    assert_eq!(checked(through_call), vec![Add]);
    let through_write = "u0 f(usize n) { mut i := 0usize\n r := &mut i\n if i < n { *r = n\n i += 1 } }";
    assert_eq!(checked(through_write), vec![Add]);
    let by_destructor = "class Bumper(&mut u8 p)\nimpl Bumper { u0 drop(Self self) { *self.p = 255 } }\n\
                         u0 f() { mut u8 i = 0\n if i < 10 { { b := Bumper(&mut i) }\n i += 1 } }";
    assert_eq!(checked(by_destructor), vec![Add]);
}

/// A cast to a narrower type wraps: the value is not the source's.
#[test]
fn ranges_truncating_casts_are_unknown() {
    assert_eq!(checked("u8 f(i64 x) { if x >= 200 { if x < 300 { return x as u8 - 200 } }\n 0 }"), vec![Sub]);
    assert_eq!(checked("u32 f(i32 x) { x as u32 + 1 }"), vec![Add]);
    assert_eq!(checked("i64 f(f64 x) { x as i64 + 1 }"), vec![Add]);
}

/// A condition that may hold without the comparison says nothing about its operands.
#[test]
fn ranges_disjunctions_do_not_refine() {
    assert_eq!(checked("u8 f(u8 x) { if x < 10 || any() { return x + 1 }\n 0 }"), vec![Add]);
    assert_eq!(checked("u8 f(u8 x) { if x >= 10 && any() { return 0 }\n x + 1 }"), vec![Add]);
    assert_eq!(checked("u8 f(u8 x) { c := any() && x < 10\n if any() { return x + 1 }\n 0 }"), vec![Add]);
}

#[test]
fn ranges_of_recursive_functions_are_sound() {
    let o = run("u64 f(u64 n) { if n == 0 { return 1 }\n f(n - 1) * 2 }\nu8 main() { 0 }");
    assert_eq!(o.checked("f"), vec![Mul]);
}

/// Mutable globals are not constants.
#[test]
fn ranges_mutable_globals_are_unknown() {
    assert_eq!(checked("@tls mut i64 M = 10\ni64 f(i64 x) { x % M + 1 }"), vec![Add]);
}

#[test]
fn full_mode_keeps_every_overflow_check() {
    let src = "u0 f(usize n) { mut i := 0usize\n while i < n { i += 1 } }\nu8 main() { 0 }";
    assert_eq!(run_in_mode(src, HbcMode::Full).checked("f"), vec![Add]);
    assert!(run(src).all_unchecked("f"));
}

/// Widening happens at the targets of back edges: one per loop.
#[test]
fn loop_heads_are_the_targets_of_back_edges() {
    let o = run("u0 f(usize n) { mut i := 0usize\n while i < n { for j in 0..i { x := any() }\n i += 1 }\n \
                 if n > 2 { x := any() } }\nbool any() { true }\nu8 main() { 0 }");
    let heads = |f: &str| loop_heads(&o.mir.bodies[&o.def(f)]).into_iter().filter(|head| *head).count();
    assert_eq!(heads("f"), 2);
    assert_eq!(heads("any"), 0);
}
