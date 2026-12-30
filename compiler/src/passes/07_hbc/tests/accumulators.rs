//! Overflow checks of accumulators: locals that a loop adds to (`ranges::accumulators`), the lengths of the slices of
//! arrays (`view_lengths`) and what the calls of a function pass for its slices (`ranges::views`).

use super::*;
use crate::datastructures::ir::ast::BinOp::{self, Add, Mul, Sub};

/// The operations of `f` in `src` that keep their overflow check, in a program that does not call it.
fn checked(src: &str) -> Vec<BinOp> {
    run(&format!("u1 any() {{ true }}\nusize pick(usize x) {{ x }}\n{src}\nu8 main() {{ 0 }}")).checked("f")
}

#[track_caller]
fn proven(src: &str) {
    assert_eq!(checked(src), vec![], "in:\n{src}");
}

#[track_caller]
fn keeps(src: &str, ops: &[BinOp]) {
    assert_eq!(checked(src), ops, "in:\n{src}");
}

// ---- proven ----

#[test]
fn sums_of_the_elements_of_a_constant_array() {
    proven("i32 f() { a := [1, 2, 3, 4, 5, 6]\n mut t := 0\n for x in a { t += x }\n t }");
    proven("i32 f() { a := [1, 2, 3]\n s := a[1..]\n mut t := 0\n for x in s { t = x + t }\n t }");
    proven("i32 f() { a := [-1, 2, -3]\n mut t := 0\n for i in 0..a.len { t -= a[i] }\n t }");
    // exactly the largest value of the type, and one more
    proven("u8 f() { a := [85u8, 85, 85]\n mut u8 t = 0\n for x in a { t += x }\n t }");
    keeps("u8 f() { a := [86u8, 85, 85]\n mut u8 t = 0\n for x in a { t += x }\n t }", &[Add]);
    // the smallest one, and one less
    proven("i8 f() { a := [-64i8, 1]\n mut i8 t = 0\n for x in a { t += x }\n t }");
    keeps("i8 f() { a := [-65i8, 1]\n mut i8 t = 0\n for x in a { t += x }\n t }", &[Add]);
}

#[test]
fn sums_in_a_wider_type() {
    proven("i64 f([u32; 4] a) { mut i64 t = 0\n for x in a { t += x as i64 }\n t }");
    proven("u64 f(u32 n) { mut u64 t = 0\n for i in 0..n { t += i as u64 }\n t }");
    keeps("u32 f([u32; 4] a) { mut u32 t = 0\n for x in a { t += x }\n t }", &[Add]);
}

#[test]
fn sums_of_nested_loops() {
    proven("u16 f() { mut u16 t = 0\n for i in 0u16..10 { for j in 0u16..10 { t += 100 } }\n t }");
    keeps("u16 f() { mut u16 t = 0\n for i in 0u16..10 { for j in 0u16..66 { t += 100 } }\n t }", &[Add]);
    // the total of totals
    proven("u32 f() { mut u32 all = 0\n for i in 0u32..10 { mut u32 t = 0\n for j in 0u32..10 { t += 7 }\n all += t }\n all }");
}

#[test]
fn counters_that_fall_or_take_larger_steps() {
    proven("u8 f() { mut u8 t = 0\n mut i := 50\n while i > 0 { t += 5\n i -= 1 }\n t }");
    proven("u8 f() { mut u8 t = 0\n mut i := 0\n while i < 100 { t += 5\n i += 2 }\n t }");
    keeps("u8 f() { mut u8 t = 0\n mut i := 52\n while i > 0 { t += 5\n i -= 1 }\n t }", &[Add]);
}

/// The methods of slices get what their callers pass.
#[test]
fn sums_of_the_slices_that_all_calls_pass() {
    let sum = "i32 h([]i32 s) { 0 }\ni32 f([]i32 s) { mut t := 0\n for x in s { t += x }\n t }";
    let called = |calls: &str| run(&format!("usize pick(usize x) {{ x }}\n{sum}\nu8 main() {{ {calls}\n 0 }}")).checked("f");
    assert_eq!(called("a := [1, 2, 3]\n discard f(a[..])\n discard f([4, 5][..])"), vec![]);
    // one call that passes anything
    assert_eq!(called("a := [1, i32::MAX]\n discard f(a[..])"), vec![Add]);
    assert_eq!(called("mut a := [1, 2, 3]\n a[0] = i32::MAX\n discard f(a[..])"), vec![Add]);
    assert_eq!(called("v := [1, 2, 3] as [i32]\n discard f(v[..])"), vec![Add]);
    // a call through a pointer passes something else
    let through_pointer = "a := [1, 2, 3]\n b := [1, i32::MAX]\n discard f(a[..])\n g := if a.len > pick(2) { f } else { h }\n discard g(b[..])";
    assert_eq!(called(through_pointer), vec![Add]);
}

/// Every operand that is passed counts, also one that is no place: a literal, a constant, nothing at all.
#[test]
fn sums_of_the_literals_that_calls_pass() {
    let program = |decls: &str, params: &str, calls: &str| {
        let f = format!("u8 f({params}) {{ mut u8 t = 0\n for c in s {{ t += c as u8 }}\n t }}");
        run(&format!("{decls}\n{f}\nu8 main() {{ a := [' ', ' ']\n {calls}\n 0 }}")).checked("f")
    };
    let called = |calls: &str| program("", "[]char s", calls);
    assert_eq!(called("discard f(a[..])\n discard f(\"!!!\")"), vec![]);
    assert_eq!(called("discard f(a[..])\n discard f(\"zzz\")"), vec![Add]);
    assert_eq!(called("discard f(\"zzz\")\n discard f(a[..])"), vec![Add]);
    assert_eq!(called("l := \"zzz\"\n discard f(a[..])\n discard f(l)"), vec![Add]);
    let constant = program("[]char NAME = \"zzz\"", "[]char s", "discard f(a[..])\n discard f(NAME)");
    assert_eq!(constant, vec![Add]);
    let default = program("", "u8 _n, []char s = \"zzz\"", "discard f(1, a[..])\n discard f(1)");
    assert_eq!(default, vec![Add]);
}

/// A test of the length of a slice holds until another slice is assigned.
#[test]
fn slices_with_a_tested_length() {
    let sum = |test: &str, before: &str| {
        format!("i64 f(mut []u32 s, []u32 o) {{ {test}\n mut i64 t = 0\n {before}\n for x in s {{ t += x as i64 }}\n t }}")
    };
    proven(&sum("if s.len > 1000 { return 0 }", ""));
    proven(&sum("n := s.len\n if n > 1000 { return 0 }", ""));
    proven(&sum("if s.len > 1000 { return 0 }", "s = s[1..]"));
    proven(&sum("", "s = s[..100]"));
    keeps(&sum("", ""), &[Add]);
    keeps(&sum("if s.len > 1000 { return 0 }", "s = o"), &[Add]);
    keeps(&sum("if o.len > 1000 { return 0 }", ""), &[Add]);
    keeps(&sum("if s.len < 1000 { return 0 }", ""), &[Add]);
    keeps(&sum("if s.len > 1000 { return 0 }", "l := &mut s\n *l = o"), &[Add]);
}

// ---- kept ----

#[test]
fn unknown_lengths_and_elements() {
    keeps("i32 f([]i32 s) { mut t := 0\n for x in s { t += x }\n t }", &[Add]);
    keeps("i32 f([i32; 3] a) { mut t := 0\n for x in a { t += x }\n t }", &[Add]);
    keeps("u64 f([]u64 s) { mut u64 t = 0\n for x in s { t += x }\n t }", &[Add]);
    keeps("u32 f(usize n) { mut u32 t = 0\n for i in 0..n { t += 1 }\n t }", &[Add]);
}

/// Only the additions of the loop may change the accumulator.
#[test]
fn accumulators_that_something_else_changes() {
    let within = |body: &str| format!("u8 f() {{ mut u8 t = 0\n for i in 0u8..10 {{ {body} }}\n t }}");
    proven(&within("t += 25"));
    keeps(&within("t += 25\n if any() { t = 200 }"), &[Add]);
    keeps(&within("t += 25\n t = t +% 100"), &[Add]);
    keeps(&within("t += 25\n t = t +| 100"), &[Add]);
    keeps(&within("t += 25\n t = pick(3) as u8"), &[Add]);
    keeps(&within("t += 25\n t *= 2"), &[Add, Mul]);
    keeps(&within("t += 25\n l := &mut t\n *l = 250"), &[Add]);
    keeps("u8 f() { mut u8 t = 1\n for i in 0u8..10 { t += t }\n t }", &[Add]);
    keeps(&within("t -= 1"), &[Sub]);
}

/// The counter must move in every round, and by nothing but its steps.
#[test]
fn loops_whose_rounds_are_not_counted() {
    let with = |loop_: &str| format!("u8 f() {{ mut u8 t = 0\n mut u8 i = 0\n {loop_}\n t }}");
    proven(&with("while i < 10 { i += 1\n t += 25 }"));
    keeps(&with("while i < 10 { if any() { i += 1 }\n t += 25 }"), &[Add]);
    keeps(&with("while i < 10 { t += 25\n if any() { continue }\n i += 1 }"), &[Add]);
    keeps(&with("while i < 10 { i += 1\n t += 25\n if any() { i = 0 } }"), &[Add]);
    keeps(&with("while i < 10 { i += 1\n t += 25\n i = i -| 1 }"), &[Add]);
    keeps(&with("while i != 10 { i = i +% 3\n t += 25 }"), &[Add]);
    keeps(&with("while any() { t += 25 }"), &[Add]);
    keeps(&with("while i < 10 { i += 1\n l := &mut i\n *l = 0\n t += 25 }"), &[Add]);
    // the inner loop is entered again and again
    keeps(&with("while any() { i = 0\n while i < 10 { i += 1\n t += 25 } }"), &[Add]);
}
