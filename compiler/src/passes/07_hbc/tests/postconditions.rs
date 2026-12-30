//! Postconditions (D214): obligations at the normal returns of a function, facts after its calls.

use crate::datastructures::instrumentation::{HbcMode, SolverSettings};
use crate::passes::hbc::Settings;

/// The messages of the errors about pre- and postconditions and `ensure` statements.
fn errors(src: &str) -> Vec<String> {
    messages(super::run(src))
}

/// The errors of [`errors`], proving with the facts alone (no solver).
fn errors_by_facts(src: &str) -> Vec<String> {
    let solver = SolverSettings { enabled: false, ..SolverSettings::default() };
    messages(super::run_with(src, Settings { solver, ..HbcMode::Optimized.into() }))
}

fn messages(out: super::Out) -> Vec<String> {
    let about = |m: &String| m.contains("precondition") || m.contains("postcondition") || m.contains("of `ensure`");
    out.errors().into_iter().filter(about).collect()
}

#[track_caller]
fn proven(src: &str) {
    let errors = errors(src);
    assert!(errors.is_empty(), "unexpected: {errors:#?}\nin:\n{src}");
}

#[track_caller]
fn proven_by_facts(src: &str) {
    let errors = errors_by_facts(src);
    assert!(errors.is_empty(), "unexpected: {errors:#?}\nin:\n{src}");
}

#[track_caller]
fn rejected(src: &str, needle: &str) {
    let errors = errors(src);
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}\nin:\n{src}");
}

const MAX: &str = "u32 max(u32 a, u32 b) ensure max >= a && max >= b { if a > b { a } else { b } }\n";
const POS: &str = "u32 pos(u32 x: x > 0) { x }\n";
const UNPROVEN: &str = "is not known to hold";

fn program(decls: &str, f: &str) -> String {
    format!("{decls}{f}\nu8 main() {{ 0 }}")
}

/// Every normal return proves the postcondition: the end of the body (also after a join) and `return`.
#[test]
fn returns_prove_postconditions() {
    proven(&program(MAX, ""));
    proven(&program("", "u32 f(u32 a) ensure f > a { if a > 9 { return a + 1 }\n 10 }"));
    proven(&program("", "u32 f(u32 a: a < 100) ensure f > a { a + 1 }"));
    proven(&program("", "u32 f(u32 a) ensure f >= 3 { mut r := a\n if r < 3 { r = 3 }\n r }"));
    rejected(&program("", "u32 f(u32 a) ensure f > 3 { a }"), "the postcondition `f > 3` of `f` does not hold");
    rejected(&program("", "u32 f(u32 a) ensure f > a { a }"), "the postcondition `f > a` of `f` never holds");
    // every path to the end returns through a tail of its own
    rejected(&program("", "u32 f(u32 a) ensure f > 3 { match a { 0 => 4, _ => a } }"), UNPROVEN);
    proven(&program("", "u32 f(u32 a) ensure f > 3 { match a { 0 => 4, 1 => 5, _ => 9 } }"));
    rejected(&program("", "u0 f(&mut u32 c, u1 b) ensure *c == 5 { if b { *c = 5 } }"), UNPROVEN);
    proven(&program("", "u0 f(&mut u32 c, u1 b) ensure *c == 5 { if b { *c = 5 } else { *c = 5 } }"));
    rejected(&program("", "u32 f(u32 a) ensure f > 5 { if a > 9 { return a }\n 4 }"), "`f > 5` of `f` never holds");
    rejected(&program("", "u32 f(u32 a) ensure f > 5 { if a > 9 { return 3 }\n 6 }"), "`f > 5` of `f` never holds");
}

/// A return with an error establishes nothing: only the successful returns must show the postcondition.
#[test]
fn error_returns_need_no_postcondition() {
    let errors = "enum E(Bad)\n";
    proven(&program(errors, "u32 f(u32 a) !E ensure f > 0 { if a == 0 { oof::Bad }\n a }"));
    rejected(&program(errors, "u32 f(u32 a) !E ensure f > 0 { if a == 7 { oof::Bad }\n a }"), UNPROVEN);
}

/// Parameters mean their values at the start of the call, also when the body changes them.
#[test]
fn parameters_mean_their_values_at_the_start() {
    proven(&program("", "u32 f(mut u32 a: a < 100) ensure f == a + 1 { r := a + 1\n a = 0\n r }"));
    rejected(&program("", "u32 f(mut u32 a: a < 100) ensure f == a { a = a + 1\n a }"), "never holds");
}

/// After a call, the postcondition is a fact about the result and the arguments.
#[test]
fn callers_know_postconditions() {
    proven(&program(&format!("{MAX}{POS}"), "u32 f(u32 x) { pos(max(x, 1)) }"));
    proven(&program(&format!("{MAX}{POS}"), "u32 f(u32 x, u32 y: y > 0) { m := max(x, y)\n pos(m) }"));
    rejected(&program(&format!("{MAX}{POS}"), "u32 f(u32 x, u32 y) { m := max(x, y)\n pos(m) }"), UNPROVEN);
    // the fact ends when the result changes
    rejected(&program(&format!("{MAX}{POS}"), "u32 f(u32 x) { mut m := max(x, 1)\n m -= 1\n pos(m) }"), UNPROVEN);
    // the result overwrites the argument: the fact is about the old value (`n` is 6 now), never the contradiction
    // `n == n + 1`, under which everything would hold
    let next = "u32 next(u32 n: n < 100) ensure next == n + 1 { n + 1 }\nu32 zero(u32 z: z == 0) { z }\n";
    rejected(&program(next, "u32 f() { mut u32 n = 5\n n = next(n)\n zero(n) }"), "never holds");
        // a recursive call uses the postcondition it proves
    proven(&program("", "u32 f(u32 n) ensure f >= 1 { if n == 0 { return 1 }\n f(n - 1) }"));
}

/// A `@pure` call in a postcondition reads the result, not what the write of the result overwrites: the fact stays, also
/// where links to the variable are taken.
#[test]
fn callers_know_pure_calls_about_the_result() {
    let decls = "struct K(usize n)\n@pure usize size(&?K k) { if some(it) = k { it.n } else { 0 } }\n\
                 usize pos(usize x: x > 0) { x }\n\
                 ?K made(usize n) ensure size(&made) > 0 { k := some(K(n))\n assume size(&k) > 0\n k }\n";
    proven(&program(decls, "usize f() { k := made(1)\n pos(size(&k)) }"));
    proven(&program(decls, "usize f() { mut k := made(1)\n p := &k\n k = made(size(p))\n pos(size(&k)) }"));
}

/// The fact ends where the function may read the variable through a link in the result: `k` links to itself after the
/// assignment, and `size(&k)` is 0.
#[test]
fn a_result_that_links_to_its_variable_is_not_known() {
    let decls = "struct K(usize n, ?&K up)\n@pure usize size(&K k) { if some(u) = k.up { u.n } else { k.n } }\n\
                 usize pos(usize x: x > 0) { x }\nK made(K k: size(&k) > 0) ensure size(&made) > 0 { k }\n";
    proven(&program(decls, ""));
    let unproven = "of `pos` is not known to hold";
    rejected(&program(decls, "usize f() { mut k := K(1, none)\n k = made(K(0, some(&k)))\n pos(size(&k)) }"), unproven);
}

const RESERVE: &str = "u32 reserve(u32 free, u32 count: count <= free) ensure reserve == free - count { free - count }\n";
const TAKE: &str = "u32 take(u32 free, u32 count: count <= free) ensure take + count == free { free - count }\n";

/// The arithmetic of a proven postcondition is defined, so callers learn it with the arguments in place of the
/// parameters: folded with constant arguments, as offsets, or as the operation the result is.
#[test]
fn callers_know_arithmetic_of_postconditions() {
    let decls = format!("{RESERVE}{TAKE}");
    proven_by_facts(&program(&decls, "u0 f() { l := reserve(8, 3)\n ensure l == 5\n ensure l < 9\n ensure l + 3 == 8 }"));
    proven_by_facts(&program(&decls, "u0 f() { l := take(8, 3)\n ensure l == 5 }"));
    proven_by_facts(&program(&decls, "u0 f(u32 a, u32 b: b <= a) { l := reserve(a, b)\n ensure l <= a\n ensure l + b == a }"));
    proven_by_facts(&program(&decls, "u0 f(u32 a, u32 b: b <= a) { l := take(a, b)\n ensure l <= a }"));
    let next = "u32 next(u32 n: n < 100) ensure next == n + 1 { n + 1 }\n";
    proven_by_facts(&program(next, "u0 f(u32 x: x < 50) { y := next(x)\n ensure y > x\n ensure y - 1 == x }"));
    rejected(&program(&decls, "u0 f() { l := reserve(8, 3)\n ensure l == 6 }"), "never holds");
    // the check of a postcondition written with `assume` computes with overflow checks: its arithmetic is defined
    let sub = "u32 sub(u32 a, u32 b) assume sub + b == a { a -% b }\n";
    proven_by_facts(&program(sub, "u0 f() { s := sub(8, 3)\n ensure s == 5 }"));
    rejected(&program(sub, "u0 f() { s := sub(8, 3)\n ensure s == 6 }"), "never holds");
}

/// Facts the fact engine derives from defined sums and differences, which the callee's proof needs.
#[test]
fn sums_and_differences_prove_postconditions() {
    proven_by_facts(&program(RESERVE, ""));
    proven_by_facts(&program(TAKE, ""));
    proven_by_facts(&program("", "u32 f(u32 a, u32 b: b <= a) ensure f <= a { a - b }"));
    proven_by_facts(&program("", "u32 f(u32 a: a < 1000, u32 b: b <= 10) ensure f <= a + 10 && f >= a { a + b }"));
    proven_by_facts(&program("", "u32 f(u32 a, u32 b) ensure f >= a && f - a == b { a + b }"));
    proven_by_facts(&program("", "u32 f(u32 a, u32 b: b <= a) ensure a - f == b { a - b }"));
    rejected(&program("", "u32 f(u32 a, u32 b: b <= a) ensure f < a { a - b }"), "postcondition");
    // an assumption computes its arithmetic with overflow checks: after it, `a - b` is defined
    proven_by_facts(&program("", "u0 f(u32 a, u32 b: b <= 9) { assume a - b > 7\n ensure a - b <= a }"));
}

/// What a parameter links to is read at the return, and callers read it after the call.
#[test]
fn postconditions_read_through_links_at_the_return() {
    let set = "u0 set(&mut u32 c) ensure *c == 5 { *c = 5 }\n";
    proven(&program(set, ""));
    proven(&program(&format!("{set}{POS}"), "u32 f() { mut u32 c = 0\n set(&mut c)\n pos(c) }"));
    rejected(&program("", "u0 set(&mut u32 c) ensure *c == 5 { *c = 4 }"), "never holds");
}

/// A destructor that runs at the end of the function may change what links reach: the postcondition is proven
/// without the facts about such values.
#[test]
fn destructors_at_the_end_end_facts_reached_through_links() {
    let guard = "struct G(u32 x)\nimpl G {\n @implicit pub u0 drop(Self self) { }\n}\n";
    rejected(&program(guard, "u0 set(&mut u32 c) ensure *c == 5 { g := G(1)\n *c = 5 }"), UNPROVEN);
    proven(&program(guard, "u32 f(u32 a: a < 9) ensure f == a + 1 { g := G(1)\n a + 1 }"));
}

/// Generic functions prove their postconditions per instance, and callers of an instance know it.
#[test]
fn generic_postconditions() {
    let size = "usize size[T: Copy]([]T xs) ensure size == xs.len { xs.len }\nusize at_least(usize n: n > 0) { n }\n";
    proven(&program(size, "usize f([]u8 xs: xs.len > 2) { at_least(size(xs)) }"));
    rejected(&program(size, "usize f([]u8 xs) { at_least(size(xs)) }"), UNPROVEN);
}

// ---- the length of the slice a method is called with ----

/// A trait with methods for slices, whose postconditions speak about `this.len`.
const SLICE_METHODS: &str = "trait Counts {\n usize .n(fn u1 (&u32) p)\n}\n\
    impl Counts for []u32 {\n usize .n(fn u1 (&u32) p) ensure n <= this.len {\n s := *this\n mut usize k = 0\n \
    for i in 0..s.len ensure k <= i { if p(&s[i]) { k += 1 } }\n k }\n}\n\
    usize at_most(usize n, usize m: n <= m) { n }\n";

/// `this.len` in the postcondition of a method of `[]T` is the length at the start of the call: no function it calls
/// can change that, also one behind a pointer.
#[test]
fn slice_methods_speak_about_the_length_at_the_start() {
    proven(&program(SLICE_METHODS, ""));
    proven(&program(SLICE_METHODS, "usize f([]u32 xs, fn u1 (&u32) p) { at_most(xs.n(p), xs.len) }"));
    proven(&program(SLICE_METHODS, "usize f([]u32 xs) { mut k := 0u32\n at_most(xs.n(x => { k +|= 1\n k > 2 }), xs.len) }"));
}

/// After the call, the variable the method was called with may hold another slice.
#[test]
fn a_slice_replaced_during_the_call_has_another_length() {
    let replaced = |call: &str| format!("usize f([]u32 xs) {{ mut []u32 s = xs\n {call} }}");
    proven(&program(SLICE_METHODS, &replaced("at_most(s.n(x => true), s.len)")));
    rejected(&program(SLICE_METHODS, &replaced("n := s.n(x => { s = xs[..0]\n true })\n at_most(n, s.len)")), "precondition");
    rejected(&program(SLICE_METHODS, &replaced("n := s.n(x => true)\n s = xs[..0]\n at_most(n, s.len)")), "precondition");
}

/// The length of a slice in a local survives a call of an unknown function while only shared links lead to the local.
#[test]
fn lengths_behind_shared_links_survive_unknown_calls() {
    let with = |body: &str| format!("usize f([]u32 xs, fn u0 () g, fn u0 (&[]u32) h) {{ mut []u32 s = xs\n {body} }}");
    proven(&program(SLICE_METHODS, &with("r := &s\n n := s.len\n g()\n at_most(n, r.len)")));
    proven(&program(SLICE_METHODS, &with("n := s.len\n h(&s)\n at_most(n, s.len)")));
    rejected(&program(SLICE_METHODS, &with("n := s.len\n c := () => { s = xs[..0] }\n c()\n at_most(n, s.len)")), "precondition");
    rejected(&program(SLICE_METHODS, "usize f(&[]u32 s, fn u0 () g) { n := s.len\n g()\n at_most(n, s.len) }"), "precondition");
}
