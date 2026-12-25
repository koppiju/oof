//! Conditions proven where they are written (D215): `ensure c` and loop invariants, which hold at the loop's head
//! when they are proven on entry and on every path into the next iteration.

use super::*;

/// The messages of the errors about conditions: preconditions, `ensure` and loop invariants.
fn errors(src: &str) -> Vec<String> {
    let out = run(src);
    let about = |m: &String| ["precondition", "`ensure`", "loop invariant"].iter().any(|w| m.contains(w));
    out.errors().into_iter().filter(about).collect()
}

#[track_caller]
fn proven(src: &str) {
    let errors = errors(src);
    assert!(errors.is_empty(), "unexpected: {errors:#?}\nin:\n{src}");
}

#[track_caller]
fn rejected(src: &str, needle: &str) {
    let errors = errors(src);
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}\nin:\n{src}");
}

const POS: &str = "u32 pos(u32 x: x > 0) { x }\n";
const UNPROVEN: &str = "is not known to hold";

fn program(f: &str) -> String {
    format!("{POS}{f}\nu8 main() {{ 0 }}")
}

/// `ensure c` must be proven where it is written, and is a fact afterwards.
#[test]
fn ensure_is_proven_and_then_a_fact() {
    proven(&program("u32 f(u32 n) { if n > 3 { ensure n > 2\n return pos(n) }\n 1 }"));
    proven(&program("u32 f(u32 n: n < 10) { m := n + 1\n ensure m > 0 && m <= 10\n pos(m) }"));
    rejected(&program("u32 f(u32 n) { ensure n > 0\n n }"), "the condition `n > 0` of `ensure` does not hold here");
    rejected(&program("u32 f() { n := 0u32\n ensure n > 0\n n }"), "the condition `n > 0` of `ensure` never holds here");
    // (the function calls another one, so only a run shows whether the condition fails)
    rejected(&program("u32 f(u32 n) { ensure n > 5\n pos(n) }"), "the condition `n > 5` of `ensure` is not known to hold here");
}

/// The invariant must hold when the loop starts.
#[test]
fn invariants_hold_on_entry() {
    proven(&program("u32 f(u32 n) { mut d := 1u32\n while d < n ensure d > 0 { d += 1 }\n pos(d) }"));
    rejected(
        &program("u32 f(u32 n) { mut d := 0u32\n while d < n ensure d > 0 { d += 1 }\n d }"),
        "the loop invariant `d > 0` never holds when the loop starts",
    );
    rejected(&program("u32 f(u32 n, u32 d) { for i in 0..n ensure d > 0 { }\n d }"), "the loop invariant `d > 0` is not known to hold when the loop starts");
}

/// Every path into the next iteration keeps the invariant: the end of the body and every `continue`.
#[test]
fn invariants_are_kept_by_every_iteration() {
    proven(&program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { d = i.max(1) }\n pos(d) }"));
    rejected(
        &program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { d = i }\n d }"),
        "the loop invariant `d > 0` is not known to hold at the end of an iteration",
    );
    rejected(
        &program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { if i == 3 { d = 0\n continue }\n d = 2 }\n d }"),
        "the loop invariant `d > 0` never holds at this `continue`, where the next iteration starts",
    );
    proven(&program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { if i == 3 { d = 5\n continue }\n d = 2 }\n pos(d) }"));
    // nested loops: the inner loop's paths are the outer iteration's
    rejected(
        &program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { for j in 0..n { d = j } }\n d }"),
        "the loop invariant `d > 0` is not known to hold at the end of an iteration",
    );
    proven(&program(
        "u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { for j in 0..n ensure d > 0 { d = j + 1 } }\n pos(d) }",
    ));
}

/// Writes through links, calls that write and moves end what was known; the invariant must be shown again.
#[test]
fn writes_through_links_and_calls_break_invariants() {
    let c = "struct C(u32 v)\nu0 zero(&mut C c) { c.v = 0 }\nu0 bump(&mut C c) { c.v = c.v.max(1) }\n";
    rejected(
        &program(&format!("{c}u32 f(u32 n) {{ mut c := C(1)\n l := &mut c\n for i in 0..n ensure c.v > 0 {{ l.v = 0 }}\n c.v }}")),
        "the loop invariant `c.v > 0` never holds at the end of an iteration",
    );
    rejected(
        &program(&format!("{c}u32 f(u32 n) {{ mut c := C(1)\n for i in 0..n ensure c.v > 0 {{ zero(&mut c) }}\n c.v }}")),
        UNPROVEN,
    );
    // a write the invariant survives: the callee writes no `u32` through a link the invariant reads
    proven(&program(&format!(
        "{c}u32 f(&mut C c, u32 n) {{ if c.v > 0 {{ for i in 0..n ensure c.v > 0 {{ g := c.v\n discard pos(g) }} }}\n 0 }}"
    )));
}

/// At the head (in the body) and after the loop the invariant is a fact; after a `break`, only what holds there.
#[test]
fn invariants_are_facts_in_the_body_and_after_the_loop() {
    proven(&program("u32 f(u32 n) { mut d := 1u32\n mut t := 0u32\n for i in 0..n ensure d > 0 { t += pos(d)\n d += 1 }\n t }"));
    proven(&program("u32 f(u32 n) { mut d := 1u32\n while d < n ensure d > 0 { d += 1 }\n pos(d) }"));
    rejected(
        &program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { if i == 2 { d = 0\n break } }\n pos(d) }"),
        "the precondition `d > 0` of `pos` is not known to hold",
    );
    // a `return` leaves the function: the code after the loop is reached from the head only
    proven(&program("u32 f(u32 n) { mut d := 1u32\n for i in 0..n ensure d > 0 { if i == 2 { d = 0\n return 0 } }\n pos(d) }"));
    // `while` exits with the invariant and the negated test
    proven(&program("u32 f(u32 n: n > 0) { mut i := 0u32\n while i < n ensure i <= n { i += 1 }\n ensure i == n\n pos(i) }"));
}

/// In a `for` loop over a range, the loop variable is the value of the iteration about to start: after an
/// iteration, that of the next one.
#[test]
fn counting_loops_read_the_value_of_the_next_iteration() {
    proven(&program("u32 f(u32 n) { mut s := 0u32\n for i in 0..n ensure s <= i { if s < 100 { s += 1 } }\n s }"));
    proven(&program("u32 f(u32 n) { mut s := 0u32\n for i in 0..n ensure s <= i { if i > 3 { continue }\n s = i }\n s }"));
    proven(&program("u32 f(u32 n) { mut k := 1u32\n for i in 1..=n ensure k <= i { k = i }\n k }"));
    rejected(
        &program("u32 f(u32 n) { mut s := 0u32\n for i in 0..n ensure s <= i { s = i + 2 }\n s }"),
        "the loop invariant `s <= i` never holds at the end of an iteration",
    );
    rejected(
        &program("u32 f(u32 n) { mut s := 0u32\n for i in 0..n ensure s <= i { if i > 3 { s = i + 5\n continue }\n s = i }\n s }"),
        "at this `continue`",
    );
}

/// Loops over elements and iterators have invariants too (which cannot read the elements).
#[test]
fn loops_over_elements_have_invariants() {
    proven(&program("u32 f([]u32 xs) { mut d := 1u32\n for x in xs ensure d > 0 { d = x.max(1) }\n pos(d) }"));
    rejected(&program("u32 f([]u32 xs) { mut d := 1u32\n for x in xs ensure d > 0 { d = x }\n d }"), UNPROVEN);
    proven(&program("u32 f([]u32 xs) { mut d := 1u32\n mut o := some(2u32)\n while some(x) = o ensure d > 0 { o = none\n d = x.max(1) }\n pos(d) }"));
}

/// Facts of invariants that read only locals are known to the other analyses as well: bounds checks.
#[test]
fn invariants_remove_bounds_checks() {
    let src = "u32 sum([]u32 xs, usize k) { mut s := 0u32\n if k < xs.len {\n for i in 0..10u32 ensure k < xs.len { s +%= xs[k] }\n }\n s }\n\
               u8 main() { 0 }";
    assert!(run(src).all_proven("sum", RtKind::BoundsCheck));
}

/// A fact is evaluated without checks only where its arithmetic is defined: a proof of `a || b` (or of a negation)
/// need not show the arithmetic of both sides defined, so such a condition is no evaluated fact, and nothing divides
/// by zero (`f(5, 0)` below). The arithmetic of a conjunct that was proven is defined and stays a fact.
#[test]
fn facts_never_evaluate_arithmetic_a_disjunction_skips() {
    let out = run("u32 f(u32 x, u32 y) { ensure true || x / y > 0\n 7 }\n\
                   u32 g(u32 x, u32 y) { if y != 0 { return 1 }\n ensure y == 0 || x / y > 0\n 7 }\n\
                   u32 h(u32 x, u32 y: y == 0 || x / y > 0) { 7 }\n\
                   u32 k(u32 x, u32 y: !(y != 0 && x / y > 0)) { 7 }\n\
                   u32 per(u32 x, u32 y: y > 0 && x / y < 10) { 7 }\n\
                   u8 main() { discard f(5, 0)\n discard g(5, 0)\n discard h(5, 0)\n discard k(5, 0)\n 0 }");
    for f in ["f", "g", "h", "k"] {
        assert_eq!(super::conditions::divisions(&out, f), Vec::<bool>::new(), "{f}");
    }
    assert_eq!(super::conditions::divisions(&out, "per"), vec![false]);
}

/// An order through an overwritten value is kept (`best > 0` and `x > best` give `x > 0` before `best = x`), and
/// joins keep what every path implies, in whatever form: `best > 0` holds after `if x > best { best = x }`.
#[test]
fn orders_survive_overwrites_and_joins() {
    proven(&program("u32 f([]u32 xs) { mut best := 1u32\n for x in xs { if x > best { best = x }\n ensure best > 0 }\n best }"));
    proven(&program("u32 f(u32 a, u32 b, u32 c) { if a < b && b < c { mut m := b\n m = c\n ensure a < m\n return m - a }\n 0 }"));
    proven(&program(
        "u32 f(u32 n, u1 c) { mut lo := 0u32\n mut hi := n\n mid := lo + (hi - lo) / 2\n if c { lo = mid } else { hi = mid }\n ensure lo <= hi\n 0 }",
    ));
    // (without the test, the overwritten value relates nothing; a loop counter is no constant at the head)
    rejected(&program("u32 f([]u32 xs) { mut best := 1u32\n for x in xs { best = x\n ensure best > 0 }\n best }"), UNPROVEN);
    rejected(&program("u32 f(u32 n) { mut i := 0u32\n while i < n { i += 1 }\n ensure i <= 1\n i }"), UNPROVEN);
    rejected(&program("u32 f(u32 n, u1 c) { mut lo := 0u32\n if c { lo = 5 }\n ensure lo <= 3\n lo }"), UNPROVEN);
}

/// Updates keep the equations about the values they change (Hoare's assignment rule): `t = issued + left` holds for
/// the new values after `left -= 1` and `issued += 1`, so the textbook invariants of counting loops are proven, and
/// after the loop the invariant with the failed test gives the result. Wrong invariants are still rejected.
#[test]
fn sums_survive_updates() {
    let batch = |inv: &str, step: &str| {
        program(&format!(
            "u32 f(u32 count: count <= 100) {{ mut left := count\n mut issued := 0u32\n \
             while left > 0 ensure {inv} {{ left -= 1\n issued += {step} }}\n ensure issued == count\n issued }}"
        ))
    };
    proven(&batch("issued + left == count", "1"));
    rejected(&batch("issued + left == count", "2"), "the loop invariant `issued + left == count` never holds at the end of an iteration");
    rejected(&batch("issued + left == count + 1", "1"), "never holds when the loop starts");
    let sell = |body: &str| {
        program(&format!(
            "u32 f([]u32 requests) {{ mut free := 100u32\n mut sold := 0u32\n \
             for n in requests ensure free + sold == 100 {{ {body} }}\n ensure free + sold == 100\n sold }}"
        ))
    };
    proven(&sell("if n <= free { free -= n\n sold += n }"));
    proven(&sell("if n <= free { sold += n\n free = free - n }"));
    // an update on one path only, an update by a value that changed in between, a write through a link
    rejected(&sell("if n <= free { free -= n } else { sold += n }"), UNPROVEN);
    rejected(&sell("mut m := n\n if m <= free { free -= m\n m += 1\n sold += m }"), UNPROVEN);
    let bump = "u0 bump(&mut u32 x) { *x += 1 }\n";
    rejected(&format!("{bump}{}", sell("if n <= free { free -= n\n bump(&mut free)\n sold += n }")), UNPROVEN);
}

/// A join keeps an equation only where every path states it: an update on one path (before a `break`, under an
/// `if`) ends the equation of a condition after the join, also one evaluated without checks (`ensure`, an
/// invariant). Such conditions are unknown there, never proven and never refuted.
#[test]
fn equations_changed_on_one_path_end_at_the_join() {
    let f = |body: &str| program(&format!("u32 f(u32 n, u32 a, u32 b: a <= 100 && b <= 100) {{ mut free := 100u32\n mut sold := 0u32\n mut x := a\n mut y := b\n {body}\n sold }}"));
    rejected(&f("ensure free + sold == 100\n if n == 3 { free -= 1 }\n ensure free + sold == 100"), UNPROVEN);
    rejected(&f("ensure free + sold == 100\n if n == 3 { free -= 1 }\n ensure free + sold == 99"), UNPROVEN);
    rejected(&f("ensure x + y == a + b\n if n == 3 { x += 1 }\n ensure x + y == a + b + 1"), UNPROVEN);
    let sell = |body: &str| {
        program(&format!(
            "u32 f([]u32 requests) {{ mut free := 100u32\n mut sold := 0u32\n \
             for n in requests ensure free + sold == 100 {{ {body} }}\n ensure free + sold == 100\n sold }}"
        ))
    };
    rejected(&sell("if n <= free { free -= n\n if n == 3 { break }\n sold += n }"), "of `ensure` is not known to hold");
    rejected(&sell("free -= 1\n if n == 3 { break }\n sold += 1"), "of `ensure` is not known to hold");
    rejected(&sell("if n == 3 { free -= 1 }"), "is not known to hold at the end of an iteration");
}
