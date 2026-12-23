//! Calls of `@pure` functions in conditions (D213): the facts about calls, congruence and when they end.

use super::conditions::{proven, rejected};

const EVEN: &str = "@pure\nu1 even(u32 n) { n % 2 == 0 }\nu32 half(u32 n: even(n)) { n / 2 }\n";
const SORTED: &str = "@pure\nu1 sorted([]u32 xs) { xs.len < 2 || xs[0] <= xs[1] }\n\
                      u32 low([]u32 xs: sorted(xs) && xs.len > 0) { xs[0] }\n";
const PAIR: &str = "struct Pair(u32 a, u32 b)\nimpl Pair {\n @pure\n u1 .ordered() { this.a <= this.b }\n}\n\
                    u32 gap(&Pair p: p.ordered()) { p.b - p.a }\n";
const BAG: &str = "struct Bag(u32 n)\nimpl Bag {\n @pure\n u1 .has(u32 k) { k < this.n }\n \
                   u32 .get(u32 k: this.has(k)) { k }\n}\n";
const UNPROVEN: &str = "is not known to hold";
const NEVER: &str = "never holds here";

fn program(decls: &str, f: &str) -> String {
    format!("{decls}{f}\nu8 main() {{ 0 }}")
}

#[test]
fn tests_assumptions_and_preconditions_prove_calls() {
    proven(&program(EVEN, "u32 f(u32 n) { if even(n) { half(n) } else { 0 } }"));
    proven(&program(EVEN, "u32 f(u32 n) { assume even(n)\n half(n) }"));
    proven(&program(EVEN, "u32 f(u32 n: even(n)) { half(n) }"));
    proven(&program(SORTED, "u32 f([]u32 xs: sorted(xs) && xs.len > 0) { low(xs) }"));
    proven(&program(SORTED, "u32 f([]u32 xs) { if xs.len > 0 && sorted(xs) { low(xs) } else { 0 } }"));
    proven(&program(PAIR, "u32 f(&mut Pair p) { if p.ordered() { gap(p) } else { 0 } }"));
    rejected(&program(EVEN, "u32 f(u32 n) { if !even(n) { half(n) } else { 0 } }"), NEVER);
    rejected(&program(EVEN, "u32 f(u32 n, u32 m) { if even(m) { half(n) } else { 0 } }"), UNPROVEN);
}

/// An early exit on the negated call establishes the call after it.
#[test]
fn negated_exits_establish_calls() {
    proven(&program(EVEN, "u32 f(u32 n) { if !even(n) { return 0 }\n half(n) }"));
    proven(&program(PAIR, "u32 f(&Pair p) { if !p.ordered() { return 0 }\n gap(p) }"));
    proven(&program(EVEN, "u32 f(u32 n) { odd := !even(n)\n if odd { return 0 }\n half(n) }"));
    // the exit on the other branch refutes the call, a negation of another value gives nothing
    rejected(&program(EVEN, "u32 f(u32 n) { if even(n) { return 0 }\n half(n) }"), NEVER);
    rejected(&program(EVEN, "u32 f(u32 n, u32 m) { if !even(m) { return 0 }\n half(n) }"), UNPROVEN);
    rejected(&program(EVEN, "u32 f(u32 n) { mut m := n\n if !even(m) { return 0 }\n m += 1\n half(m) }"), UNPROVEN);
}

/// A method whose precondition calls a method of its receiver (`Map.index`: `this.contains(key)`), called on a link
/// that the same test guards: the receiver of the call is a new link to the same place, and the test's fact stays
/// when the old link ends right before the call (it is restated through the new one).
#[test]
fn guarded_method_calls_prove_preconditions_on_the_receiver() {
    proven(&program(BAG, "u32 f(&Bag b, u32 k) { if b.has(k) { b.get(k) } else { 0 } }"));
    proven(&program(BAG, "u32 f(&Bag b, u32 k) { if !b.has(k) { return 0 }\n b.get(k) }"));
    rejected(&program(BAG, "u32 f(&Bag b, &Bag c, u32 k) { if c.has(k) { b.get(k) } else { 0 } }"), UNPROVEN);
}

/// Calls with arguments of the same values are the same value; a call fact relates to the constants it is compared
/// with.
#[test]
fn calls_with_the_same_arguments_are_the_same_value() {
    proven(&program(EVEN, "u32 f(u32 n) { m := n\n if even(m) { half(n) } else { 0 } }"));
    proven(&program(EVEN, "u32 f(u32 n) { u1 e = even(n)\n if e { half(n) } else { 0 } }"));
    proven(&program(EVEN, "u32 f(u32 n) { if even(n) == true { half(n) } else { 0 } }"));
    rejected(&program(EVEN, "u32 f(u32 n) { u1 e = even(n + 1)\n if e { half(n) } else { 0 } }"), UNPROVEN);
}

#[test]
fn facts_about_calls_end_when_an_argument_changes() {
    rejected(&program(EVEN, "u32 f(u32 n) { mut m := n\n if even(m) { m += 1\n half(m) } else { 0 } }"), UNPROVEN);
    // the address of `m` is taken: a write through the link changes it
    let touch = "u0 touch(&mut u32 x) { *x += 1 }\n";
    rejected(
        &program(&format!("{EVEN}{touch}"), "u32 f() { mut u32 m = 4\n if even(m) { touch(&mut m)\n half(m) } else { 0 } }"),
        UNPROVEN,
    );
    // a write in a loop reaches the test at the head
    rejected(
        &program(EVEN, "u32 f() { mut u32 m = 4\n mut u32 r = 0\n if even(m) { while r < 3 { r += half(m)\n m += 1 } }\n r }"),
        UNPROVEN,
    );
    // the old value of an argument does not name the new one (`m = half(m)`)
    rejected(&program(EVEN, "u32 f(u32 n: even(n)) { mut m := n\n m = m + 1\n half(m) }"), UNPROVEN);
}

/// A call that reads through links ends at every write that may reach its memory; a write to a local no link
/// reaches, a `@pure` call and a call of a function without effects on the memory keep it.
#[test]
fn facts_about_calls_through_links_end_at_writes_to_memory() {
    rejected(&program(PAIR, "u32 f(&mut Pair p) { if p.ordered() { p.a = 10\n gap(p) } else { 0 } }"), UNPROVEN);
    rejected(
        &program(PAIR, "u32 f(&mut Pair p, &mut Pair q) { if q.ordered() { p.a = 7\n gap(q) } else { 0 } }"),
        UNPROVEN,
    );
    let other = "u0 other(&mut Pair q) { q.a = 9 }\n";
    rejected(&program(&format!("{PAIR}{other}"), "u32 f(&mut Pair p) { if p.ordered() { other(p)\n gap(p) } else { 0 } }"), UNPROVEN);
    // a shared link's target does not change while the link lives
    let nothing = "u0 nothing() {}\n";
    proven(&program(&format!("{PAIR}{nothing}"), "u32 f(&Pair p) { if p.ordered() { nothing()\n gap(p) } else { 0 } }"));
    rejected(
        &program(SORTED, "u32 f([]mut u32 xs) { if xs.len > 0 && sorted(xs) { xs[0] = 9\n low(xs) } else { 0 } }"),
        UNPROVEN,
    );
    proven(&program(
        &format!("{PAIR}{EVEN}"),
        "u32 f(&Pair p) { mut u32 k = 2\n if p.ordered() { k += 1\n u1 e = even(k)\n gap(p) + k } else { 0 } }",
    ));
}

/// A growable array's elements move when it grows: a call reading them ends at `push`.
#[test]
fn facts_about_calls_end_when_their_array_grows() {
    let src = program(
        SORTED,
        "u32 f() { mut v := new [u32]\n v.push(1)\n v.push(2)\n []u32 s = v[..]\n \
         if s.len > 0 && sorted(s) { v.push(0)\n low(s) } else { 0 } }",
    );
    rejected(&src, UNPROVEN);
}

/// Generic `@pure` functions and trait members are called through their instances.
#[test]
fn generic_and_trait_calls() {
    let less = "@pure\nu1 less[T: Ord + Copy](T a, T b) { a < b }\nu32 sub(u32 a, u32 b: less(b, a)) { a - b }\n";
    proven(&program(less, "u32 f(u32 a, u32 b) { if less(b, a) { sub(a, b) } else { 0 } }"));
    rejected(&program(less, "u32 f(u32 a, u32 b) { if less(a, b) { sub(a, b) } else { 0 } }"), UNPROVEN);
    let same = "struct P(u32 x)\nimpl Eq for P { u1 .eq(&P o) { this.x == o.x } }\n\
                u32 g(&P a, &P b: a.eq(b)) { a.x }\n";
    proven(&program(same, "u32 f(&P a, &P b) { if a.eq(b) { g(a, b) } else { 0 } }"));
    proven(&program(same, "u32 f(&P a, &P b: a.eq(b)) { g(a, b) }"));
    proven(&program(same, "u32 f(&P a, &P b: a.eq(b)) { if a.eq(b) { g(a, b) } else { 0 } }"));
}

/// The condition of a variable that calls a `@pure` function is an obligation at every write. (A call with constant
/// arguments is not evaluated: `x = 4` does not show `even(x)`.)
#[test]
fn variable_conditions_call_pure_functions() {
    let errors = |f: &str| {
        let out = super::run(&program(EVEN, f));
        out.hbc.diags.iter().map(|d| d.msg.clone()).filter(|m| m.contains("not known to hold")).collect::<Vec<_>>()
    };
    assert_eq!(errors("u32 f(u32 n: even(n)) { mut u32 x: even(x) = n\n x }"), Vec::<String>::new());
    let unproven = errors("u32 f(u32 n: even(n)) { mut u32 x: even(x) = n\n x = n + 1\n x }");
    assert!(unproven.iter().any(|m| m.contains("the condition `even(x)` of `x`")), "{unproven:?}");
    assert_eq!(errors("u32 f(u32 n: even(n)) { mut u32 x: even(x) = n\n x = 4\n x }").len(), 1);
}

/// A field condition may call a `@pure` function (D240): it is a fact for every value of the struct, and every
/// construction and write of the field must prove it.
#[test]
fn field_conditions_with_calls() {
    let even = format!("{EVEN}@copy struct E(u32 v: even(v))\n");
    proven(&program(&even, "u32 f(E e) { half(e.v) }"));
    let errors = |f: &str| -> Vec<String> { super::run(&program(&even, f)).hbc.diags.into_iter().map(|d| d.msg).collect() };
    let field = "the condition `even(v)` of the field `E.v` is not known to hold";
    assert!(errors("u32 f(u32 n) { e := E(n)\n e.v }").iter().any(|m| m.contains(field)));
    assert!(errors("u32 f(mut E e) { e.v = 3\n e.v }").iter().any(|m| m.contains(field)));
    assert!(errors("u32 f(u32 n) { if even(n) { e := E(n)\n e.v } else { 0 } }").is_empty());
}

/// A call that returns a link is never a fact: links to places with equal values may still be different links.
#[test]
fn calls_returning_links_are_no_facts() {
    let pick = "@copy\nstruct S(u32 v)\n@pure\n&u32 pick(&S s) { &s.v }\nu32 need(u1 c: c) { 1 }\n";
    rejected(&program(pick, "u32 f(u32 n) { S a = S(n)\n S b = a\n d := pick(&a)\n e := pick(&b)\n need(d == e) }"), UNPROVEN);
}

const TICKET: &str = "@pure\nu1 valid([]u8 t) { t.len == 4 && t[0] == 79 }\nu0 admit([]u8 t: valid(t)) { }\n\
                      u0 spoil([]mut u8 t) { }\n";

/// An array or growable array passed as a slice (`&a` as `[]T`, a new slice at every call) is the same argument at
/// every call: a test of the call establishes the precondition, until the elements may change.
#[test]
fn whole_sequences_passed_as_slices_are_the_same_argument() {
    proven(&program(TICKET, "u0 f() { t := [79u8, 1, 2, 3]\n if valid(&t) { admit(&t) } }"));
    proven(&program(TICKET, "u0 f() { mut v := new [u8]\n v.push(79)\n if valid(&v) { admit(&v) } }"));
    proven(&program(TICKET, "u0 f() { a := [79u8, 1, 2, 3]\n t := &a\n if valid(t) { admit(t) } }"));
    // a write, a call that may write, another array and a part of the array end or give nothing
    let changed = [
        "u0 f() { mut t := [79u8, 1, 2, 3]\n if valid(&t) { t[0] = 5\n admit(&t) } }",
        "u0 f() { mut t := [79u8, 1, 2, 3]\n if valid(&t) { spoil(&mut t)\n admit(&t) } }",
        "u0 f() { mut t := [79u8, 1, 2, 3]\n if valid(&t) { t = [1u8, 2, 3, 4]\n admit(&t) } }",
        "u0 f() { mut v := new [u8]\n v.push(79)\n if valid(&v) { v.push(1)\n admit(&v) } }",
        "u0 f() { mut v := new [u8]\n v.push(79)\n if valid(&v) { v[0] = 3\n admit(&v) } }",
        "u0 f() { a := [79u8, 1, 2, 3]\n b := [80u8, 1, 2, 3]\n if valid(&a) { admit(&b) } }",
        "u0 f() { t := [79u8, 1, 2, 3, 4]\n if valid(&t) { admit(t[1..]) } }",
    ];
    for f in changed {
        rejected(&program(TICKET, f), UNPROVEN);
    }
}

/// The condition text names a link argument as written: `valid(&t)`, not `valid((&t))`.
#[test]
fn link_arguments_of_calls_are_written_without_parentheses() {
    let errors = super::conditions::condition_errors(&program(TICKET, "u0 f() { t := [1u8, 1, 2, 3]\n admit(&t) }"));
    assert!(errors.iter().any(|e| e.contains("`valid(&t)`")), "{errors:#?}");
}
