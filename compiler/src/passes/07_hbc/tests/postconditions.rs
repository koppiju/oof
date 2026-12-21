//! Postconditions (D214): obligations at the normal returns of a function, facts after its calls.

/// The messages of the errors about pre- and postconditions.
fn errors(src: &str) -> Vec<String> {
    let out = super::run(src);
    out.hbc.diags.iter().map(|d| d.msg.clone()).filter(|m| m.contains("precondition") || m.contains("postcondition")).collect()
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
    rejected(&program("", "u32 f(u32 a) ensure f > 3 { a }"), "the postcondition `f > 3` of `f` is not known to hold at this return");
    rejected(&program("", "u32 f(u32 a) ensure f > a { a }"), "the postcondition `f > a` of `f` never holds at this return");
    // every path to the end returns through a tail of its own
    rejected(&program("", "u32 f(u32 a) ensure f > 3 { match a { 0 => 4, _ => a } }"), UNPROVEN);
    proven(&program("", "u32 f(u32 a) ensure f > 3 { match a { 0 => 4, 1 => 5, _ => 9 } }"));
    rejected(&program("", "u0 f(&mut u32 c, u1 b) ensure *c == 5 { if b { *c = 5 } }"), UNPROVEN);
    proven(&program("", "u0 f(&mut u32 c, u1 b) ensure *c == 5 { if b { *c = 5 } else { *c = 5 } }"));
    rejected(&program("", "u32 f(u32 a) ensure f > 5 { if a > 9 { return a }\n 4 }"), "never holds at this return");
    rejected(&program("", "u32 f(u32 a) ensure f > 5 { if a > 9 { return 3 }\n 6 }"), "never holds at this return");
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
