//! Conditions on struct fields (D240): obligations at constructions and writes, facts where the fields are read.

use super::*;

/// Compiles `src` and returns the messages of the errors about field conditions.
fn field_errors(src: &str) -> Vec<String> {
    let out = run(src);
    out.hbc.diags.iter().map(|d| d.msg.clone()).filter(|m| m.contains("of the field")).collect()
}

#[track_caller]
fn proven(src: &str) {
    let errors = field_errors(src);
    assert!(errors.is_empty(), "unexpected: {errors:#?}\nin:\n{src}");
}

#[track_caller]
fn rejected(src: &str, needle: &str) {
    let errors = field_errors(src);
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}\nin:\n{src}");
}

const SPAN: &str = "@copy struct Span(u32 lo, u32 hi: lo < hi)\n";

#[test]
fn constructions_establish_the_conditions() {
    proven(&format!("{SPAN}u8 main() {{ s := Span(1, 5)\n 0 }}"));
    proven(&format!("{SPAN}Span f(u32 a) {{ if a < 9 {{ Span(a, 9) }} else {{ Span(0, 1) }} }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{SPAN}u8 main() {{ s := Span(5, 5)\n 0 }}"), "never holds here");
    rejected(&format!("{SPAN}Span f(u32 a) {{ Span(a, 9) }}\nu8 main() {{ 0 }}"), "is not known to hold here");
}

#[test]
fn writes_establish_the_conditions_that_read_the_field() {
    proven(&format!("{SPAN}u0 f(&mut Span s) {{ if s.lo > 0 {{ s.lo -= 1 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{SPAN}u0 f(&mut Span s) {{ if s.hi < 100 {{ s.hi += 1 }} }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{SPAN}u0 f(&mut Span s) {{ s.lo += 1 }}\nu8 main() {{ 0 }}"), "after this assignment");
    rejected(&format!("{SPAN}u0 f(&mut Span s, u32 v) {{ s.hi = v }}\nu8 main() {{ 0 }}"), "after this assignment");
    // in an element of an array
    proven(&format!("{SPAN}u0 f(&mut [Span; 2] ss, usize i: i < 2) {{ ss[i].lo = 0 }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{SPAN}u0 f(&mut [Span; 2] ss) {{ ss[0].hi = 3 }}\nu8 main() {{ 0 }}"), "after this assignment");
}

/// A write into a nested struct value establishes the conditions of every struct value it lies in.
#[test]
fn writes_into_nested_struct_values_establish_the_outer_conditions() {
    let structs = "@copy struct Inner(u32 v: v > 0)\n@copy struct Outer(Inner i, u32 w: w < i.v)\n";
    proven(&format!("{structs}u0 f(&mut Outer o) {{ o.i.v = o.w + 1 }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{structs}u0 f(&mut Outer o) {{ o.i.v = 1 }}\nu8 main() {{ 0 }}"), "`w < i.v` of the field `Outer.w`");
    rejected(&format!("{structs}u0 f(&mut Outer o) {{ o.i = Inner(1) }}\nu8 main() {{ 0 }}"), "`w < i.v`");
    proven(&format!("{structs}u0 f(&mut Outer o) {{ o.w = 0 }}\nu8 main() {{ 0 }}"));
}

#[test]
fn joint_assignments_establish_the_conditions_together() {
    proven(&format!("{SPAN}u0 f(&mut Span s) {{ s.lo, s.hi = 7, 8 }}\nu8 main() {{ 0 }}"));
    proven(&format!("{SPAN}u0 f(&mut Span s) {{ s.lo, s.hi = s.hi, s.hi + 1 }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{SPAN}u0 f(&mut Span s) {{ s.lo, s.hi = 8, 7 }}\nu8 main() {{ 0 }}"), "never holds");
}

#[test]
fn reads_use_the_conditions_as_facts() {
    let per = "u32 per(u32 t, u32 k: k > 0) { t / k }\n";
    proven(&format!("{SPAN}{per}u32 f(Span s) {{ per(1, s.hi) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{SPAN}{per}u32 f(&Span s) {{ per(1, s.hi) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{SPAN}{per}u32 f([Span; 3] ss, usize i: i < 3) {{ h := ss[i].hi\n per(1, h) }}\nu8 main() {{ 0 }}"));
    // the conditions of the struct value, not of other values in the same fields
    let src = format!("{SPAN}{per}u32 f(Span s, u32 x) {{ per(1, x) }}\nu8 main() {{ 0 }}");
    let out = run(&src);
    let msgs: Vec<&String> = out.hbc.diags.iter().map(|d| &d.msg).collect();
    assert!(msgs.iter().any(|m| m.contains("precondition `x > 0`")), "{msgs:#?}");
}
