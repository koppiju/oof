//! Conditions on parameters (D86) and function types.

use super::*;
use crate::datastructures::types::conditions::{ArithOp, CmpOp, CondExpr, Term, TermBase, TermStep};

/// The precondition of parameter `i` of the only function with preconditions.
fn param_cond(t: &Typed, i: usize) -> Option<CondExpr> {
    let sig = t.fns.values().find(|s| s.params.iter().any(|p| p.cond.is_some()))?;
    sig.params[i].cond.as_ref().map(|c| c.expr.clone())
}

#[test]
fn preconditions_compare_parameters_fields_lengths_and_literals() {
    let t = ok("f32 div(f32 a, f32 b: b != 0) { a / b }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Ne, Term::Place { base: TermBase::Arg(1), .. }, Term::Float { bits, .. })) =
        param_cond(&t, 1)
    else {
        panic!("{:?}", param_cond(&t, 1))
    };
    assert_eq!(f64::from_bits(bits), 0.0);
    let t = ok("u32 at([]u32 xs, usize i: i < xs.len && i != 7) { xs[i] }\nu8 main() { 0 }");
    let Some(CondExpr::And(lt, _)) = param_cond(&t, 1) else { panic!() };
    let CondExpr::Cmp(CmpOp::Lt, _, Term::Place { base: TermBase::Arg(0), path, .. }) = *lt else { panic!() };
    assert_eq!(path, vec![TermStep::Len]);
}

#[test]
fn preconditions_can_use_this_fields_and_globals() {
    ok("u32 LIMIT = 10\nstruct Stack(u32 n)\nimpl Stack {\n u0 .drop_n(u32 k: k <= this.n && k < LIMIT) { }\n}\nu8 main() { 0 }");
}

#[test]
fn conditions_are_side_effect_free_comparisons() {
    let call = "u1 f[T](T x) { true }\nu0 g(u32 a: f(a)) { }\nu8 main() { 0 }";
    err_labeled(call, "`f` is not `@pure`, so a condition cannot call it", &["`f` is declared here"]);
    ok("u1 f() { true }\nu0 g(u32 a: f()) { }\nu8 main() { 0 }");
    err("u0 g(u32 a: a << 1 > 2) { }\nu8 main() { 0 }", "this part of a precondition computes with `<<`");
    err("u0 g(u32 a: a +% 1 > 2) { }\nu8 main() { 0 }", "this part of a precondition computes with `+%`");
    err("u0 g([]u32 xs, u32 a: xs[0] > a) { }\nu8 main() { 0 }", "indexes a sequence");
    // `= 1` is the default value, so the condition is only `a`
    err("u0 g(u32 a: a = 1) { }\nu8 main() { 0 }", "this condition is a value of type `u32`, not a `u1`");
    err("u0 g(u32 a: a) { }\nu8 main() { 0 }", "this condition is a value of type `u32`, not a `u1`");
    err("u0 g(u32 a: c > 1) { }\nu8 main() { 0 }", "cannot find `c` in this condition");
}

#[test]
fn condition_operands_have_one_primitive_type() {
    err_labeled(
        "u0 g(u32 a, i64 b: a < b) { }\nu8 main() { 0 }",
        "the operands of `<` have different types: `u32` and `i64`",
        &["this has type `u32`", "this has type `i64`"],
    );
    err("u0 g(u8 a: a < 300) { }\nu8 main() { 0 }", "the literal `300` does not fit into `u8`");
    err("u0 g(u32 a: a < 1.5) { }\nu8 main() { 0 }", "this literal cannot be compared with a value of type `u32`");
    err("struct P(u32 x)\nu0 g(P p: p == p) { }\nu8 main() { 0 }", "but a condition can only compare integers");
    err("u0 g(u1 a: a < true) { }\nu8 main() { 0 }", "`<` cannot compare `u1` values");
    err("struct P(u32 x)\nu0 g(P p: p.y > 0) { }\nu8 main() { 0 }", "has no field `y`");
}

#[test]
fn preconditions_compute_with_integer_arithmetic() {
    let t = ok("u0 g([]u32 a: n * n <= a.len, usize n) { }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Le, Term::Arith { op: ArithOp::Mul, lhs, rhs, .. }, Term::Place { path, .. })) =
        param_cond(&t, 0)
    else {
        panic!("{:?}", param_cond(&t, 0))
    };
    assert!(matches!((*lhs, *rhs), (Term::Place { base: TermBase::Arg(1), .. }, Term::Place { base: TermBase::Arg(1), .. })));
    assert_eq!(path, vec![TermStep::Len]);
    // a literal takes the type of the other operand; arithmetic of literals is folded
    let t = ok("u0 g(u8 a: (a + 1) % 4 == 2 * 1 + 1) { }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Eq, Term::Arith { op: ArithOp::Rem, .. }, Term::Int { value: 3, .. })) = param_cond(&t, 0) else {
        panic!("{:?}", param_cond(&t, 0))
    };
    ok("u0 g(i64 a, i64 b: a - b / 2 > -3 * 4) { }\nu8 main() { 0 }");
}

#[test]
fn precondition_arithmetic_is_on_integers_of_one_type_and_defined() {
    err("u0 g(f32 a: a * 2.0 > 1.0) { }\nu8 main() { 0 }", "but arithmetic in a condition is on integers only");
    err_labeled(
        "u0 g(u32 a, usize b: a * b > 1) { }\nu8 main() { 0 }",
        "the operands of `*` have different types: `u32` and `usize`",
        &["this has type `u32`", "this has type `usize`"],
    );
    err("u0 g(u8 a: a < 200 * 2) { }\nu8 main() { 0 }", "this arithmetic of literals does not fit into `u8`");
    err("u0 g(u32 a: a < 1 / 0) { }\nu8 main() { 0 }", "this arithmetic of literals divides by zero");
    err("u0 g(u32 a: a + 1) { }\nu8 main() { 0 }", "this condition is a value of type `u32`, not a `u1`");
    // the condition of a variable compares values only
    err("u8 main() { u32 x: x + 1 > 2 = 4\n 0 }", "this part of the condition of a variable computes with `+`");
}

#[test]
fn sync_globals_cannot_be_read_by_conditions() {
    err_labeled("sync u32 n = 1\nu0 g(u32 a: a < n) { }\nu8 main() { 0 }", "a precondition cannot read the global `n`", &[
        "`n` is declared here",
    ]);
}

#[test]
fn function_types_carry_preconditions() {
    let src = "f32 div(f32 a, f32 b: b != 0) { a / b }\nf32 add(f32 a, f32 b) { a + b }\nu8 main() {\n\
               fn f32 (f32 x, f32 y: y != 0) d = div\n fn f32 (f32 x, f32 y: y != 0) e = add\n 0\n}";
    ok(src);
    let src = "f32 div(f32 a, f32 b: b != 0) { a / b }\nu8 main() {\n fn f32 (f32, f32) d = div\n 0\n}";
    err(src, "a function with a precondition converts only to a function type that has the precondition too");
    err(src, "expected `fn f32 (f32, f32)`, found `fn f32 (f32 a, f32 b: b != 0.0)`");
    err("u32 g = 1\nu8 main() {\n fn u0 (u32 a: a > g) f\n 0\n}", "the condition of a function type cannot read globals");
}

/// An implementation of a trait member states its own preconditions, weaker or stronger than the trait's: every
/// call of it, also one through the trait in generic code, names the implementation after monomorphization and is
/// checked against its conditions (D-2026-12-22l).
#[test]
fn trait_implementations_state_their_own_preconditions() {
    let tr = "trait Tr {\n u32 f(u32 a: a > 1 && a < 9)\n}\nstruct S(u32 x)\n";
    ok(&format!("{tr}impl Tr for S {{\n u32 f(u32 a: a < 9) {{ a }}\n}}\nu8 main() {{ 0 }}"));
    ok(&format!("{tr}impl Tr for S {{\n u32 f(u32 a) {{ a }}\n}}\nu8 main() {{ 0 }}"));
    ok(&format!("{tr}impl Tr for S {{\n u32 f(u32 a: a < 5) {{ a }}\n}}\nu8 main() {{ 0 }}"));
}

#[test]
fn variable_conditions_read_the_variable_literals_and_immutable_globals() {
    ok_main("u32 x: x > 10 = 20\nmut y: y > 3 = 4\nsync u32 n: n > 10 = 20");
    ok("u32 LIMIT = 3\nu32 g: g > LIMIT = 4\nu8 main() { 0 }");
    err("@tls mut u32 lim = 3\nu8 main() { u32 x: x > lim = 4\n 0 }", "the condition of a variable cannot read the global `lim`");
    err("u8 main() { a := 1\n u32 x: x > a = 4\n 0 }", "cannot find `a` in this condition");
    let beyond = "the condition of a variable cannot read through a link or an owner";
    err("u8 main() { a := 1u32\n &u32 r: *r > 0 = &a\n 0 }", beyond);
    let types = "struct Pos(usize at)\nstruct Window(usize kind, *mut Pos pos, [u32] xs)\n";
    let declare = |cond: &str| format!("{types}u0 f(Window w) {{ Window v: {cond} = w }}\nu8 main() {{ 0 }}");
    ok(&declare("v.kind < 2 && v.xs.len > 0"));
    ok("struct S([u32] xs: xs.len > 0, []u32 ys: ys.len > 0)\nu0 f([]u32 a) { if a.len > 0 { []u32 s: s.len > 0 = a\n discard s.len } }\n\
        u8 main() { sync [u32] v: v.len > 0 = [1u32]\n lock v as x { discard x.len }\n 0 }");
    err(&declare("v.kind < 2 || v.pos.at < 2"), beyond);
    err(&declare("(*v.pos).at < 2"), beyond);
    err("@tls u32 lim = 3\nu8 main() { u32 x: x > lim = 4\n 0 }", "the condition of a variable cannot read the global `lim`");
    let global = "@tls mut Window g: g.pos.at < 2 = Window(0, new Pos(0), new [u32])\nu8 main() { 0 }";
    err(&format!("{types}{global}"), beyond);
    err(&format!("{types}{}", global.replace("@tls mut", "sync")), beyond);
    let limit = "*mut Pos LIMIT = new Pos(3)\n@pure usize limit() { LIMIT.at }\n";
    err(&format!("{types}{limit}struct S(usize at: at < LIMIT.at)\nu8 main() {{ 0 }}"), "cannot read through a link or an owner");
    err(&format!("{types}{limit}struct S(usize at: at < limit())\nu8 main() {{ 0 }}"), "this `@pure` function reads the global `LIMIT`");
}

/// What a call in the condition of a variable or a field may read lies in the value, by the types of the
/// arguments: a link to an element of a growable array or to an owned object can be older than the variable.
#[test]
fn conditions_of_variables_and_fields_pass_no_pointers_to_calls() {
    let types = "struct Pos(usize at)\nimpl Pos { @pure u1 .low() { this.at < 2 } }\nstruct Window(*mut Pos pos)\n\
                 @pure u1 all([u32] xs) { xs.len > 0 }\n@pure u1 some_low(&?*mut Pos p) { true }\n\
                 @pure u1 low(&Window w) { w.pos.at < 2 }\n@pure u1 few(&[u32; 3] xs) { xs[0] < 2 }\n";
    let var = |ty: &str, cond: &str| format!("{types}u0 f({ty} a) {{ {ty} v: {cond} = a }}\nu8 main() {{ 0 }}");
    ok(&var("[u32; 3]", "few(&v)"));
    ok(&var("Pos", "v.low()"));
    err(&var("Window", "low(&v)"), "the condition of a variable passes a value of type `Window`, which holds `*mut Pos`, to `low`");
    err(&var("[u32]", "all(v)"), "the condition of a variable passes a value of type `[u32]` to `all`");
    err(&var("?*mut Pos", "some_low(&v)"), "a value of type `?*mut Pos`, which holds `*mut Pos`, to `some_low`");
    err(&var("*mut Pos", "v.low()"), "the condition of a variable cannot read through a link or an owner");
    let ext = "struct Pos(usize at)\next *mut Pos as Handle\n@pure u1 good(&Handle h) { true }\n";
    err(
        &format!("{ext}struct S(Handle h: good(&h))\nu8 main() {{ 0 }}"),
        "the condition of a field passes a value of type `Handle`, which holds `*mut Pos`, to `good`",
    );
    let field = |ty: &str, cond: &str| format!("{types}struct S({ty} v: {cond})\nu8 main() {{ 0 }}");
    ok(&field("[u32; 3]", "few(&v)"));
    err(&field("[u32]", "all(v)"), "the condition of a field passes a value of type `[u32]` to `all`");
    err(&field("*mut Pos", "v.low()"), "the condition of a field cannot read through a link or an owner");
}

#[test]
fn variables_with_conditions_cannot_be_linked_mutably() {
    let msg = "this takes a mutable link to `y`, which has a condition";
    err_labeled(
        "u0 bump(&mut u32 v) { *v = 0 }\nu8 main() { mut u32 y: y > 3 = 4\n bump(&mut y)\n 0 }",
        msg,
        &["`y` is declared with a condition here"],
    );
    let src = "@copy struct P(u32 a, u32 b)\nimpl P {\n u0 mut.reset() { this.a = 0 }\n}\n\
               u8 main() {\n mut P p: p.a < 5 = P(1, 2)\n p.reset()\n 0 }";
    err(src, "this takes a mutable link to `p`, which has a condition");
    err("u8 main() { mut [u32] v: v.len > 0 = [1]\n v.push(2)\n 0 }", "this takes a mutable link to `v`");
    // locking the whole variable is allowed: every write through the binding is checked
    ok_main("sync u32 n: n > 1 = 2\nlock n as mut m { m = 5 }");
    err("u0 bump(&mut u32 v) { *v = 0 }\nu8 main() {\n sync u32 n: n > 1 = 2\n lock n as mut m { bump(&mut m) }\n 0 }", msg.replace('y', "n").as_str());
}

/// Calls of `@pure` functions are terms (D213): the arguments are terms or shared links to places, passed without
/// conversions; generic callees are instantiated with the types of the arguments.
#[test]
fn conditions_call_pure_functions() {
    let even = "@pure\nu1 even(u32 n) { n % 2 == 0 }\n";
    let t = ok(&format!("{even}u32 half(u32 n: even(n)) {{ n / 2 }}\nu8 main() {{ 0 }}"));
    let Some(CondExpr::Test(Term::Call { name, args, method: false, .. })) = param_cond(&t, 0) else {
        panic!("{:?}", param_cond(&t, 0))
    };
    assert_eq!((name.as_str(), args.len()), ("even", 1));
    ok(&format!("{even}u0 g(u32 n: !even(n) && even(4)) {{ }}\nu8 main() {{ 0 }}"));
    let pair = "struct Pair(u32 a, u32 b)\nimpl Pair {\n @pure\n u1 .ordered() { this.a <= this.b }\n @pure\n u32 .lo() { this.a }\n}\n";
    let t = ok(&format!("{pair}u0 g(&Pair p: p.ordered() && p.lo() < 5) {{ }}\nu8 main() {{ 0 }}"));
    let Some(CondExpr::And(ordered, _)) = param_cond(&t, 0) else { panic!() };
    let CondExpr::Test(Term::Call { method: true, args, .. }) = *ordered else { panic!() };
    assert!(matches!(&args[0], Term::Ref { base: TermBase::Arg(0), path, .. } if path == &vec![TermStep::Deref]));
    let contains = "@pure\nu1 has([]u32 xs, &u32 k) { for x in xs { if x == *k { return true } }\n false }\n";
    ok(&format!("{contains}u0 g([]u32 xs, u32 k: has(xs, &k)) {{ }}\nu8 main() {{ 0 }}"));
    let less = "@pure\nu1 less[T: Ord + Copy](T a, T b) { a < b }\n";
    ok(&format!("{less}u0 g(u32 a, u32 b: less(a, b)) {{ }}\nu8 main() {{ 0 }}"));
    ok(&format!("{less}u0 g(i64 a: less(a, 3)) {{ }}\nu8 main() {{ 0 }}"));
}

#[test]
fn conditions_call_only_pure_infallible_functions_without_preconditions() {
    let cond = "@pure\nu1 small(u32 n: n < 9) { n < 3 }\nu0 g(u32 a: small(a)) { }\nu8 main() { 0 }";
    err_labeled(cond, "`small` has preconditions, so a condition cannot call it", &["`small` is declared here"]);
    let fallible = "@pure\nu1 ok(u32 n) !Parse { n < 3 }\nenum Parse { Bad }\nu0 g(u32 a: ok(a)) { }\nu8 main() { 0 }";
    err(fallible, "`ok` may fail, so a condition cannot call it");
    err("u0 g(u32 a: nope(a)) { }\nu8 main() { 0 }", "cannot find the function `nope` called in this condition");
}

#[test]
fn arguments_of_calls_in_conditions_are_terms() {
    let even = "@pure\nu1 even(u32 n) { n % 2 == 0 }\n";
    err(&format!("{even}u0 g(u64 a: even(a)) {{ }}\nu8 main() {{ 0 }}"), "the arguments do not match the parameters of `even`");
    err(&format!("{even}u0 g(u32 a: even(n: a)) {{ }}\nu8 main() {{ 0 }}"), "a call in a condition takes its arguments by position");
    let has = "@pure\nu1 has(&u32 k) { *k > 0 }\n";
    err(&format!("{has}u0 g(u32 a: has(&mut a)) {{ }}\nu8 main() {{ 0 }}"), "passes a mutable link");
}

#[test]
fn function_types_and_variables_restrict_calls() {
    let even = "@pure\nu1 even(u32 n) { n % 2 == 0 }\n";
    err(
        &format!("{even}u0 g(fn u0 (u32 n: even(n)) f) {{ }}\nu8 main() {{ 0 }}"),
        "the condition of a function type cannot call functions",
    );
    ok(&format!("{even}u8 main() {{ u32 x: even(x) = 4\n 0 }}"));
    let sorted = "@pure\nu1 sorted([]u32 xs) { xs.len < 2 }\n";
    err(
        &format!("{sorted}u0 g([]u32 a) {{ []u32 s: sorted(s) = a }}\nu8 main() {{ 0 }}"),
        "the condition of a variable passes a value of type `[]u32` to `sorted`",
    );
}

/// Postconditions (D214): the function's name denotes the result; the fragment is that of preconditions.
#[test]
fn postconditions_name_the_result() {
    let t = ok("u32 max(u32 a, u32 b) ensure max >= a && max >= b { if a > b { a } else { b } }\nu8 main() { 0 }");
    let post = t.fns.values().find_map(|s| s.postcondition.clone()).expect("a postcondition");
    let CondExpr::And(first, _) = post.expr else { panic!("{:?}", post.expr) };
    assert!(matches!(*first, CondExpr::Cmp(CmpOp::Ge, Term::Place { base: TermBase::Result, .. }, Term::Place { base: TermBase::Arg(0), .. })));
    assert_eq!(post.text, "max >= a && max >= b");
    ok("struct S(u32 n)\nimpl S {\n u32 .count() ensure count <= this.n { this.n }\n}\nu8 main() { 0 }");
    ok("u32 f(u32 a: a < 9) ensure f == a * 2 + 1 { a * 2 + 1 }\nu8 main() { 0 }");
    err("u32 f(u32 a) ensure g > a { a }\nu8 main() { 0 }", "cannot find `g` in this condition");
    err("u32 f(u32 a) ensure f { a }\nu8 main() { 0 }", "this condition is a value of type `u32`, not a `u1`");
}

#[test]
fn postconditions_need_a_body_and_values_from_the_start() {
    err_labeled(
        "trait T {\n u32 .size() ensure size > 0\n}\nu8 main() { 0 }",
        "`size` has no body, so nothing proves its postcondition",
        &["declared without a body here"],
    );
    err_labeled(
        "u32 f(u32 f) ensure f > 0 { f }\nu8 main() { 0 }",
        "the parameter `f` has the name of its function",
        &["the postcondition uses the name for the result"],
    );
    err_labeled(
        "usize f(mut [u32] v) ensure f == v.len { v.len }\nu8 main() { 0 }",
        "the postcondition reads the `mut` parameter `v` of type `[u32]`",
        &["declared `mut` here"],
    );
    ok("u32 f(mut u32 a) ensure f >= a { a }\nu8 main() { 0 }");
}

/// Float literals in conditions follow the rules of literals elsewhere: rounded to their type, but never silently to
/// infinity, and whole numbers only if they are exact.
#[test]
fn float_literals_have_the_value_of_their_type() {
    let t = ok("u0 g(f32 a: a < 0.1) { }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(_, _, Term::Float { bits, .. })) = param_cond(&t, 0) else { panic!() };
    assert_eq!(f64::from_bits(bits), f64::from(0.1f32));
    err("u0 g(f32 a: a < 1e39) { }\nu8 main() { 0 }", "is out of the range of `f32`");
    err("u0 g(f32 a: a < 16777217) { }\nu8 main() { 0 }", "`16777217` is not exactly representable in `f32`");
    ok("u0 g(f32 a: a < 16777216, f64 b: b > -9007199254740992) { }\nu8 main() { 0 }");
}

/// A condition compares with the constants of types that are numbers, `char` or `u1`.
#[test]
fn conditions_compare_with_constants_of_types() {
    ok("struct Ring[T](T x)\nimpl Ring[T] {\n pub usize SIZE = 4\n pub usize LAST = Self::SIZE - 1\n pub char SEP = '/'\n pub f32 HALF = 0.5\n}\n\
        u0 at(usize i: i < Ring[u8]::SIZE) { }\nu0 before(usize i: i + 1 <= Ring[u8]::LAST) { }\n\
        u0 step(u8 n: n < u8::MAX) { }\nu0 sep(char c: c == Ring[u8]::SEP) { }\nu0 half(f32 x: x <= Ring[u8]::HALF) { }\n\
        u8 main() { at(3)\n before(2)\n step(254)\n sep('/')\n half(0.25)\n 0 }");
    err(
        "struct Point(u32 x)\nimpl Point { pub Point ORIGIN = Point(0) }\nu0 f(u32 n: n > Point::ORIGIN) { }\nu8 main() { 0 }",
        "names a constant that is no number, `char` or `u1` with a known value",
    );
}
