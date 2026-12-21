//! `assume` statements: a `u1` condition without side effects (D104).

use super::*;

#[test]
fn assume_takes_a_pure_bool_condition() {
    let t = ok_main("mut a := new [i32]\nn := 3\nassume n > 0 && a.len == 0 || !(n == 2)");
    assert!(t.bodies.values().flat_map(|b| &b.exprs).any(|e| matches!(e.kind, ExprKind::Assume(..))));
}

#[test]
fn assume_condition_must_be_bool() {
    err("u8 main() { assume 1\n 0 }", "expected `u1`");
}

#[test]
fn assume_condition_must_not_call_functions() {
    // a function that takes a mutable link must declare `@pure` (it cannot); one without may be shown pure later
    // (`report::capabilities::purity`)
    let src = "u1 f(&mut u32 x) { true }\nu8 main() { mut u32 n = 1\n assume f(&mut n)\n 0 }";
    err(src, "the condition of `assume` must be free of side effects, but it calls `f`, which is not `@pure`");
    err_labeled(src, "hint: a function that is generic, foreign or takes a mutable link must be declared `@pure`", &["the assumed condition"]);
    ok("u1 f() { true }\nu8 main() { assume f()\n 0 }");
    // a `@pure` function has no side effects; shared links to places may be passed to it
    ok("@pure\nu1 f(u32 n) { n > 1 }\nu8 main() { u32 n = 3\n assume f(n)\n 0 }");
    ok("@pure\nu1 f(&u32 n) { *n > 1 }\nu8 main() { u32 n = 3\n assume f(&n)\n 0 }");
    err("@pure\nu1 f(&u32 n) { *n > 1 }\nu8 main() { mut u32 n = 3\n assume f(&mut n)\n 0 }", "must be free of side effects");
    err("u8 main() { mut a := new [i32]\n assume a.pop()?! > 0\n 0 }", "but it calls `pop`");
}

#[test]
fn assume_condition_must_not_branch() {
    err("u8 main() { n := 1\n assume if n > 0 { true } else { false }\n 0 }", "but it contains control flow");
}

#[test]
fn assume_condition_must_not_move() {
    let src = "struct T(i32 v)\nu1 same(T a, T b) { true }\nu8 main() { t := T(1)\n assume t.v == 1\n 0 }";
    ok(src);
    err(
        "u8 main() { o := new 5\n assume o == o\n 0 }",
        "the condition of `assume` must be free of side effects, but it moves a value of the move type `*mut i32`",
    );
}

#[test]
fn memory_predicates_are_bool_expressions_on_places() {
    let t = ok(&format!(
        "{POINT}struct N(i32 v, ?*N next)\n\
         u8 main() {{ n := new N(1, none)\n u1 a = unlinked(n) && !owns(n, n.v) || unviewed(n.v)\n \
         assume unlinked(*n) && unlocked && unlocked()\n 0 }}"
    ));
    let predicates = t.bodies.values().flat_map(|b| &b.exprs).filter(|e| match &e.kind {
        ExprKind::Intrinsic { kind, .. } => kind.is_memory_predicate(),
        _ => false,
    });
    assert_eq!(predicates.count(), 6);
}

#[test]
fn memory_predicates_take_places() {
    err("u8 main() { u1 b = unlinked(new 1)\n 0 }", "the argument of `unlinked` must be a place");
    err("u8 main() { x := 1\n u1 b = owns(x)\n 0 }", "`owns` takes 2 positional place arguments");
    err("u8 main() { x := 1\n u1 b = unlocked(x)\n 0 }", "`unlocked` takes 0 positional place arguments");
    err("u8 main() { f := unlinked\n 0 }", "the memory predicate `unlinked` needs its arguments");
}

#[test]
fn assume_may_compare_optionals_with_none() {
    ok("struct N(i32 v)\nu8 main() { mut ?*N o = none\n ?*N p = none\n assume o == none && p != none\n 0 }");
    err("u8 main() { n := 1\n assume match n { 1 => true, _ => false }\n 0 }", "but it contains control flow");
}
