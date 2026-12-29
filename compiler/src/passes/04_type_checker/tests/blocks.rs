//! Declarations, blocks and statements.

use super::*;

#[test]
fn block_values() {
    ok("u32 f() { u32 a = { x := 2u32; x * x }; a }\nu8 main() { 0 }");
    err("u32 f() { u32 b = { 1; }; b }\nu8 main() { 0 }", "mismatched types: expected `u32`, found `u0`");
    ok("u32 f(u1 c) { u32 v = if c { 1 } else { return 0 }; v }\nu8 main() { 0 }");
}

#[test]
fn unused_values() {
    err_main("1 + 2;", "unused value of type `i32`");
    err("u32 compute() { 1 }\nu8 main() { compute(); 0 }", "unused result of type `u32`");
    err("u32 compute() { 1 }\nu8 main() {\n compute()\n 0\n}", "unused value of type `u32`");
    ok("u32 compute() { 1 }\nu8 main() { discard compute(); 0 }");
    ok("@implicit_discardable\nu32 compute() { 1 }\nu8 main() { compute(); 0 }");
    let count = "struct Failed()\n@implicit_discardable\nu32 count() !Failed { 1 }\n";
    let body = "for i in 0..3 { count()! }\n while false { count()! }\n if true { count()! }\n \
                if true { count()! } else { count()! }\n count() catch {}\n match 1 { 1 => count()!, _ => {} }\n { count()! }\n count()!";
    ok(&format!("{count}u0 f() !Failed {{\n {body}\n}}\nu8 main() {{ f()!!; 0 }}"));
    // where a value is needed, it is the value as before
    ok(&format!("{count}u8 main() {{ u32 n = count()!!\n m := if true {{ count()!! }} else {{ 2 }}\n ns := for i in 0..3 {{ count()!! }}\n discard (n + m, ns)\n 0 }}"));
    err(&format!("{count}u8 main() {{ count()!! }}"), "expected `u8`, found `u32`");
    let fallible = "struct Failed()\n@implicit_discardable\nu32 compute() !Failed { 1 }\nu32 other() !Failed { 1 }\n";
    ok(&format!("{fallible}u0 f() !Failed {{ compute()!; }}\nu8 main() {{ compute()!!; compute() catch return 1; f()!!; 0 }}"));
    err(&format!("{fallible}u8 main() {{ other()!!; 0 }}"), "unused result of type `u32`");
}

#[test]
fn missing_return_value() {
    err("u32 f(u1 c) { if c { return 1; } }\nu8 main() { 0 }", "missing return value");
    err("u32 f() { }\nu8 main() { 0 }", "missing return value");
    err("u32 f() { return }\nu8 main() { 0 }", "`return` without a value");
    ok("u32 f() { return 1; }\nu8 main() { 0 }");
    ok("u32 f() { loop { } }\nu8 main() { 0 }");
}

#[test]
fn walrus_and_mutability() {
    err_main("u8 x = 42\nx = 1", "cannot assign to this place: `x` is not declared `mut`");
    ok_main("mut u8 y = 42\ny = 67\ny += 1");
    ok_main("u32 z\nif true { z = 1 } else { z = 2 }");
    err_main("u32 z = 1\nz += 1", "not declared `mut`");
    err_main("x := none", "cannot infer the type of `x`");
    err_main("u0 x", "a variable cannot have type `u0`");
}

#[test]
fn shadowing_rules() {
    err("u32 f(u32 x) { u32 y = 1; u32 y = 2; y }\nu8 main() { 0 }", "`y` is already declared in this scope");
    err("u32 f(u32 x) { u32 x = 3; x }\nu8 main() { 0 }", "`x` is a parameter");
    // D152: no shadowing, of enclosing blocks or of items
    let nested = "u32 f(u32 x) { u32 y = 1; { u32 y = y + 1; } y }\nu8 main() { 0 }";
    err(nested, "`y` is already declared in an enclosing block");
    err("u32 g() { 1 }\nu8 main() { g := 2; 0 }", "`g` is already the name of the function `g`");
    err("struct P(u32 x)\nu8 f(u32 P) { 0 }\nu8 main() { 0 }", "`P` is already the name of a struct `P`");
    err("use std.io\nu8 main() { io := 1; 0 }", "`io` is already the name of the module `io`");
    err_main("x := 1\nif some(x) = some(2) { }", "`x` is already declared in an enclosing block");
    err_main("x := 1\nfor x in 0..3 { }", "`x` is already declared in an enclosing block");
    // sibling blocks may reuse a name: the first variable is no longer visible
    ok("u8 main() { { y := 1 } { y := 2 } 0 }");
}

/// D152: `x := e` that would shadow a visible variable proposes the assignment `x = e` (the fixed program of the
/// owner's report is rejected by D124: `tests/programs/shadowing_fixed_link_outlives_target.oof`).
#[test]
fn shadowing_declaration_proposes_the_assignment() {
    let src = "struct Point(u32 x, u32 y)\n&Point max(&Point a, &Point b) { if a.x > b.x { a } else { b } }\n\
               u8 main() {\n a := Point(1, 2)\n &Point ref\n {\n b := Point(3, 4)\n ref := max(&a, &b)\n }\n \
               u32 x = ref.x\n 0 }";
    let d = error_with(src, "`ref` is already declared in an enclosing block");
    assert_eq!(d.labels_by_line(src), vec![
        "5: the variable `ref` is declared here",
        "8: this declares a second variable named `ref`",
    ]);
    assert!(d.hints()[0].starts_with("rename it, or assign"), "{:?}", d.hints());
    let fixed = d.fixed(src);
    assert!(fixed.contains(" ref = max(&a, &b)"), "{fixed}");
}

#[test]
fn assignment_rules() {
    err_main("1 = 2", "not a place");
    err_main("mut u8 a = 1\na = 1000", "does not fit in `u8`");
    err_main("mut i32 a = 1\na = true", "mismatched types");
    err_main("mut i32 a = 1\nb := (a = 2)", "u0");
}

#[test]
fn unpacking() {
    let t = ok(
        "@copy struct Point(i32 x, i32 y)\n@copy struct V3(f32 x, f32 y, f32 z)\nu8 main() {\n p := Point(23, 54)\n x, y := p\n a, _, c := V3(1, 2, 3)\n .., mut last := V3(4, 5, 6)\n last = 1.0\n 0\n}\n",
    );
    assert_eq!(local_ty(&t, "x"), "i32");
    assert_eq!(local_ty(&t, "last"), "f32");
    err("@copy struct V3(f32 x, f32 y, f32 z)\nu8 main() { a, b := V3(1, 2, 3); 0 }", "2 targets for 3 fields");
    err_main("a, b := 5", "unpacking requires a struct or tuple value");
}

/// D145: unpacking through a link binds links to the fields (`&mut` through a mutable link), also through owners
/// and nested; nothing is moved.
#[test]
fn unpacking_through_links() {
    let t = ok(
        "struct Point(u8 x, u8 y)\nstruct Line(Point a, Point b)\nu8 main() {\n p := Point(1, 3)\n x, y := &p\n \
         mut q := Point(5, 6)\n a, _ := &mut q\n *a = 9\n o := new Point(7, 8)\n _, oy := &*o\n \
         l := Line(Point(1, 2), Point(3, 4))\n first, .. := &l\n fx, fy := first\n 0\n}\n",
    );
    assert_eq!(local_ty(&t, "x"), "&u8");
    assert_eq!(local_ty(&t, "a"), "&mut u8");
    assert_eq!(local_ty(&t, "oy"), "&u8");
    assert_eq!(local_ty(&t, "first"), "&struct");
    assert_eq!(local_ty(&t, "fy"), "&u8");
    // the value is still usable: nothing was moved
    ok("struct P(*i32 v, u8 n)\nu8 main() {\n p := P(new 1, 2)\n v, n := &p\n q := p\n 0\n}\n");
    err("struct P(u8 x, u8 y)\nu8 main() {\n p := P(1, 2)\n a, b := &mut p\n 0\n}\n", "mutable");
}
