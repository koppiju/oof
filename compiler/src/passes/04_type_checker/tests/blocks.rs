//! Declarations, blocks and statements.

use super::*;

#[test]
fn unused_values() {
    err_main("1 + 2;", "unused value of type `i32`");
    err("u32 compute() { 1 }\nu8 main() { compute(); 0 }", "unused result of type `u32`");
    err("u32 compute() { 1 }\nu8 main() {\n compute()\n 0\n}", "unused value of type `u32`");
    ok("u32 compute() { 1 }\nu8 main() { discard compute(); 0 }");
    ok("@discardable\nu32 compute() { 1 }\nu8 main() { compute(); 0 }");
}

#[test]
fn shadowing_rules() {
    err("u32 f(u32 x) { u32 y = 1; u32 y = 2; y }\nu8 main() { 0 }", "`y` is already declared in this scope");
    err("u32 f(u32 x) { u32 x = 3; x }\nu8 main() { 0 }", "`x` is a parameter");
    ok("u32 f(u32 x) { u32 y = 1; { u32 y = y + 1; } y }\nu8 main() { 0 }");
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
        "struct Point(i32 x, i32 y)\nstruct V3(f32 x, f32 y, f32 z)\nu8 main() {\n p := Point(23, 54)\n x, y := p\n a, _, c := V3(1, 2, 3)\n .., mut last := V3(4, 5, 6)\n last = 1.0\n 0\n}\n",
    );
    assert_eq!(local_ty(&t, "x"), "i32");
    assert_eq!(local_ty(&t, "last"), "f32");
    err("struct V3(f32 x, f32 y, f32 z)\nu8 main() { a, b := V3(1, 2, 3); 0 }", "2 targets for 3 fields");
    err_main("a, b := 5", "unpacking requires a value of a struct type");
}
