//! Declarations, blocks and statements.

use super::*;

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
