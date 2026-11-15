//! Functions, overloading and methods.

use super::*;

#[test]
fn raw_pointer_arithmetic() {
    ok_main("[u8; 4] a = [1, 2, 3, 4]\n#u8 p = &a[0] as #u8\n#u8 q = p + 1\nisize d = q - p\nbool lt = p < q");
}

#[test]
fn casts() {
    ok_main(
        "u8 c = 'a' as u8\nchar d = 65 as char\nu64 x = 300u32 as u64\nu8 t = 300u32 as u8\nf32 f = 3 as f32\ni32 i = 2.7 as i32\nu8 b = true as u8",
    );
    err_main("x := 'a' as u32", "`char` converts only to and from `u8`");
    err_main("x := 1.0 as bool", "cannot convert");
}

#[test]
fn typeof_and_sizeof() {
    let t = ok_main("[]char t = typeof(1u8 + 2)\nusize n = sizeof(u64)");
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(&e.kind, ExprKind::Str(s) if s == b"u8")));
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::SizeOf(_))));
}

#[test]
fn statics() {
    ok(
        "static u32 MAX = 1_000\nstatic [u8; 4] MAGIC = [0x7f, 'E' as u8, 'L' as u8, 'F' as u8]\nstatic []char G = \"hello\"\nstatic u32 A = B + 1\nstatic u32 B = 2\n@tls\nstatic mut u64 count = 0\nu8 main() { count += 1; u32 m = MAX; [u8; MAX2] z = [0; 3]; 0 }\nstatic usize MAX2 = 3\n",
    );
    err("static mut u32 counter = 0\nu8 main() { 0 }", "must be `@tls` or `smu`");
    err("static u32 C = D\nstatic u32 D = C\nu8 main() { 0 }", "cyclic initialization");
    err(
        "u32 compute() { 1 }\nstatic u32 E = compute()\nu8 main() { 0 }",
        "function calls are not constant expressions",
    );
    err("static u32 X = 1\nu8 main() { X = 2; 0 }", "is not mutable");
}

/// Immutable integer and `char` globals with constant initializers are folded (`Typed::static_consts`); mutable
/// globals, other types and values that overflow their type are initialized at run time.
#[test]
fn constant_statics_are_folded() {
    let t = ok("static i64 A = B * 2 + 1\nstatic i64 B = 20\nstatic char C = 'a'\nstatic u8 D = 300 as u8\n\
                static i32 OVER = 2147483647 + 1\nstatic ?i32 O = some(1)\n@tls\nstatic mut i32 M = 1\nu8 main() { 0 }");
    // A, B, C, D; not OVER, O, M
    let mut values: Vec<i128> = t.static_consts.values().copied().collect();
    values.sort();
    assert_eq!(values, vec![20, 41, 44, 97]);
}

#[test]
fn main_signature() {
    err("i32 main() { 0 }", "invalid signature of `main`");
    err("u8 main(u8 x) { 0 }", "invalid signature of `main`");
}
