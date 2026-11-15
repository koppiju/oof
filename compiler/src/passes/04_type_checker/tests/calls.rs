//! Functions, overloading and methods.

use super::*;

#[test]
fn overload_resolution() {
    let src = "u0 put(u8 x) {}\nu0 put(u32 x) {}\nu0 put(f64 x) {}\n";
    ok(&format!("{}u8 main() {{ put(7u8); put(5.0); 0 }}", src));
    ok("u0 put(u8 x) {}\nu0 put(u32 x) {}\nu8 main() { u16 n = 1; put(n); 0 }");
    err(&format!("{}u8 main() {{ put(7); 0 }}", src), "ambiguous call to `put`");
    err(&format!("{}u8 main() {{ put(true); 0 }}", src), "no overload of `put` matches");
    err("u0 put(u8 x) {}\nu0 put(u8 y) {}\nu8 main() { 0 }", "already declared with these parameter types");
    ok("u0 f([]u32 s) {}\nu0 f(u32 x) {}\nu8 main() { [u32; 2] a = [1, 2]; f(&a); f(3); 0 }");
}

#[test]
fn methods_and_associated_functions() {
    let src = "struct Counter(u32 n)\nimpl Counter {\n Counter zero() { Counter(0) }\n u32 .get() { this.n }\n u0 mut.add(u32 d) { this.n += d }\n}\n";
    let t = ok(&format!(
        "{}u8 main() {{\n mut c := Counter::zero()\n c.add(5)\n u32 v = c.get()\n mut h := new Counter(0)\n h.add(1)\n u32 w = Counter(3).get()\n Counter::add(&mut c, 2)\n 0\n}}",
        src
    ));
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Link { mutable: true, .. })));
    err(
        &format!("{}u8 main() {{ Counter a = Counter(1); a.add(1); 0 }}", src),
        "cannot call the mutating method `add`",
    );
    err(&format!("{}u8 main() {{ k := new Counter(0); k.add(1); 0 }}", src), "cannot call the mutating method");
    err(
        &format!("{}u8 main() {{ mut c := Counter(0); &Counter l = &c; l.add(1); 0 }}", src),
        "cannot call the mutating method",
    );
    err(
        &format!("{}u8 main() {{ c := Counter(0); x := c.zero(); 0 }}", src),
        "is an associated function of `Counter`, not a method",
    );
    err(&format!("{}u8 main() {{ c := Counter(0); x := c.nope(); 0 }}", src), "no method `nope` on type `Counter`");
    err("struct C(u32 n)\nimpl C { u0 .reset() { this.n = 0 } }\nu8 main() { 0 }", "immutable link `&C`");
    ok(
        "struct C(u32 n)\nimpl C { C make() { Self::other() }\n C other() { C(1) }\n Self .me() { C(this.n) } }\nu8 main() { 0 }",
    );
}

#[test]
fn function_pointers() {
    ok("i32 add(i32 a, i32 b) { a + b }\nu8 main() { fn i32 (i32, i32) op = add; i32 r = op(2, 3); 0 }");
    err(
        "i32 add(i32 a, i32 b) { a + b }\nu8 main() { fn i32 (i32, i32) op = add; i32 r = op(2); 0 }",
        "expected 2 arguments, found 1",
    );
}

#[test]
fn unsafe_and_extern() {
    let src = "extern \"C\" {\n usize strlen(#char s);\n}\nunsafe u8 peek(#u8 p) { unsafe *p }\n";
    ok(&format!("{}u8 main() {{ usize n = unsafe strlen(\"hi\" as #char); 0 }}", src));
    err(
        &format!("{}u8 main() {{ usize n = strlen(\"hi\" as #char); 0 }}", src),
        "call to unsafe function `strlen` requires an unsafe context",
    );
    err("u8 bad(#u8 p) { *p }\nu8 main() { 0 }", "dereferencing a raw pointer requires an unsafe context");
    ok(&format!(
        "{}u8 main() {{ mut u8 x = 1; #mut u8 p = &mut x as #mut u8; u8 y = unsafe peek(p as #u8); unsafe {{ *p = 2 }}; usize a = p as usize; 0 }}",
        src
    ));
    err("extern \"C\" { u0 f(&u8 x); }\nu8 main() { 0 }", "not FFI-safe");
}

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
fn printing() {
    let src = "use std.io\n";
    ok(&format!("{}u8 main() {{ io::println(\"% %\", 1, \"x\"); io::print(\"%\", 2.5); 0 }}", src));
    err(
        &format!("{}u8 main() {{ io::println(\"% %\", 1); 0 }}", src),
        "the format string has 2 placeholders but 1 argument was given",
    );
    err(&format!("{}u8 main() {{ []char f = \"%\"; io::println(f, 1); 0 }}", src), "must be a string literal");
    err(&format!("{}struct P(i32 x)\nu8 main() {{ io::println(\"%\", P(1)); 0 }}", src), "cannot be printed");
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
