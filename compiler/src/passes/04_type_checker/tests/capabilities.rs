//! Capability attributes and qualifiers of function types (D170, `docs/language-reference/src/items/capabilities.md`).

use super::*;
use crate::datastructures::capabilities::Capability;

#[test]
fn functions_declare_their_capabilities() {
    let src = "@nowait @noalloc\nu0 quick() {}\nu8 main() { 0 }\n";
    let (t, own) = ok_own(src);
    let declared: Vec<_> = t.fns.iter().filter(|(d, s)| own.contains(d) && !s.caps.caps.is_empty()).map(|(_, s)| s).collect();
    assert_eq!(declared.len(), 1);
    assert_eq!(declared[0].caps.caps.iter().collect::<Vec<_>>(), [Capability::NoWait, Capability::NoAlloc]);
    let at = declared[0].caps.attr(Capability::NoAlloc).unwrap();
    assert_eq!(&src[at.lo..at.hi], "@noalloc");
    err("@nowait\nstruct P(i32 x)\nu8 main() { 0 }\n", "`@nowait` cannot be written on structs");
}

/// A function converts to a function type with fewer capabilities, not to one with more; function types with
/// capabilities convert the same way.
#[test]
fn conversions_drop_capabilities() {
    let src = "@nowait @nopanic\nu32 inc(u32 x) { x +% 1 }\nu32 plain(u32 x) { x }\n";
    let t = ok(&format!("{src}u8 main() {{\n@nowait fn u32 (u32) f = inc\nfn u32 (u32) g = inc\nfn u32 (u32) h = f\n0\n}}\n"));
    assert!(has_coercion(&t, Coercion::DropCapabilities));
    assert_eq!(local_ty(&t, "f"), "fn u32 (u32)");
    err(&format!("{src}u8 main() {{\n@nowait fn u32 (u32) f = plain\n0\n}}\n"), "only if it declares them");
    err(&format!("{src}u8 main() {{\nfn u32 (u32) g = inc\n@nowait fn u32 (u32) f = g\n0\n}}\n"), "only if it declares them");
    // the type of a function value shows its capabilities
    let (_, diags) = check(&format!("{src}u8 main() {{\nu32 x = inc\n0\n}}\n"));
    assert!(diags.errors().any(|d| d.msg.contains("`@nowait @nopanic fn u32 (u32)`")), "{:?}", diags.list);
}

/// A function that declares capabilities calls only through pointers whose types promise them; a lambda declares
/// the capabilities of the function type it is converted to.
#[test]
fn calls_through_pointers_need_the_capabilities_of_the_caller() {
    ok("@nowait\nu0 run(@nowait @noalloc fn u0 (u8) f) { f(1) }\nu8 main() { 0 }\n");
    ok("u0 run(fn u0 (u8) f) { f(1) }\nu8 main() { 0 }\n");
    err_labeled(
        "@nowait @noalloc\nu0 run(@nowait fn u0 (u8) f) { f(1) }\nu8 main() { 0 }\n",
        "this function is declared `@noalloc`, but the function pointer it calls is not",
        &["this function pointer has type `@nowait fn u0 (u8)`", "`@noalloc` is declared here"],
    );
    let hint = error_with("@nowait\nu0 run(fn u0 (u8) f) { f(1) }\nu8 main() { 0 }\n", "function pointer it calls");
    assert!(hint.notes.iter().any(|n| n.contains("`@nowait fn u0 (u8)`")), "{:?}", hint.notes);
    // a lambda converted to a `@nowait` type calls only `@nowait` pointers
    let src = "u0 h() {}\nfn u0 () G = h\nu8 main() {\n@nowait fn u0 () f = () => G()\n0\n}\n";
    err(src, "this lambda is declared `@nowait`");
    // a `context` block runs on a thread of its own
    ok("@nowait\nu0 run(fn u0 () f) { p := thread::spawn { f() }\np->cancel() }\nu8 main() { 0 }\n");
}

/// `@pure` (D213): the signature of a `@pure` function takes no mutable link, neither directly nor inside a value,
/// and a method has no `mut` receiver.
#[test]
fn pure_functions_take_no_mutable_links() {
    let (t, own) = ok_own("@pure\nu32 twice(u32 x, []u32 xs, &u32 r) { x * 2 }\nu8 main() { 0 }\n");
    assert!(t.fns.iter().any(|(d, s)| own.contains(d) && s.caps.caps.contains(Capability::Pure)));
    err_labeled(
        "@pure\nu0 f(&mut u32 x) { }\nu8 main() { 0 }\n",
        "the parameter `x` of a `@pure` function is the mutable link `&mut u32`",
        &["`@pure` is declared here"],
    );
    let d = error_with("@pure\nu0 f([]mut u32 xs) { }\nu8 main() { 0 }\n", "is the mutable link `[]mut u32`");
    assert!(d.notes.iter().any(|n| n.contains("instead of a mutable link")), "{:?}", d.notes);
    err("struct W(&mut u32 p)\n@pure\nu0 f(W w) { }\nu8 main() { 0 }\n", "holds the mutable link `&mut u32`");
    err(
        "struct C(u32 n)\nimpl C {\n @pure\n u0 mut.bump() { }\n}\nu8 main() { 0 }\n",
        "the `@pure` method `bump` has a `mut` receiver",
    );
}

/// A `@pure` function reads only constant globals: the value of a mutable, thread-local or `sync` one may differ
/// between two calls with the same arguments.
#[test]
fn pure_functions_read_only_constant_globals() {
    ok("u32 LIMIT = 10\n@pure\nu1 small(u32 x) { x < LIMIT }\nu8 main() { 0 }\n");
    err_labeled(
        "@tls mut u32 count = 0\n@pure\nu32 f() { count }\nu8 main() { 0 }\n",
        "this `@pure` function reads the mutable global `count`",
        &["`count` is declared here", "`@pure` is declared here"],
    );
    err("sync u32 total = 0\n@pure\nu32 f() { lock total as t { *t } }\nu8 main() { 0 }\n", "reads the `sync` global `total`");
    // an immutable global whose value reaches memory that may change
    err_labeled(
        "struct B(u32 v)\n*mut B P = new B(1)\n@pure\nu32 f() { P.v }\nu8 main() { 0 }\n",
        "this `@pure` function reads the global `P`, which holds `*mut B`",
        &["`P` is declared here with type `*mut B`"],
    );
    ok("struct Pt(u32 x, u32 y)\nPt ORIGIN = Pt(0, 0)\n@pure\nu32 f() { ORIGIN.x }\nu8 main() { 0 }\n");
}

/// An implementation of a `@halts` trait member is `@halts` itself, without an attribute (D-2026-12-13b); one declared
/// `@diverges` or `@halts(input)` is an error.
#[test]
fn implementations_of_halts_trait_members_halt() {
    let src = "trait Size { @halts u32 .size() }\nstruct P(u32 a)\nimpl Size for P {\n u32 .size() { this.a }\n}\nu8 main() { 0 }\n";
    let (t, own) = ok_own(src);
    let inherited: Vec<_> = t.fns.iter().filter(|(d, s)| own.contains(d) && s.caps.halts_member.is_some()).collect();
    assert_eq!(inherited.len(), 1);
    assert!(inherited[0].1.caps.caps.contains(Capability::Halts));
    err_labeled(
        "trait Size { @halts u32 .size() }\nstruct P(u32 a)\nimpl Size for P {\n @diverges u32 .size() { this.a }\n}\nu8 main() { 0 }\n",
        "`P::size` cannot be declared `@diverges`: it implements `Size::size`, which is declared `@halts`",
        &["`Size::size` is declared `@halts` here"],
    );
    err_labeled(
        "trait Size { @halts u32 .size() }\nstruct P(u32 a)\nimpl Size for P {\n @halts(input) u32 .size() { this.a }\n}\nu8 main() { 0 }\n",
        "`P::size` cannot be declared `@halts(input)`: it implements `Size::size`, which is declared `@halts`",
        &["`Size::size` is declared `@halts` here"],
    );
}

/// An implementation of a `@pure` trait member (`Eq::eq`) is `@pure` itself, without an attribute.
#[test]
fn implementations_of_pure_trait_members_are_pure() {
    let (t, own) = ok_own("struct P(u32 a)\nimpl Eq for P {\n u1 .eq(&P o) { this.a == o.a }\n}\nu8 main() { 0 }\n");
    let inherited = t.fns.iter().filter(|(d, s)| own.contains(d) && s.caps.pure_member.is_some());
    assert!(inherited.map(|(_, s)| s).any(|s| s.caps.caps.contains(Capability::Pure)));
    err_labeled(
        "@tls mut u32 seen = 0\nstruct P(u32 a)\nimpl Eq for P {\n u1 .eq(&P o) { seen == 0 }\n}\nu8 main() { 0 }\n",
        "this implementation of a `@pure` trait member reads the mutable global `seen`",
        &["the trait member is declared `@pure` here"],
    );
}

/// `@pure` qualifies function types like the other capabilities; a `@pure` function calls only through pointers of
/// `@pure` function types.
#[test]
fn pure_function_types() {
    ok("@pure\nu32 inc(u32 x) { x + 1 }\nu8 main() {\n@pure fn u32 (u32) f = inc\n0\n}\n");
    err("u32 inc(u32 x) { x + 1 }\nu8 main() {\n@pure fn u32 (u32) f = inc\n0\n}\n", "only if it declares them");
    ok("@pure\nu32 run(@pure fn u32 (u32) f) { f(1) }\nu8 main() { 0 }\n");
    err_labeled(
        "@pure\nu32 run(fn u32 (u32) f) { f(1) }\nu8 main() { 0 }\n",
        "this function is declared `@pure`, but the function pointer it calls is not",
        &["`@pure` is declared here"],
    );
}
