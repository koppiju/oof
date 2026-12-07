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
