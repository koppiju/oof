//! `lock` and `context`.

use super::*;

#[test]
fn smu_and_lock() {
    let t = ok_main("smu i64 counter = 0\nlock counter as mut c { c += 1 }\nlock counter as r { i64 v = r }");
    let c = main_body(&t).locals.iter().find(|l| l.name == "c").unwrap();
    assert_eq!(ty_name(&t, c.ty), "&mut i64");
    // uses of the binding are elaborated to `*c`
    let b = main_body(&t);
    let c_id = b.locals.iter().position(|l| l.name == "c").unwrap() as u32;
    assert!(b.exprs.iter().any(
        |e| matches!(e.kind, ExprKind::Deref(inner) if matches!(b.expr(inner).kind, ExprKind::Local(l) if l.0 == c_id))
    ));
    err_main("smu i64 counter = 0\ni64 x = counter", "can only be accessed in a `lock` block");
    err_main("i64 a = 0\nlock a as mut v { }", "cannot lock this place mutably");
    ok_main("mut i64 a = 0\nlock a as mut v { v = 1 }");
    err_main("smu i64 counter = 0\nlock counter as r { r += 1 }", "cannot assign to this place");
}

#[test]
fn lock_binding_is_an_alias() {
    let src = "use std.io\ncopy struct Stats(i64 hits)\nimpl Stats { u0 mut.hit() { this.hits += 1 }\n i64 .get() { this.hits } }\n";
    ok(&format!(
        "{}u8 main() {{\n smu stats := Stats(0)\n lock stats as s {{ io::println(\"%\", s.hits) }}\n lock stats as mut m {{ m.hits = 2; m.hit(); &mut Stats l = &mut m; &Stats k = &m; i64 g = m.get() }}\n 0\n}}",
        src
    ));
    err(
        &format!("{}u8 main() {{ smu stats := Stats(0); lock stats as s {{ s.hit() }}; 0 }}", src),
        "cannot call the mutating method `hit`",
    );
    err(
        &format!("{}u8 main() {{ smu stats := Stats(0); lock stats as s {{ s.hits = 1 }}; 0 }}", src),
        "cannot assign to this place",
    );
}

#[test]
fn context_blocks() {
    let t = ok_main(
        "p := context { 1 + 2 }\ni32 r = Promise::join(p)\nPromise[i64] q = context { mut total := 0i64\n total }\ni64 s = Promise::join(q)",
    );
    assert_eq!(local_ty(&t, "p"), "Promise[i32]");
    err_main("loop { p := context { break } }", "`break` cannot leave a `context` block");
    err("u32 f() { p := context { return 1 }; 0 }\nu8 main() { 0 }", "`return` cannot be used in a `context` block");
}

/// D46: promises are consumed by the associated functions `Promise::join(p)` / `Promise::cancel(p)`, never by
/// methods.
#[test]
fn promises_are_consumed_by_associated_functions() {
    let t = ok_main("p := context { 1 }\ni32 r = Promise::join(p)");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Join, .. })));
    err_main("p := context { 1 }\ni32 r = p.join()", "replace `.` by `->`");
    err_main("p := context { 1 }\n&Promise[i32] l = &p\nl.cancel()", "`x->cancel(..)` moves `x`");
    let t = ok_main("p := context { 1 }\ni32 r = p->join()\nq := context { 2 }\nq->cancel()");
    let joins = main_body(&t)
        .exprs
        .iter()
        .filter(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. }));
    assert_eq!(joins.count(), 2);
    err_main("p := context { 1 }\ni32 r = p->join(1)", "`p->join()` takes no arguments");
    err_main("p := context { 1 }\np->wait()", "`->wait` needs a function `wait` that takes `Promise[i32]` by value");
    err_main("p := context { 1 }\nPromise::wait(p)", "no associated function `wait` on `Promise`");
    err_main("p := context { 1 }\ni32 r = Promise::join(p, p)", "takes exactly one positional argument");
    err_main("i32 r = Promise::join(5)", "expected a promise `Promise[T]`, found `i32`");
    let t = ok_main("p := context { 1 }\nPromise::cancel(p)");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Cancel, .. })));
}

/// `context::cancelled()` (cooperative cancellation) is a `bool` intrinsic.
#[test]
fn cancelled_builtin() {
    let t = ok_main("p := context { mut n := 0\n while !context::cancelled() && n < 10 { n += 1 }\n n }\nPromise::cancel(p)");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Cancelled, .. })));
    err_main("bool b = context::stopped()", "no function `stopped` in `context`");
    err_main("bool b = context::cancelled(1)", "takes no arguments");
}

/// `&smu T` / `*smu T`: links to and owners of shared-mutable storage, accessible only in `lock` blocks.
#[test]
fn smu_types() {
    let t = ok_main("smu i64 counter = 0\nl := &counter\nlock *l as mut c { c += 1 }");
    assert_eq!(local_ty(&t, "l"), "&smu i64");
    let t = ok_main("*smu i64 o = new 5i64\nlock *o as v { i64 x = v }\nlock *o as mut w { w = 2 }");
    assert_eq!(local_ty(&t, "o"), "*smu i64");
    assert_eq!(local_ty(&t, "w"), "&mut i64");
    let lock = main_body(&t).exprs.iter().find_map(|e| match &e.kind {
        ExprKind::Lock { targets, .. } => Some(targets[0].smu),
        _ => None,
    });
    assert_eq!(lock, Some(true));
    err_main("*smu i64 o = new 5i64\ni64 x = *o", "shared-mutable storage can only be accessed in a `lock` block");
    err_main("smu i64 counter = 0\nl := &mut counter", "a link to shared-mutable storage is written `&x`");
    err("@affine struct S(smu i64 x)\nu8 main() { 0 }", "a `smu` type can only be the target of a link or an owner");
    ok_main("smu i64 counter = 0\nlock counter as c { }\nlock counter as d { }");
}

/// `smu T x`: shared-mutable globals.
#[test]
fn smu_globals() {
    let t = ok("smu i64 total = 0\nu8 main() { lock total as mut t { t += 1 }\n 0 }");
    assert_eq!(t.smu_statics.len(), 1);
    err("smu i64 total = 0\nu8 main() { i64 x = total\n 0 }", "can only be accessed in a `lock` block");
}

/// D103: `smu` globals may have run-time initializers, which run after the constant ones in declaration order.
#[test]
fn smu_globals_with_run_time_initializers() {
    let t = ok("smu [u32] b = make()\nsmu u32 a = lock b as v { v.len as u32 }\nu32 K = 3\n\
                [u32] make() { new [K, 4] }\nu8 main() { 0 }");
    assert_eq!(t.init_order.len(), 3);
    assert_eq!(t.runtime_inits.len(), 2);
    assert!(!t.runtime_inits.contains(&t.init_order[0]), "the constant global `K` comes first");
    assert!(t.init_order[1] < t.init_order[2], "then `b` and `a` in declaration order");
    err("u32 f() { 1 }\nu32 X = f()\nu8 main() { 0 }", "declare the global `smu`");
    err("mut u32 m = 1\nu32 X = m\nu8 main() { 0 }", "declare this global `smu`");
    err_labeled(
        "struct Conn(u32 fd)\nsmu ?Conn c = none\nu8 main() { 0 }",
        "the `smu` global `c` of type `?Conn` cannot be destroyed when the program ends",
        &["`?Conn` holds linear values"],
    );
}
