//! `lock` and `context`.

use super::*;

#[test]
fn sync_and_lock() {
    let t = ok_main("sync i64 counter = 0\nlock counter as mut c { c += 1 }\nlock counter as r { i64 v = r }");
    let c = main_body(&t).locals.iter().find(|l| l.name == "c").unwrap();
    assert_eq!(ty_name(&t, c.ty), "&mut i64");
    // uses of the binding are elaborated to `*c`
    let b = main_body(&t);
    let c_id = b.locals.iter().position(|l| l.name == "c").unwrap() as u32;
    assert!(b.exprs.iter().any(
        |e| matches!(e.kind, ExprKind::Deref(inner) if matches!(b.expr(inner).kind, ExprKind::Local(l) if l.0 == c_id))
    ));
    err_main("sync i64 counter = 0\ni64 x = counter", "can only be accessed in a `lock` block");
    err_main("i64 a = 0\nlock a as mut v { }", "cannot lock this place mutably");
    ok_main("mut i64 a = 0\nlock a as mut v { v = 1 }");
    err_main("sync i64 counter = 0\nlock counter as r { r += 1 }", "cannot assign to this place");
}

#[test]
fn lock_binding_is_an_alias() {
    let src = "use std.io\n@copy struct Stats(i64 hits)\nimpl Stats { u0 mut.hit() { this.hits += 1 }\n i64 .get() { this.hits } }\n";
    ok(&format!(
        "{}u8 main() {{\n sync stats := Stats(0)\n lock stats as s {{ io::println(f\"{{s.hits}}\") }}\n lock stats as mut m {{ m.hits = 2; m.hit(); &mut Stats l = &mut m; &Stats k = &m; i64 g = m.get() }}\n 0\n}}",
        src
    ));
    err(
        &format!("{}u8 main() {{ sync stats := Stats(0); lock stats as s {{ s.hit() }}; 0 }}", src),
        "cannot call the mutating method `hit`",
    );
    err(
        &format!("{}u8 main() {{ sync stats := Stats(0); lock stats as s {{ s.hits = 1 }}; 0 }}", src),
        "cannot assign to this place",
    );
}

#[test]
fn context_blocks() {
    let t = ok_main(
        "p := thread::spawn { 1 + 2 }\ni32 r = Future::join(p)\nFuture[i64] q = thread::spawn { mut total := 0i64\n total }\ni64 s = Future::join(q)",
    );
    assert_eq!(local_ty(&t, "p"), "Future[i32]");
    err_main("loop { p := thread::spawn { break } }", "`break` cannot leave a spawned block");
    err("u32 f() { p := thread::spawn { return 1 }; 0 }\nu8 main() { 0 }", "`return` cannot be used in a spawned block");
}

/// D46: futures are consumed by the associated functions `Future::join(p)` / `Future::cancel(p)`, never by
/// methods.
#[test]
fn futures_are_consumed_by_associated_functions() {
    let t = ok_main("p := thread::spawn { 1 }\ni32 r = Future::join(p)");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Join, .. })));
    err_main("p := thread::spawn { 1 }\ni32 r = p.join()", "replace `.` by `->`");
    err_main("p := thread::spawn { 1 }\n&Future[i32] l = &p\nl.cancel()", "`x->cancel(..)` moves `x`");
    let t = ok_main("p := thread::spawn { 1 }\ni32 r = p->join()\nq := thread::spawn { 2 }\nq->cancel()");
    let joins = main_body(&t)
        .exprs
        .iter()
        .filter(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. }));
    assert_eq!(joins.count(), 2);
    err_main("p := thread::spawn { 1 }\ni32 r = p->join(1)", "`p->join()` takes no arguments");
    err_main("p := thread::spawn { 1 }\np->wait()", "`->wait` needs a function `wait` that takes `Future[i32]` by value");
    err_main("p := thread::spawn { 1 }\nFuture::wait(p)", "no associated function `wait` on `Future`");
    err_main("p := thread::spawn { 1 }\ni32 r = Future::join(p, p)", "takes exactly one positional argument");
    err_main("i32 r = Future::join(5)", "expected a future `Future[T]`, found `i32`");
    let t = ok_main("p := thread::spawn { 1 }\nFuture::cancel(p)");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Cancel, .. })));
}

/// `thread::cancelled()` (cooperative cancellation) is a `u1` intrinsic.
#[test]
fn cancelled_builtin() {
    let t = ok_main("p := thread::spawn { mut n := 0\n while !thread::cancelled() && n < 10 { n += 1 }\n n }\nFuture::cancel(p)");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { kind: Intrinsic::Cancelled, .. })));
    err_main("u1 b = context::stopped()", "no function `stopped` in `context`");
    err_main("u1 b = thread::cancelled(1)", "takes no arguments");
}

/// `&sync T` / `&mut sync T` / `*mut sync T` (D244): links to and owners of shared storage, accessible only in `lock`
/// blocks. `&x` lends the storage for read locks, `&mut x` also for write locks.
#[test]
fn sync_types() {
    let t = ok_main("sync i64 counter = 0\nl := &counter\nlock *l as c { }\nw := &mut counter\nlock *w as mut c { c += 1 }");
    assert_eq!(local_ty(&t, "l"), "&sync i64");
    assert_eq!(local_ty(&t, "w"), "&mut sync i64");
    let t = ok_main("*mut sync i64 o = new 5i64\nlock *o as v { i64 x = v }\nlock *o as mut w { w = 2 }");
    assert_eq!(local_ty(&t, "o"), "*mut sync i64");
    assert_eq!(local_ty(&t, "w"), "&mut i64");
    let lock = main_body(&t).exprs.iter().find_map(|e| match &e.kind {
        ExprKind::Lock { targets, .. } => Some(targets[0].sync),
        _ => None,
    });
    assert_eq!(lock, Some(true));
    // a writable link lends the storage for reading too
    ok_main("sync i64 counter = 0\n&sync i64 r = &mut counter\nlock *r as c { }");
    err_main("sync i64 counter = 0\n&mut sync i64 r = &counter", "lends the shared storage for reading only");
    err_main("*mut sync i64 o = new 5i64\ni64 x = *o", "shared-mutable storage can only be accessed in a `lock` block");
    err("struct S(sync i64 x)\nu8 main() { 0 }", "a `sync` type can only be the target of a link or an owner");
    ok_main("sync i64 counter = 0\nlock counter as c { }\nlock counter as d { }");
}

/// D244: writing shared storage needs a writable link or owner; the errors fix the parameter or the call.
#[test]
fn writes_to_shared_storage_need_mut() {
    let src = "u0 add(&sync i64 c) {\n lock *c as mut v { v += 1 }\n}\nu8 main() { 0 }";
    let d = error_with(src, "cannot lock this place for writing: it is reached through the read-only `&sync i64`");
    assert_eq!(
        d.labels_by_line(src),
        vec!["2: this has the type `&sync i64`, which only reads", "1: the parameter `c` is declared here"]
    );
    assert_eq!(d.fixed(src), "u0 add(&mut sync i64 c) {\n lock *c as mut v { v += 1 }\n}\nu8 main() { 0 }");
    let src = "u0 add(&mut sync i64 c) { lock *c as mut v { v += 1 } }\nu8 main() { sync i64 n = 0\n add(&n)\n 0 }";
    let d = error_with(src, "this link lends the shared storage for reading only, but `&mut sync` is expected");
    assert_eq!(d.fixed(src), src.replace("add(&n)", "add(&mut n)"));
    // read-only owners and links reached otherwise get a hint
    err_main("*sync i64 o = new 5i64\nlock *o as mut v { v = 1 }", "it is reached through the read-only `*sync i64`");
    err_main("sync i64 n = 0\nl := &n\nw := &mut *l", "cannot lend this shared storage for writing");
    // a read-only link does not become writable
    err(
        "u0 add(&mut sync i64 c) { }\nu0 f(&sync i64 c) { add(c) }\nu8 main() { 0 }",
        "a read-only `&sync T` cannot become a writable `&mut sync T`",
    );
}

/// `sync T x`: shared-mutable globals.
#[test]
fn sync_globals() {
    let t = ok("sync i64 total = 0\nu8 main() { lock total as mut t { t += 1 }\n 0 }");
    assert_eq!(t.sync_statics.len(), 1);
    err("sync i64 total = 0\nu8 main() { i64 x = total\n 0 }", "can only be accessed in a `lock` block");
}

/// D103: `sync` globals may have run-time initializers, which run after the constant ones in declaration order.
#[test]
fn sync_globals_with_run_time_initializers() {
    let (t, own) = ok_own("sync [u32] b = make()\nsync u32 a = lock b as v { v.len as u32 }\nu32 K = 3\n\
                [u32] make() { new [K, 4] }\nu8 main() { 0 }");
    let order: Vec<DefId> = t.init_order.iter().copied().filter(|g| own.contains(g)).collect();
    assert_eq!(order.len(), 3);
    assert_eq!(t.runtime_inits.iter().filter(|g| own.contains(g)).count(), 2);
    assert!(!t.runtime_inits.contains(&order[0]), "the constant global `K` comes first");
    assert!(order[1] < order[2], "then `b` and `a` in declaration order");
    err_labeled(
        "@linear struct Conn(u32 fd)\nsync Conn c = Conn(1)\nu8 main() { 0 }",
        "the `sync` global `c` of type `Conn` cannot be destroyed when the program ends",
        &["`Conn` holds linear values"],
    );
}
