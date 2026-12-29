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
    err_main("sync i64 counter = 0\nlock counter as r { r += 1 }", "cannot write `r` here: it is only locked for reading");
}

/// A `lock` block locks each storage once: naming it twice is an error unless both bindings only read.
#[test]
fn lock_targets_name_different_storage() {
    let twice = "`counter` is locked twice by this `lock` block, which may write it";
    let d = error_with("u8 main() { sync i64 counter = 0\nlock counter as mut a, counter as b { a += b }\n0 }", twice);
    let labels: Vec<&str> = d.labels.iter().map(|l| l.msg.as_str()).collect();
    assert_eq!(labels, ["`counter` is locked here as `a`", "and here again as `b`"]);
    assert!(d.notes.iter().any(|n| n.contains("`a` and `b` would be two bindings to the same storage")), "{d:?}");
    err_main("sync i64 counter = 0\nlock counter as a, counter as mut b { b += a }", twice);
    err_main("sync i64 counter = 0\nl := &mut counter\nlock *l as mut a, * l as mut b { a += b }", "`*l` is locked twice");
    // read-only bindings may share their storage, and different variables are different storage
    ok_main("sync i64 counter = 0\nlock counter as a, counter as b { i64 s = a + b }");
    ok_main("sync i64 counter = 0\nsync i64 other = 0\nlock counter as mut a, other as mut b { a += b }");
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
        "cannot write `s.hits` here: it is only locked for reading",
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
    err_main("*mut sync i64 o = new 5i64\ni64 x = *o", "`sync` storage can only be accessed in a `lock` block");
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

/// The structs of the tests of writes under read locks.
const WORLD: &str = "struct Stats(u64 score)\nstruct Player([char] name, Stats stats)\nstruct World([Player] players, u64 epoch)\n\
                     sync World world = World([], 0)\n";

/// A write under an inner read lock (D142) is reported as a place locked only for reading, with the read lock and
/// the `sync` declaration, and fixed by an inner write lock on just the changed struct (or by locking the whole
/// place of the inner lock for writing).
#[test]
fn writes_under_inner_read_locks() {
    let src = format!(
        "{WORLD}u0 reward(usize i) {{\n lock world as w {{\n  lock w.players as ps {{\n   ps[i].stats.score += 10\n  }}\n }}\n}}\n\
         u8 main() {{ 0 }}"
    );
    let d = error_with(&src, "cannot write `ps[i].stats.score` here: it is only locked for reading");
    assert_eq!(
        d.labels_by_line(&src),
        vec!["7: this block locks `w.players` only for reading", "4: `world` is declared `sync` here: tasks share it"]
    );
    assert_eq!(
        d.hints(),
        vec![
            "lock just the part you change for writing: `lock ps[i].stats as mut s { s.score += 10 }` \
             (with a frame around it: `lock world as frame w`, `lock w.players as frame ps`)",
            "or lock all of `w.players` for writing: `lock w.players as mut ps` \
             (with a frame around it: `lock world as frame w`)",
        ]
    );
    ok(&d.fixed(&src));
    assert!(d.fixed(&src).contains("   lock ps[i].stats as mut s { s.score += 10 }\n"));
    ok(&d.fixes[1].apply(&src));
    // an element is locked on its own; the binding's name does not hide a variable in scope
    let src = format!("{WORLD}u8 main() {{\n s := 1u64\n lock world as w {{ lock w.players as ps {{ ps[0] = Player(\"a\", Stats(s)) }} }}\n 0\n}}");
    let d = error_with(&src, "cannot write `ps[0]` here");
    assert_eq!(d.hints()[0], "lock just the part you change for writing: `lock ps[0] as mut p { p = Player(\"a\", Stats(s)) }` (with a frame around it: `lock world as frame w`, `lock w.players as frame ps`)");
    ok(&d.fixed(&src));
    // the array an inner read lock holds keeps its length: a guard inside the block holds there (D142)
    let src = format!(
        "{WORLD}u0 drop_last(usize i) {{ lock world as w {{ lock w.players as ps {{ if i < ps.len {{ discard ps.pop() }} }} }} }}\n\
         u8 main() {{ 0 }}"
    );
    error_with(&src, "cannot modify this growable array: `ps` is only locked for reading");
    let src = format!("{WORLD}u8 main() {{\n p := 1u64\n lock world as w {{ lock w.players as ps {{ ps[0].stats.score = p }} }}\n 0\n}}");
    assert!(fixed(&src, "cannot write").contains("lock ps[0].stats as mut s { s.score = p }"));
    let src = format!("{WORLD}u8 main() {{\n s := 1u64\n lock world as w {{ lock w.players as ps {{ ps[0].stats.score = s }} }}\n 0\n}}");
    assert!(fixed(&src, "cannot write").contains("lock ps[0].stats as mut stats { stats.score = s }"));
}

/// A write under a read lock of a whole `sync` root: an inner write lock on the changed part, or a write lock of the
/// root. Other changes than assignments, and writes that read other places under the lock, get the hint as text.
#[test]
fn writes_under_read_locks_of_roots() {
    let src = format!("{WORLD}u8 main() {{\n lock world as w {{\n  w.epoch = 3\n }}\n 0\n}}");
    let d = error_with(&src, "cannot write `w.epoch` here: it is only locked for reading");
    assert_eq!(
        d.hints(),
        vec![
            "lock just the part you change for writing: `lock w.epoch as mut e { e = 3 }` \
             (with a frame around it: `lock world as frame w`)",
            "or lock all of `world` for writing: `lock world as mut w`",
        ]
    );
    ok(&d.fixed(&src));
    ok(&d.fixes[1].apply(&src));
    let src = format!("{WORLD}u8 main() {{ lock world as w {{ w.players.push(Player(\"a\", Stats(0))) }}\n 0 }}");
    let d = error_with(&src, "cannot modify this growable array: `w.players` is only locked for reading");
    assert_eq!(d.hints()[0], "lock just the part you change for writing: `lock w.players as mut p { .. }` (with a frame around it: `lock world as frame w`)");
    assert_eq!(d.fixes.len(), 1, "only the write lock of the root is a fix");
    let src = format!("{WORLD}u8 main() {{ lock world as w {{ w.epoch = w.epoch + 1 }}\n 0 }}");
    let d = error_with(&src, "cannot write `w.epoch` here");
    assert_eq!(d.hints()[0], "lock just the part you change for writing: `lock w.epoch as mut e { .. }` (with a frame around it: `lock world as frame w`)");
    // locks nest in tree order: a write through the outer binding inside an inner block
    let src = format!("{WORLD}u8 main() {{ lock world as w {{ lock w.players as ps {{ w.epoch = 1 }} }}\n 0 }}");
    let d = error_with(&src, "cannot write `w.epoch` here");
    assert!(d.hints()[0].starts_with("locks nest in tree order: write it outside of the inner block `lock w.players as ps { .. }`"));
    // storage lent for read locks only
    let src = "struct S(u64 n)\nu0 f(&sync S x) { lock *x as r { r.n = 1 } }\nu8 main() { 0 }";
    let d = error_with(src, "cannot write `r.n` here: it is only locked for reading");
    assert!(d.hints()[0].starts_with("`x` has the type `&sync S`, which lends the storage only for read locks"));
    assert!(d.fixes.is_empty());
    // a held view of other storage, and an immutable link, keep the old message
    err_main("mut i64 a = 0\nlock a as v { v = 1 }", "cannot assign to this place: it is reached through the immutable link");
    err("struct S(u64 n)\nu0 f(&S s) { s.n = 1 }\nu8 main() { 0 }", "it is reached through the immutable link `&S`");
}

/// An inner write lock writes its place: the root must be lent for writing, and no read-only owner on the way to the
/// place (also through the bindings of enclosing inner read locks) may freeze it.
#[test]
fn inner_write_locks_need_a_writable_path() {
    let types = "struct Stats(u64 hits)\nstruct Box(*mut Stats m)\nstruct World([Stats] v, *Stats o, Box b)\n";
    let src = format!("{types}u0 f(&sync World w) {{\n lock *w as frame r {{ lock r.v[0] as mut s {{ s.hits += 1 }} }}\n}}\nu8 main() {{ 0 }}");
    let d = error_with(&src, "cannot lock this place for writing: it is reached through the read-only `&sync World`");
    assert_eq!(
        d.labels_by_line(&src),
        vec!["5: this has the type `&sync World`, which only reads", "4: the parameter `w` is declared here"]
    );
    ok(&d.fixed(&src));
    // through an inner read lock, and through a read-only owner
    err(
        &format!("{types}u0 f(*sync World w) {{ lock *w as frame r {{ lock r.v as frame x {{ lock x[0] as mut h {{ h.hits += 1 }} }} }} }}\nu8 main() {{ 0 }}"),
        "cannot lock this place for writing: it is reached through the read-only `*sync World`",
    );
    let src = format!("{types}u0 f(&mut sync World w) {{ lock *w as frame r {{ lock r.o as frame x {{ lock x.hits as mut h {{ h += 1 }} }} }} }}\nu8 main() {{ 0 }}");
    let d = error_with(&src, "cannot lock this place for writing: it is reached through the read-only `*Stats`");
    assert!(d.hints()[0].starts_with("give the owner the type `*mut Stats`"));
    // a mutable owner reached through the read-only binding of an inner read lock, and inner read locks, may be locked
    ok(&format!("{types}u0 f(&mut sync World w) {{ lock *w as frame r {{ lock r.b as frame x {{ lock x.m as mut h {{ h.hits += 1 }} }} }} }}\nu8 main() {{ 0 }}"));
    ok(&format!("{types}u0 f(&sync World w) {{ lock *w as r {{ lock r.v[0] as s {{ u64 n = s.hits }} }} }}\nu8 main() {{ 0 }}"));
}

/// An inner lock through the binding of a block that holds its place for reading locks a part of it, not the place
/// itself (D142): the frame of the root reads its structure without a mark (a data race with a push), and a frame
/// inside it holds a mark on the place (two tasks waiting for each other). The fix locks the place for writing.
#[test]
fn inner_locks_lock_parts() {
    let src = "struct Stats(u64 score)\nstruct Player([char] name, Stats stats)\nsync [Player] players = []\n\
               u0 grow() {\n lock players as frame ps {\n  lock ps as mut q { q.push(Player(\"x\", Stats(0))) }\n }\n}\n\
               u8 main() { 0 }";
    let d = error_with(src, "cannot lock all of `ps` inside the block that holds it as a frame");
    assert_eq!(
        d.labels_by_line(src),
        vec!["5: this block holds `players` as a frame: other tasks hold it at the same time"]
    );
    assert_eq!(d.hints(), vec!["lock all of `players` for writing: `lock players as mut ps`"]);
    assert!(d.fixed(src).contains(" lock players as mut ps {\n"));
    ok(&d.fixed(src));
    // also for reading, and through the binding of an inner read lock
    err(&src.replace("as mut q", "as q"), "cannot lock all of `ps` inside the block that holds it as a frame");
    let types = "struct Stats(u64 hits)\nstruct World([Stats] v)\n";
    let src = format!(
        "{types}u0 f(&mut sync World w) {{\n lock *w as frame r {{\n  lock r.v as frame ps {{\n   lock ps as mut q {{ q.push(Stats(0)) }}\n  }}\n }}\n}}\n\
         u8 main() {{ 0 }}"
    );
    let d = error_with(&src, "cannot lock all of `ps` inside the block that holds it as a frame");
    assert_eq!(d.fixed(&src), src.replace("as frame ps", "as mut ps"));
    ok(&d.fixed(&src));
    // parts are locked, and a write lock holds the whole place
    ok(&format!("{types}u0 f(&mut sync World w) {{ lock *w as frame r {{ lock r.v as mut ps {{ lock ps[0] as mut s {{ s.hits += 1 }} }} }} }}\nu8 main() {{ 0 }}"));
    ok(&format!("{types}u0 f(&mut sync World w) {{ lock *w as mut r {{ lock r as mut q {{ q.v.push(Stats(0)) }} }} }}\nu8 main() {{ 0 }}"));
}

/// `sync T x`: shared-mutable globals.
#[test]
fn sync_globals() {
    let t = ok("sync i64 total = 0\nu8 main() { lock total as mut t { t += 1 }\n 0 }");
    assert_eq!(t.sync_statics.len(), 1);
    err("sync i64 total = 0\nu8 main() { i64 x = total\n 0 }", "can only be accessed in a `lock` block");
}

/// The types and `sync` variables of the tests of what may be named outside of a `lock` block. `VARS` are globals, or
/// locals of `main`.
const PARTS: &str = "struct K(i64 v)\nstruct S(*mut K o, K i, ?*mut K p)\nu0 look(&K k) { }\n\
                     &mut i64 pick(&mut [i64; 2] ys, i64 i) { &mut ys[i as usize] }\n";
const VARS: &str = "sync *mut K s = new K(1)\nsync ?*mut K p = some(new K(1))\nsync [*mut K] a = new [new K(1)]\n\
                    sync S t = S(new K(1), K(2), none)\nsync i64 n = 1\nsync *mut sync K q = new K(1)\n";

/// The program with the statement `stmt` in `main`, once with the variables as globals and once as locals.
fn with_sync_vars(stmt: &str) -> [String; 2] {
    let own = "*mut sync K o = new K(1)\n*mut sync *mut K oo = new new K(1)\nmut x := [1i64, 2]\n";
    [
        format!("{PARTS}{VARS}u8 main() {{\n{own}{stmt}\n0\n}}"),
        format!("{PARTS}u8 main() {{\n{VARS}{own}{stmt}\n0\n}}"),
    ]
}

/// What a `sync` variable or object owns is part of its storage: a dereference does not leave it. A link names the
/// whole storage or an error is reported, however deep the part lies.
#[test]
fn links_do_not_leave_sync_storage() {
    let links = [
        "l := &*s", "l := &mut *s", "l := &(*s)", "l := &*(s)", "look(&*s)", "l := some(&*s)", "(&mut *s).v = 9",
        "l := &*p?!", "l := &*a[0]", "l := &mut *a[0]", "l := &*a.pop()?!", "l := &*t.o", "l := &t.i", "l := &*t.p?!",
        "l := &*q", "l := &mut *q", "l := &**oo", "l := &(*o).v", "f := thread::spawn { (&*s).v }\ni := f->join()",
        // the operand is ordinary code
        "l := &*pick(&mut x, n)", "l := &*{ y := n\n&x[0] }",
    ];
    for stmt in links {
        with_sync_vars(stmt).iter().for_each(|src| err(src, "can only be accessed in a `lock` block"));
    }
    for stmt in ["l := &s", "l := &mut n", "l := &(n)", "l := &*o", "l := &mut *o\nlock l as mut v { v.v = 1 }", "l := &a\nlock *l as v { look(&*v[0]) }"] {
        with_sync_vars(stmt).iter().for_each(|src| { ok(src); });
    }
}

/// A `lock` target is the whole shared storage: a part would be locked without its lock being taken.
#[test]
fn parts_of_sync_storage_are_not_locked_alone() {
    let targets = ["*s", "(*s).v", "s.v", "*p?!", "*a[0]", "a[0]", "t.i", "*t.o", "*q", "**oo", "(*o).v"];
    for target in targets {
        for src in with_sync_vars(&format!("lock {target} as mut v {{ }}")) {
            err(&src, "a part of `sync` storage cannot be locked on its own");
        }
    }
    // a value read on the way to another place
    for target in ["x[n as usize]", "*pick(&mut x, n)"] {
        with_sync_vars(&format!("lock {target} as mut v {{ v = 2 }}")).iter()
            .for_each(|src| err(src, "`n` can only be accessed in a `lock` block"));
    }
    for stmt in ["lock s as mut v { v.v = 2 }", "lock *o as mut v { v.v = 2 }", "lock *oo as mut v { v.v = 1 }", "lock q as v { lock *v as mut w { w.v = 2 } }"] {
        with_sync_vars(stmt).iter().for_each(|src| { ok(src); });
    }
}

/// The errors name the variable and its declaration, and the hint is the block that fits what was written.
#[test]
fn errors_for_parts_of_sync_storage_show_the_block() {
    let src = "struct K(i64 v)\nsync *mut K s = new K(1)\nu8 main() {\n l := &mut *s\n 0\n}";
    let d = error_with(src, "the `sync` global `s` can only be accessed in a `lock` block");
    assert_eq!(d.labels_by_line(src), vec!["2: `s` is declared `sync` here"]);
    assert_eq!(d.notes[0], "the `sync` global `s` owns this part: its lock protects everything that is reached from it");
    assert_eq!(d.hints(), ["write `lock s as mut v { .. }` and link to the part as `&mut *v` in the block"]);
    let src = "struct K(i64 v)\nstruct S(*mut K o)\nu8 main() {\n sync S t = S(new K(1))\n lock *t.o as v { }\n 0\n}";
    let d = error_with(src, "a part of `sync` storage cannot be locked on its own");
    assert_eq!(d.labels_by_line(src), vec!["4: `t` is declared `sync` here"]);
    assert_eq!(d.hints(), ["lock all of it with `lock t as v { .. }` and use the part as `*v.o` in the block"]);
    // an index that reads the storage as well is written with the binding, too
    let src = "struct S([i64] a, usize n)\nsync S s = S([1, 2], 0)\nu8 main() {\n lock s.a[s.n] as mut v { v = 3 }\n 0\n}";
    let d = error_with(src, "a part of `sync` storage cannot be locked on its own");
    assert_eq!(d.hints(), ["lock all of it with `lock s as mut v { .. }` and use the part as `v.a[v.n]` in the block"]);
    ok(&src.replace("lock s.a[s.n] as mut v { v = 3 }", "lock s as mut v { v.a[v.n] = 3 }"));
    // behind a link to the storage; the part itself is no second error
    let src = "struct K(i64 v)\nstruct S(*mut K o)\nu0 f(&sync S l) { k := &*(*l).o }\nu8 main() { 0 }";
    let d = error_with(src, "`sync` storage can only be accessed in a `lock` block");
    assert_eq!(d.notes[0], "the storage behind this link or owner is `sync` and owns this part: its lock protects everything that is reached from it");
    assert_eq!(d.hints(), ["write `lock *l as v { .. }` and link to the part as `&*v.o` in the block"]);
    assert_eq!(check(src).1.errors().count(), 1);
    let src = "struct K(i64 v)\nu0 f(*sync K o) { i := (*o).v }\nu8 main() { 0 }";
    let d = error_with(src, "`sync` storage can only be accessed in a `lock` block");
    assert_eq!(d.hints(), ["write `lock *o as v { .. }` (or `as mut v` to modify it)"]);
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

/// A frame binding read outside of navigation (D142) gets a hint naming the place to lock in an inner block: the
/// whole field or index chain read, or (for a bare use) the advice to lock its parts.
#[test]
fn frame_reads_name_the_place_to_lock() {
    let src = format!(
        "{WORLD}u0 f() {{\n lock world as frame w {{\n  e := w.epoch\n  lock w.players[0].stats as mut s {{ s.score += e }}\n }}\n}}\n\
         u8 main() {{ 0 }}"
    );
    let d = error_with(&src, "`w` cannot be used here: other tasks may write parts of what it locks");
    assert_eq!(d.hints(), vec!["lock what is read here in an inner block: `lock w.epoch as v { .. }`"]);
    let src = format!(
        "{WORLD}u0 f() {{\n lock world as frame w {{\n  n := w.players.len\n  lock w.players[0].stats as mut s {{ s.score += n }}\n }}\n}}\n\
         u8 main() {{ 0 }}"
    );
    let d = error_with(&src, "`w` cannot be used here");
    assert_eq!(d.hints(), vec!["lock what is read here in an inner block: `lock w.players as v { .. }`"]);
}

/// D-2026-12-22b: a `lock` target that is a link to shared storage locks the storage it points to (`lock l` is
/// `lock *l`), in parameters, `mut` variables and lambdas, alone or in a multi-lock; never the link variable itself.
#[test]
fn links_to_shared_storage_lock_their_target() {
    let t = ok("u0 add(&mut sync i64 c) {\n lock c as mut v { v += 1 }\n lock *c as mut w { w += 1 }\n}\nu8 main() { 0 }");
    let add = t.bodies.values().find(|b| b.locals.iter().any(|l| l.name == "v")).expect("the body of `add`");
    for name in ["v", "w"] {
        let l = add.locals.iter().find(|l| l.name == name).unwrap();
        assert_eq!(ty_name(&t, l.ty), "&mut i64", "{name}");
    }
    ok_main("sync i64 n = 0\nmut l := &mut n\nlock l as mut v { v = 2 }");
    ok("sync i64 r = 3\nu0 f(&sync i64 a, &mut sync i64 b) { lock a as x, b as mut y, r as z { y += x + z } }\nu8 main() { 0 }");
    ok_main("sync u1 s = false\nf := (u8 w, &mut sync u1 l) => { lock l as mut v { v = w > 0 } }\nf(1, &mut s)");
}

/// The owner's program: a write lock through a read-only `&sync` lambda parameter is exactly one error, which names
/// the parameter and fixes its type; the binding's type follows the storage, so writing it gives no other error.
#[test]
fn write_locks_through_read_only_links_fix_the_parameter() {
    let src = "u8 main() {\n sync u1 flag = false\n f := (u8 w, &sync u1 l) => {\n  lock l as mut sl { sl = true }\n }\n \
               f(1, &flag)\n 0\n}";
    let (_, diags) = check(src);
    let errors: Vec<&Diag> = diags.errors().collect();
    assert_eq!(errors.len(), 1, "{errors:#?}");
    let d = errors[0];
    assert_eq!(d.msg, "cannot lock this place for writing: it is reached through the read-only `&sync u1`");
    assert_eq!(
        d.labels_by_line(src),
        vec!["4: this has the type `&sync u1`, which only reads", "3: the parameter `l` is declared here"]
    );
    assert_eq!(d.fixed(src), src.replace("(u8 w, &sync u1 l)", "(u8 w, &mut sync u1 l)"));
}

/// An inner write lock needs frames around it (D-2026-12-17f): all blocks that only read are named, and the fix makes
/// them frames; an inner lock in them may still read.
#[test]
fn inner_write_locks_need_frames() {
    let src = format!(
        "{WORLD}u0 f() {{\n lock world as w {{\n  lock w.players as ps {{\n   lock ps[0].stats as mut s {{ s.score = 1 }}\n  }}\n }}\n}}\n\
         u8 main() {{ 0 }}"
    );
    let d = error_with(&src, "cannot lock `ps[0].stats` for writing inside a read lock");
    assert_eq!(
        d.labels_by_line(&src),
        vec![
            "7: this block holds `w.players` for reading: nothing in it changes meanwhile",
            "6: this block holds `world` for reading: nothing in it changes meanwhile",
        ]
    );
    assert_eq!(
        d.hints(),
        vec!["lock what is around it as a frame: `lock world as frame w`, `lock w.players as frame ps`"]
    );
    ok(&d.fixed(&src));
    ok(&src.replace("as mut s { s.score = 1 }", "as s { _x := s.score }"));
}

/// The binding of a frame only names the places of inner locks: writes through it are errors, reported once.
#[test]
fn frames_are_only_navigated() {
    let src = format!("{WORLD}u8 main() {{\n lock world as frame w {{ w.epoch = 3 }}\n 0\n}}");
    let d = error_with(&src, "cannot write `w.epoch` here: it is only locked as part of a frame");
    ok(&d.fixed(&src));
    ok(&d.fixes[1].apply(&src));
    let spaced = src.replace("frame w", "frame  w");
    ok(&error_with(&spaced, "cannot write `w.epoch` here").fixes[1].apply(&spaced));
    let read = "`w` cannot be used here: other tasks may write parts of what it locks";
    err(&format!("{WORLD}u8 main() {{\n lock world as frame w {{ _x := w.epoch }}\n 0\n}}"), read);
    // a frame around an inner lock that only reads is a frame as well
    err(&format!("{WORLD}u8 main() {{\n lock world as frame w {{ _x := w.epoch\n lock w.players as ps {{ _n := ps.len }} }}\n 0\n}}"), read);
}

/// The error of a block on two parts of `World` whose first target `x` is locked further by `inner`.
fn opened_first(inner: &str) -> (String, Diag) {
    let src = format!(
        "struct Leaf(u64 n)\nstruct Part(Leaf f, Leaf g)\nstruct World(Part a, Part b)\nu0 go(&mut sync World w) {{\n lock *w as frame r {{\n  \
         lock r.a as frame x, r.b as mut y {{\n   {inner}\n  }}\n }}\n}}\nu8 main() {{ 0 }}"
    );
    let (_, diags) = check(&src);
    let errors: Vec<&Diag> = diags.errors().collect();
    assert_eq!(errors.len(), 1, "{errors:#?}");
    let d = errors[0].clone();
    (src, d)
}

/// D142: of the targets of a block only the last one is locked further; the error offers to lock the part in the outer
/// block, and to lock the whole target for writing.
#[test]
fn inner_locks_open_the_last_target() {
    let (src, d) = opened_first("lock x.f as mut p { p.n += y.g.n }");
    assert_eq!(d.msg, "potential deadlock: `x.f` is locked while `r.b` is held, which comes later in the lock order");
    assert_eq!(
        d.labels_by_line(&src),
        vec!["6: this `lock` block holds `r.b` until its end", "7: a part of `r.a` is locked here"]
    );
    assert_eq!(
        d.hints(),
        vec![
            "lock only the part, together with the others, and leave out the inner block: \
             `lock r.a.f as mut p, r.b as mut y`",
            "lock `r.a` for writing, then its parts need no lock of their own: `lock r.a as mut x, r.b as mut y`",
        ]
    );
    let fixed = src.replace("r.a as frame x", "r.a as mut x");
    assert_eq!(d.fixed(&src), fixed);
    ok(&fixed);
    ok(&src.replace("lock r.a as frame x, r.b as mut y", "lock r.a.f as mut p, r.b as mut y").replace("lock x.f as mut p { p.n += y.g.n }", "p.n += y.g.n"));
    // the last target, in any position of the header
    ok(&src.replace("lock r.a as frame x, r.b as mut y", "lock r.b as frame x, r.a as mut y"));
    // an inner lock that only reads waits as well, for a task that writes there; a target locked for reading needs none
    let (src, d) = opened_first("lock x.f as p { y.g.n += p.n }");
    assert_eq!(
        d.hints(),
        vec![
            "nothing in `r.a` is written here: lock it for reading, then its parts are read without locks of their own: \
             `lock r.a as x, r.b as mut y`"
        ]
    );
    ok(&src.replace("r.a as frame x", "r.a as x").replace("lock x.f as p { y.g.n += p.n }", "y.g.n += x.f.n"));
    // two inner blocks: the part alone is not enough
    let (_, d) = opened_first("lock x.f as mut p { p.n += y.g.n }\n   lock x.g as mut p { p.n += 1 }");
    assert_eq!(d.hints().len(), 1, "{:?}", d.hints());
}
