//! Concurrency: deadlock checks (`D`), isolation checks (`T`), lock acquisitions (`K`), context views (`a`) and
//! access checks that conflict with a running context (`A`).

use super::*;

/// The messages of the errors hybrid borrow checking reported.
fn errors(o: &Out) -> Vec<String> {
    o.hbc.diags.iter().map(|d| d.msg.clone()).collect()
}

#[test]
fn deadlock_checks_outside_of_locks_are_proven() {
    let o = run("smu i64 c = 0\nu0 add() { lock c as mut v { v += 1 } }\n\
                 u8 main() { p := context { 1 }\n i32 r = Promise::join(p)\n smu i64 d = 0\n lock d as mut v { v = 2 }\n 0 }");
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    // no context runs while `main` locks `d`: nothing is acquired
    assert!(o.all_proven("main", RtKind::LockAcquire));
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
}

/// Runs hybrid borrow checking with `--no-atomic-locks`: for tests of which blocks contend.
fn run_locked(src: &str) -> Out {
    run_with(src, crate::passes::hbc::Settings { atomic_locks: false, ..Default::default() })
}

/// The `lock` blocks of the item with the path `item` (a function, or a context `f::context#1`), in id order:
/// `true` for the blocks that acquire nothing.
fn erased(o: &Out, item: &str) -> Vec<bool> {
    let entries = o.hbc.table.entries.iter();
    entries
        .filter(|e| e.info.id.kind == RtKind::LockAcquire)
        .filter(|e| crate::utils::items::item_path(&o.program, e.info.id.item) == item)
        .map(|e| e.verdict == Verdict::Proven)
        .collect()
}

#[test]
fn locks_are_erased_where_no_other_context_is_alive() {
    // before the start, in the only context while `main` waits in the join, and after the join
    let o = run("smu [i64] c = new [i64]
                 u8 main() { lock c as mut v { v.push(1) }
 p := context { lock c as mut v { v.push(2) } }
                  Promise::join(p)
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main"), [true, true]);
    assert_eq!(erased(&o, "main::context#1"), [true]);
    assert_eq!(o.hbc.table.locks.erased, 3);
    // `main` locks while the context runs: both blocks keep the lock, the block after the join does not
    let o = run("smu [i64] c = new [i64]
                 u8 main() { p := context { lock c as mut v { v.push(2) } }
 lock c as mut v { v.push(1) }
                  Promise::join(p)
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main"), [false, true]);
    assert_eq!(erased(&o, "main::context#1"), [false]);
}

#[test]
fn read_locks_do_not_contend_with_each_other() {
    let src = |write: &str| {
        format!(
            "smu [i64] c = new [i64]
i64 len() {{ mut n := 0i64
 lock c as v {{ n = v.len as i64 }}
 n }}
             u8 main() {{ p := context {{ len() }}
 q := context {{ len() }}
 {write}
              i64 a = Promise::join(p)
 i64 b = Promise::join(q)
 0 }}"
        )
    };
    assert_eq!(erased(&run(&src("")), "len"), [true]);
    assert_eq!(erased(&run(&src("lock c as mut v { v.push(1) }")), "len"), [false]);
}

#[test]
fn contexts_started_in_a_loop_contend_with_themselves() {
    let o = run("smu [i64] c = new [i64]
                 u8 main() { mut ps := new [Promise[u0]]
                  for i in 0..4 { ps.push(context { lock c as mut v { v.push(1) } }) }
                  for p in ps { Promise::join(p) }
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main::context#1"), [false]);
    assert_eq!(erased(&o, "main"), [true]);
}

#[test]
fn a_promise_that_leaves_its_function_keeps_every_lock() {
    let o = run("smu [i64] c = new [i64]
                 Promise[u0] start() { context { lock c as mut v { v.push(1) } } }
                 u8 main() { p := start()
 Promise::join(p)
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main"), [false]);
    assert_eq!(erased(&o, "start::context#1"), [false]);
}

#[test]
fn blocks_held_around_a_call_that_starts_contexts_overlap_with_them() {
    let o = run("smu [i64] c = new [i64]
smu [i64] d = new [i64]
                 u0 work() { p := context { lock c as mut v { v.push(1) }
 lock d as mut v { v.push(1) } }
                  Promise::join(p) }
                 u8 main() { lock c as v { }
 lock d as mut w { assume unlocked
 work() }
 0 }");
    // the context waits for `d` (held by `main` around the call), never for `c`
    assert_eq!(erased(&o, "work::context#1"), [true, false]);
}

#[test]
fn one_word_globals_with_single_access_blocks_become_atomic() {
    let src = |block: &str| {
        format!(
            "smu i64 hits = 0
u0 work() {{ {block} }}
             u8 main() {{ p := context {{ work() }}
 work()
 Promise::join(p)
 0 }}"
        )
    };
    let o = run(&src("lock hits as mut h { h += 1 }"));
    assert_eq!(o.hbc.table.locks.atomic, 1);
    assert!(o.all_proven("work", RtKind::LockAcquire));
    // not with `--no-atomic-locks` (D186)
    let o = run_locked(&src("lock hits as mut h { h += 1 }"));
    assert_eq!((o.hbc.table.locks.atomic, o.hbc.table.locks.kept), (0, 1));
    // two accesses in one block need the lock
    let o = run(&src("lock hits as mut h { h += 1
 h *= 2 }"));
    assert_eq!((o.hbc.table.locks.atomic, o.hbc.table.locks.kept), (0, 1));
}

#[test]
fn updates_computed_through_temporaries_become_atomic() {
    let src = |block: &str| {
        format!(
            "smu i64 hits = 0
u0 work(i64 t) {{ {block} }}
             u8 main() {{ p := context {{ work(2) }}
 work(3)
 Promise::join(p)
 0 }}"
        )
    };
    let kept = |block: &str| {
        let o = run(&src(block));
        (o.hbc.table.locks.atomic, o.hbc.table.locks.kept)
    };
    // the read of the old value and the arithmetic on it form one read-modify-write
    assert_eq!(kept("lock hits as mut h { h = (h + t) % 1000 }"), (1, 0));
    assert_eq!(kept("lock hits as mut h { h = (h * 3 + t) / 7 - 1 }"), (1, 0));
    assert_eq!(kept("lock hits as mut h { old := h\n h = old + t }"), (1, 0));
    // a local read before it is assigned in the update would change in every round of the loop
    assert_eq!(kept("mut x := t\n lock hits as mut h { y := x + h\n x = y\n h = y }"), (0, 1));
    // a read of the old value without a write is a read block's shape, not a write block's
    assert_eq!(kept("lock hits as mut h { x := h + t }"), (0, 1));
}

#[test]
fn waits_while_holding_a_lock_are_refuted() {
    let o = run("u8 main() { smu i64 a = 1\n smu i64 b = 2\n lock a as mut x { lock b as mut y { y += x } }\n 0 }");
    assert!(o.verdicts("main", RtKind::DeadlockCheck).iter().any(|v| matches!(v, Verdict::Refuted(_))));
    // two `smu` locals are ordered by address only (D142)
    assert!(errors(&o).iter().any(|e| e.contains("`b` is locked while a lock on other shared-mutable storage")));
    let src = "u8 main() { smu i64 a = 1\n p := context { 2 }\n lock a as mut x { x += Promise::join(p) }\n 0 }";
    let o = run(src);
    assert!(errors(&o).iter().any(|e| e.contains("waiting for a context while holding a lock")));
    let d = &o.hbc.diags[0];
    let labels = d.labels_by_line(src);
    assert!(labels.contains(&"3: this `lock` block holds a lock on shared-mutable storage until its end".into()));
    assert!(labels.contains(&"3: waiting for a context here".into()), "{labels:?}");
    assert!(d.hints()[0].starts_with("join or cancel promises after the `lock` block"), "{:?}", d.hints());
}

#[test]
fn view_conflicts_name_the_context_start() {
    let src = "@copy struct Acc(i64 total)\nu8 main() { mut acc := Acc(1)\n \
               p := context { &Acc l = &acc\n l.total * 2 }\n \
               acc.total = 7\n i64 r = Promise::join(p)\n 0 }";
    let d = &run(src).hbc.diags[0];
    assert_eq!(d.labels_by_line(src), vec!["3: the context started here reads `acc` by link"]);
    assert!(d.hints()[0].starts_with("join (or cancel) the promise before this access"), "{:?}", d.hints());
}

#[test]
fn calls_under_locks_make_callee_waits_residual_or_errors() {
    // a function pointer read from memory that a cast reinterprets can be anything: the waits of the functions of
    // its type stay checked
    let src = "extern \"C\" { #mut u8 malloc(usize n) }\n@copy struct Cb(fn u0 () f)\n\
               u0 any() { p := unsafe malloc(8) as #mut Cb\n g := unsafe (*p).f\n g() }\n\
               smu i64 t = 0\nu0 add() { lock t as mut v { v += 1 } }\n\
               u0 apply(fn u0 () f) { f() }\nu8 main() { smu i64 o = 0\n lock o as mut v { apply(add) }\n add()\n 0 }";
    let o = run(src);
    assert!(o.reasons("add", RtKind::DeadlockCheck).contains(&ReasonKind::LockOrder));
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    // otherwise the call through the pointer calls `add` (its target set, D155): a definite wait under the lock
    let o = run("smu i64 t = 0\nu0 add() { lock t as mut v { v += 1 } }\nu0 apply(fn u0 () f) { f() }\n\
                 u8 main() { smu i64 o = 0\n lock o as mut v { apply(add) }\n add()\n 0 }");
    assert!(errors(&o).iter().any(|e| e.contains("deadlock: `apply` may lock `t`")), "{:?}", errors(&o));
    // a direct call of a function that waits is an error
    let o = run("smu i64 t = 0\nu0 add() { lock t as mut v { v += 1 } }\n\
                 u8 main() { smu i64 o = 0\n lock o as mut v { add() }\n 0 }");
    assert!(errors(&o).iter().any(|e| e.contains("deadlock: `add` may lock `t`")));
}

/// Q43 of D104, D142: a function that may lock out of order on some path, or through a call, must not be called
/// inside a `lock` block; the error shows the chain of calls to the lock. `assume unlocked` before it is the escape.
#[test]
fn calls_of_functions_that_may_wait_inside_locks_are_errors() {
    let src = |assume: &str| {
        format!(
            "smu i64 t = 0\nu0 maybe(u1 b) {{ if b {{ {assume}\n lock t as mut v {{ v += 1 }} }} }}\n\
             u0 outer(u1 b) {{ maybe(b) }}\n\
             u8 main() {{ smu i64 o = 0\n lock o as mut v {{ outer(false) }}\n 0 }}"
        )
    };
    let text = src("");
    let o = run(&text);
    let [d] = o.hbc.diags.as_slice() else { panic!("one error expected: {:?}", errors(&o)) };
    assert!(d.msg.starts_with("deadlock: `outer` may lock `t`"), "{}", d.msg);
    let labels = d.labels_by_line(&text);
    assert_eq!(labels, vec![
        "6: this `lock` block holds a lock on shared-mutable storage that is not a global until its end",
        "6: `outer` is called here",
        "4: `outer` calls `maybe` here, which may lock `t`",
        "3: `maybe` locks `t` here",
    ]);
    assert!(d.hints().iter().any(|h| h.contains("`assume unlocked`")), "{:?}", d.hints());
    let o = run(&src("assume unlocked"));
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    // the test of the assumption stays, the check of the wait is proven
    assert!(matches!(o.verdicts("maybe", RtKind::DeadlockCheck)[..], [Verdict::Residual(_), Verdict::Proven]));
}

#[test]
fn isolation_of_values_without_links_is_proven() {
    let o = run("struct P(i32 x, *i32 y)\nu8 main() { v := P(1, new 2)\n p := context { w := v\n w.x }\n \
                 i32 r = Promise::join(p)\n 0 }");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // a link of the starting function still points into the moved object: the check stays, naming the holder
    let o = run("@copy struct N(i32 x)\nu8 main() { n := new N(1)\n &N l = &*n\n i32 a = l.x\n \
                 p := context { m := n\n m.x }\n i32 r = Promise::join(p)\n 0 }");
    assert!(o.all_proven("main", RtKind::IsolationCheck), "`l` is not used again: it ends at its last use");
    let o = run("@copy struct N(i32 x)\nu8 main() { n := new N(1)\n &N l = &*n\n \
                 p := context { m := n\n m.x }\n i32 r = Promise::join(p) + l.x\n 0 }");
    assert_eq!(o.reasons("main", RtKind::IsolationCheck), vec![ReasonKind::PathJoin], "`l` is used afterwards");
    // the link ends before the context starts: no link of the program points into the moved object
    let o = run("@copy struct N(i32 x)\nu8 main() { n := new N(1)\n { &N l = &*n\n i32 a = l.x }\n \
                 p := context { m := n\n m.x }\n i32 r = Promise::join(p)\n 0 }");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // an owner parameter whose object a caller still links into: the region is not closed on entry
    let o = run("use std.io\n@copy struct N(i32 x)\n\
                 i32 start(*mut N n) { p := context { m := n\n m.x }\n Promise::join(p) }\n\
                 u8 main() { n := new N(1)\n &N l = &*n\n i32 r = start(n)\n io::println(f\"{l.x}\")\n 0 }");
    assert!(o.reasons("start", RtKind::IsolationCheck).contains(&ReasonKind::HeapTarget));
}

/// D149: the view of a context is bookkeeping for the access checks that may run while it is held; accesses after
/// the join do not read it.
#[test]
fn context_views_without_observers_are_erased() {
    let owner = "struct Point(u32 x, u32 y)\nu8 main() { mut p := Point(23, 56)\n promise := context { p.x += 1 }\n \
                 promise->join()\n p.x += 1\n 0 }";
    let o = run(owner);
    assert!(o.all_proven("main", RtKind::ViewRegistration));
    assert!(o.all_proven("main", RtKind::AccessCheck));
    // a write through a link that may point to `p` while the context runs is checked against the view
    let o = run("struct Point(u32 x, u32 y)\nu0 f(u1 b) { mut p := Point(23, 56)\n mut q := Point(1, 2)\n \
                 &mut Point l = if b { &mut p } else { &mut q }\n promise := context { p.x += 1 }\n \
                 l.y += 1\n promise->join() }\nu8 main() { f(true)\n 0 }");
    assert!(o.verdicts("f", RtKind::ViewRegistration).iter().all(|v| matches!(v, Verdict::Residual(_))));
    assert!(o.verdicts("f", RtKind::AccessCheck).iter().any(|v| matches!(v, Verdict::Residual(_))));
}

/// D149: the links a context is given end where its promise is joined, also by a function it is passed to or by a
/// consuming loop over an array of promises: destroying the linked locals afterwards needs no lifetime check.
#[test]
fn links_given_to_contexts_end_at_the_join() {
    let point = "struct Point(u32 x, u32 y)\n";
    let joined = [
        "u8 main() { mut p := Point(23, 56)\n promise := context { p.x += 1 }\n promise->join()\n p.x += 1\n 0 }",
        "u0 finish(Promise[u0] p) { p->join() }\n\
         u8 main() { mut p := Point(23, 56)\n finish(context { p.x += 1 })\n p.x += 1\n 0 }",
        "u8 main() { mut p := Point(1, 2)\n mut q := Point(3, 4)\n ps := [context { p.x += 1 }, context { q.x += 1 }]\n \
         for pr in ps { pr->join() }\n 0 }",
        "u8 main() { mut p := Point(1, 2)\n mut ws := new [Promise[u0]]\n ws.push(context { p.x += 1 })\n \
         for w in ws { w->cancel() }\n 0 }",
    ];
    for src in joined {
        let o = run(&format!("{point}{src}"));
        assert!(o.all_proven("main", RtKind::LifetimeCheck), "{src}");
        assert!(o.all_proven("main", RtKind::LinkCount), "{src}");
        assert!(o.all_proven("main", RtKind::ViewRegistration), "{src}");
    }
    // the value of the join links to `p` and outlives it: a static obligation (D124)
    let o = run(&format!("{point}u8 main() {{ other := Point(0, 0)\n mut &Point keep = &other\n \
                          {{ mut p := Point(1, 2)\n pr := context {{ &p }}\n keep = pr->join() }}\n \
                          u32 x = keep.x\n 0 }}"));
    assert!(errors(&o).iter().any(|e| e.contains("`keep` may still link into it")), "{:?}", errors(&o));
}

#[test]
fn context_views_and_definite_conflicts() {
    let o = run("@copy struct A(i32 t)\nu8 main() { mut a := A(1)\n p := context { &A l = &a\n l.t }\n i32 b = a.t\n \
                 i32 r = Promise::join(p)\n a.t = 2\n 0 }");
    assert!(o.all_proven("main", RtKind::ViewRegistration), "a read does not conflict with a shared view");
    assert!(errors(&o).is_empty(), "reads and accesses after the join are fine: {:?}", errors(&o));
    let o = run("@copy struct A(i32 t)\nu8 main() { mut a := A(1)\n \
                 p := context { &mut A l = &mut a\n l.t = 3 }\n i32 b = a.t\n \
                 Promise::join(p)\n 0 }");
    assert!(errors(&o).iter().any(|e| e.contains("`a` cannot be read here: a running context uses it")));
}

/// Every context thread runs the initializers of the `@tls` globals when it starts: their blocks may overlap with
/// the blocks of the thread that starts the context.
#[test]
fn blocks_in_initializers_of_thread_locals_overlap_with_the_surroundings_of_contexts() {
    let o = run_locked("smu i64 c = 0
i64 seed() { lock c as mut v { v += 1 }
 0 }
@tls mut i64 t = seed()
u8 main() { p := context { 1 }
 lock c as mut v { v += 1 }
 i32 r = Promise::join(p)
 0 }");
    assert_eq!(erased(&o, "main"), [false]);
    assert_eq!(erased(&o, "seed"), [false]);
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
}
