//! Concurrency: deadlock checks (`D`), isolation checks (`T`), lock acquisitions (`K`), context views (`a`) and
//! access checks that conflict with a running task (`A`).

use super::*;

#[test]
fn deadlock_checks_outside_of_locks_are_proven() {
    let o = run("sync i64 c = 0\nu0 add() { lock c as mut v { v += 1 } }\n\
                 u8 main() { p := thread::spawn { 1 }\n i32 r = Future::join(p)\n sync i64 d = 0\n lock d as mut v { v = 2 }\n 0 }");
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    // no context runs while `main` locks `d`: nothing is acquired
    assert!(o.all_proven("main", RtKind::LockAcquire));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
}

/// Runs hybrid borrow checking with `--no-atomic-locks`: for tests of which blocks contend.
fn run_locked(src: &str) -> Out {
    run_with(src, crate::passes::hbc::Settings { atomic_locks: false, ..Default::default() })
}

/// The `lock` blocks of the item with the path `item` (a function, or a context `f::task#1`), in id order:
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
    let o = run("sync [i64] c = new [i64]
                 u8 main() { lock c as mut v { v.push(1) }
 p := thread::spawn { lock c as mut v { v.push(2) } }
                  Future::join(p)
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main"), [true, true]);
    assert_eq!(erased(&o, "main::task#1"), [true]);
    assert_eq!(o.hbc.table.locks.erased, 3);
    // `main` locks while the task runs: both blocks keep the lock, the block after the join does not
    let o = run("sync [i64] c = new [i64]
                 u8 main() { p := thread::spawn { lock c as mut v { v.push(2) } }
 lock c as mut v { v.push(1) }
                  Future::join(p)
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main"), [false, true]);
    assert_eq!(erased(&o, "main::task#1"), [false]);
}

#[test]
fn read_locks_do_not_contend_with_each_other() {
    let src = |write: &str| {
        format!(
            "sync [i64] c = new [i64]
i64 len() {{ mut n := 0i64
 lock c as v {{ n = v.len as i64 }}
 n }}
             u8 main() {{ p := thread::spawn {{ len() }}
 q := thread::spawn {{ len() }}
 {write}
              i64 a = Future::join(p)
 i64 b = Future::join(q)
 0 }}"
        )
    };
    assert_eq!(erased(&run(&src("")), "len"), [true]);
    assert_eq!(erased(&run(&src("lock c as mut v { v.push(1) }")), "len"), [false]);
}

#[test]
fn contexts_started_in_a_loop_contend_with_themselves() {
    let o = run("sync [i64] c = new [i64]
                 u8 main() { mut ps := new [Future[u0]]
                  for i in 0..4 { ps.push(thread::spawn { lock c as mut v { v.push(1) } }) }
                  for p in ps { Future::join(p) }
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main::task#1"), [false]);
    assert_eq!(erased(&o, "main"), [true]);
}

#[test]
fn a_future_that_leaves_its_function_keeps_every_lock() {
    let o = run("sync [i64] c = new [i64]
                 Future[u0] start() { thread::spawn { lock c as mut v { v.push(1) } } }
                 u8 main() { p := start()
 Future::join(p)
 lock c as v { }
 0 }");
    assert_eq!(erased(&o, "main"), [false]);
    assert_eq!(erased(&o, "start::task#1"), [false]);
}

/// `main` with `body` in it, where `fill` locks `c` in a context: whether the block of `main` after `body` and the one
/// in `fill` acquire nothing.
fn erased_after(body: &str) -> (bool, bool) {
    let o = run(&format!(
        "sync [i64] c = new [i64]
u0 fill() {{ lock c as mut v {{ v.push(1) }} }}
u0 exchange(&mut Future[u0] a, &mut Future[u0] b) {{ swap(a, b) }}
u0 keep(&mut Future[u0] _a, &mut Future[u0] _b) {{ }}
@tls mut u8 choice = 1
u1 either() {{ choice == 1 }}
Future[u0] first(Future[u0] a, Future[u0] b) {{ b->join()
 a }}
trait Exchange {{ u0 run(&mut Future[u0] a, &mut Future[u0] b) }}
struct Swap(u8 n)
impl Exchange for Swap {{ u0 run(&mut Future[u0] a, &mut Future[u0] b) {{ swap(a, b) }} }}
u0 with[T: Exchange](T _t, &mut Future[u0] a, &mut Future[u0] b) {{ T::run(a, b) }}
usize count(&[Future[u0]] fs) {{ fs.len }}
u8 main() {{ {body}
 0 }}"
    ));
    assert!(o.errors().is_empty(), "{body}: {:?}", o.errors());
    (erased(&o, "main")[0], erased(&o, "fill")[0])
}

/// A join of `f` ends the context whose future is in `f`, which need not be the one stored there last: through a mutable
/// link the futures of two variables change places. The context that still runs keeps the locks.
#[test]
fn a_join_of_an_exchanged_future_does_not_end_the_context_started_into_the_variable() {
    let two = "mut f := thread::spawn fill()\n mut g := thread::spawn { }\n";
    let rest = "f->join()\n lock c as mut v { v.push(2) }\n g->join()";
    let arrays = "mut a := new [thread::spawn fill()]\n mut b := new [thread::spawn { }]\n";
    let nested = "mut a := new [new [thread::spawn fill()]]\n";
    let empty = "for b in a { for x in b { x->join() } }\n lock c as mut v { v.push(2) }";
    let each = "for x in a { x->join() }\n lock c as mut v { v.push(2) }\n for x in b { x->join() }";
    for body in [
        format!("{two} swap(&mut f, &mut g)\n {rest}"),
        format!("{two} exchange(&mut f, &mut g)\n {rest}"),
        format!("{two} with(Swap(1), &mut f, &mut g)\n {rest}"),
        format!(
            "{two} fn u0 (&mut Future[u0], &mut Future[u0]) k = if either() {{ exchange }} else {{ keep }}\n \
             k(&mut f, &mut g)\n {rest}"
        ),
        format!("{two} lock f as mut a, g as mut b {{ swap(&mut a, &mut b) }}\n {rest}"),
        format!("{two} h := () => {{ swap(&mut f, &mut g) }}\n h()\n {rest}"),
        format!("{two} l := &mut f\n swap(l, &mut g)\n {rest}"),
        format!("{two} for i in 0..3 {{ if i == 1 {{ swap(&mut f, &mut g) }} }}\n {rest}"),
        format!("{two} t := thread::spawn {{ swap(&mut f, &mut g) }}\n t->join()\n {rest}"),
        "mut f := thread::spawn fill()\n h := replace(&mut f, thread::spawn { })\n f->join()\n \
         lock c as mut v { v.push(2) }\n h->join()"
            .to_string(),
        // the callee joins one future and returns the other one
        "h := first(thread::spawn fill(), thread::spawn { })\n lock c as mut v { v.push(2) }\n h->join()".to_string(),
        // each round stores another context into the same variable
        "mut p := thread::spawn { }\n for i in 0..3 {\n o := p\n \
         p = if i == 1 { thread::spawn fill() } else { thread::spawn { } }\n o->join() }\n \
         lock c as mut v { v.push(2) }\n p->join()"
            .to_string(),
        format!("{arrays} swap(&mut a, &mut b)\n {each}"),
        format!("{arrays} mut g := thread::spawn {{ }}\n for &mut x in a {{ swap(x, &mut g) }}\n {each}\n g->join()"),
        format!("{arrays} l := &mut a\n p := l.pop()?!\n {each}\n p->join()"),
        // taken out of an array in an array, which is empty afterwards
        format!("{nested} p := a[0].pop()?!\n {empty}\n p->join()"),
        format!("{nested} o := a[0].pop()\n {empty}\n match o {{ some(x) => x->join(), none => {{ }} }}"),
        format!("{nested} mut d := new [Future[u0]]\n while some(x) = a[0].pop() {{ d.push(x) }}\n {empty}\n \
                 for x in d {{ x->join() }}"),
        format!("{nested} i := a.len - 1\n p := a[i][i].pop()?!\n {empty}\n p->join()")
            .replace("new [new [thread::spawn fill()]]", "new [new [new [thread::spawn fill()]]]")
            .replace("for x in b { x->join() }", "for d in b { for x in d { x->join() } }"),
    ] {
        assert_eq!(erased_after(&body), (false, false), "{body}");
    }
}

/// An overwritten variable holds the new future: the task of the old one runs until that is joined, wherever it went.
#[test]
fn a_join_of_an_overwritten_variable_does_not_end_the_context_of_its_old_future() {
    let two = "mut f := thread::spawn fill()\n mut g := thread::spawn { }\n";
    let after = "lock c as mut v { v.push(2) }";
    let arrays = "mut a := new [thread::spawn fill()]\n mut b := new [Future[u0]]\n";
    let each = |fs: &str| format!("for x in {fs} {{ x->join() }}");
    for body in [
        format!("{two} f, g = g, f\n f->join()\n {after}\n g->join()"),
        format!("{two} old := f\n f = g\n f->join()\n {after}\n old->join()"),
        format!("{arrays} a, b = b, a\n {}\n {after}\n {}", each("a"), each("b")),
        format!(
            "mut a := new [thread::spawn fill()]\n b := a\n a = new [thread::spawn {{ }}]\n {}\n {after}\n {}",
            each("a"),
            each("b")
        ),
        format!("mut o := some(thread::spawn fill())\n old := o?!\n o = some(thread::spawn {{ }})\n \
                 match o {{ some(x) => x->join(), none => {{ }} }}\n {after}\n old->join()"),
    ] {
        assert_eq!(erased_after(&body), (false, false), "{body}");
    }
    let body = format!("{two} f, g = g, f\n g->join()\n {after}\n f->join()");
    assert_eq!(erased_after(&body), (true, true), "{body}");
}

/// Moves of whole futures, arrays of them and shared links leave no doubt which context a join ends.
#[test]
fn joins_of_futures_that_only_move_end_their_contexts() {
    let after = "lock c as mut v { v.push(2) }";
    for body in [
        "mut f := thread::spawn fill()\n f->join()\n f = thread::spawn { }\n f->join()",
        "f := thread::spawn fill()\n g := f\n a := [g]\n for x in a { x->join() }",
        "f := thread::spawn fill()\n g := thread::spawn { }\n mut a := new [Future[u0]]\n \
         h := if either() { a.push(f)\n g } else { a.push(g)\n f }\n h->join()\n for x in a { x->join() }",
        "a := new [thread::spawn fill()]\n n := count(&a)\n for x in a { x->join() }",
        "mut a := new [thread::spawn fill()]\n mut b := new [Future[u0]]\n b.push(a.pop()?!)\n \
         for x in a { x->join() }\n for x in b { x->join() }",
        "a := new [new [thread::spawn fill()]]\n for b in a { for x in b { x->join() } }",
        "mut a := new [new [thread::spawn fill()]]\n x := a[0].pop()?!\n x->join()\n \
         for b in a { for y in b { y->join() } }",
    ] {
        assert_eq!(erased_after(&format!("{body}\n {after}")), (true, true), "{body}");
    }
}

#[test]
fn blocks_held_around_a_call_that_starts_contexts_overlap_with_them() {
    let o = run("sync [i64] c = new [i64]
sync [i64] d = new [i64]
                 u0 work() { p := thread::spawn { lock c as mut v { v.push(1) }
 lock d as mut v { v.push(1) } }
                  Future::join(p) }
                 u8 main() { lock c as v { }
 lock d as mut w { assume unlocked
 work() }
 0 }");
    // the context waits for `d` (held by `main` around the call), never for `c`
    assert_eq!(erased(&o, "work::task#1"), [true, false]);
}

#[test]
fn one_word_globals_with_single_access_blocks_become_atomic() {
    let src = |block: &str| {
        format!(
            "sync i64 hits = 0
u0 work() {{ {block} }}
             u8 main() {{ p := thread::spawn {{ work() }}
 work()
 Future::join(p)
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
            "sync i64 hits = 0
u0 work(i64 t) {{ {block} }}
             u8 main() {{ p := thread::spawn {{ work(2) }}
 work(3)
 Future::join(p)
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
    let o = run("u8 main() { sync i64 a = 1\n sync i64 b = 2\n lock a as mut x { lock b as mut y { y += x } }\n 0 }");
    assert!(o.verdicts("main", RtKind::DeadlockCheck).iter().any(|v| matches!(v, Verdict::Refuted(_))));
    // two `sync` locals are ordered by address only (D142)
    assert!(o.errors().iter().any(|e| e.contains("`b` is locked while another lock is held")));
    let src = "u8 main() { sync i64 a = 1\n p := thread::spawn { 2 }\n lock a as mut x { x += Future::join(p) }\n 0 }";
    let o = run(src);
    assert!(o.errors().iter().any(|e| e.contains("waiting for a task while holding a lock")));
    let d = &o.hbc.diags[0];
    let labels = d.labels_by_line(src);
    assert!(labels.contains(&"3: this `lock` block holds a lock until its end".into()));
    assert!(labels.contains(&"3: waiting for a task here".into()), "{labels:?}");
    assert!(d.hints()[0].starts_with("join or cancel futures after the `lock` block"), "{:?}", d.hints());
}

#[test]
fn view_conflicts_name_the_context_start() {
    let src = "@copy struct Acc(i64 total)\nu8 main() { mut acc := Acc(1)\n \
               p := thread::spawn { &Acc l = &acc\n l.total * 2 }\n \
               acc.total = 7\n i64 r = Future::join(p)\n 0 }";
    let d = &run(src).hbc.diags[0];
    assert_eq!(d.labels_by_line(src), vec!["3: the task spawned here reads `acc` by link"]);
    assert!(d.hints()[0].starts_with("join (or cancel) the future before this access"), "{:?}", d.hints());
}

#[test]
fn calls_under_locks_make_callee_waits_residual_or_errors() {
    // a function pointer read from memory that a cast reinterprets can be anything: the waits of the functions of
    // its type stay checked
    let src = "extern \"C\" { #mut u8 malloc(usize n) }\n@copy struct Cb(fn u0 () f)\n\
               u0 any() { p := unsafe malloc(8) as #mut Cb\n g := unsafe (*p).f\n g() }\n\
               sync i64 t = 0\nu0 add() { lock t as mut v { v += 1 } }\n\
               u0 apply(fn u0 () f) { f() }\nu8 main() { sync i64 o = 0\n lock o as mut v { apply(add) }\n add()\n 0 }";
    let o = run(src);
    assert!(o.reasons("add", RtKind::DeadlockCheck).contains(&ReasonKind::LockOrder));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    // otherwise the call through the pointer calls `add` (its target set, D155): a definite wait under the lock
    let o = run("sync i64 t = 0\nu0 add() { lock t as mut v { v += 1 } }\nu0 apply(fn u0 () f) { f() }\n\
                 u8 main() { sync i64 o = 0\n lock o as mut v { apply(add) }\n add()\n 0 }");
    assert!(o.errors().iter().any(|e| e.contains("potential deadlock: `apply` may lock `t`")), "{:?}", o.errors());
    // a direct call of a function that waits is an error
    let o = run("sync i64 t = 0\nu0 add() { lock t as mut v { v += 1 } }\n\
                 u8 main() { sync i64 o = 0\n lock o as mut v { add() }\n 0 }");
    assert!(o.errors().iter().any(|e| e.contains("potential deadlock: `add` may lock `t`")));
}

/// Q43 of D104, D142: a function that may lock out of order on some path, or through a call, must not be called
/// inside a `lock` block; the error shows the chain of calls to the lock. `assume unlocked` before it is the escape.
#[test]
fn calls_of_functions_that_may_wait_inside_locks_are_errors() {
    let src = |assume: &str| {
        format!(
            "sync i64 t = 0\nu0 maybe(u1 b) {{ if b {{ {assume}\n lock t as mut v {{ v += 1 }} }} }}\n\
             u0 outer(u1 b) {{ maybe(b) }}\n\
             u8 main() {{ sync i64 o = 0\n lock o as mut v {{ outer(false) }}\n 0 }}"
        )
    };
    let text = src("");
    let o = run(&text);
    let [d] = o.hbc.diags.as_slice() else { panic!("one error expected: {:?}", o.errors()) };
    assert!(d.msg.starts_with("potential deadlock: `outer` may lock `t`"), "{}", d.msg);
    let labels = d.labels_by_line(&text);
    assert_eq!(labels, vec![
        "6: this `lock` block holds a lock on `sync` storage that is not a shared global until its end",
        "6: `outer` is called here",
        "4: `outer` calls `maybe` here, which may lock `t`",
        "3: `maybe` locks `t` here",
    ]);
    assert!(d.hints().iter().any(|h| h.contains("`assume unlocked`")), "{:?}", d.hints());
    let o = run(&src("assume unlocked"));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    // the test of the assumption stays, the check of the wait is proven
    assert!(matches!(o.verdicts("maybe", RtKind::DeadlockCheck)[..], [Verdict::Residual(_), Verdict::Proven]));
}

#[test]
fn isolation_of_values_without_links_is_proven() {
    let o = run("struct P(i32 x, *i32 y)\nu8 main() { v := P(1, new 2)\n p := thread::spawn { w := v\n w.x }\n \
                 i32 r = Future::join(p)\n 0 }");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // a link of the starting function still points into the moved object: the check stays, naming the holder
    let o = run("@copy struct N(i32 x)\nu8 main() { n := new N(1)\n &N l = &*n\n i32 a = l.x\n \
                 p := thread::spawn { m := n\n m.x }\n i32 r = Future::join(p)\n 0 }");
    assert!(o.all_proven("main", RtKind::IsolationCheck), "`l` is not used again: it ends at its last use");
    let o = run("@copy struct N(i32 x)\nu8 main() { n := new N(1)\n &N l = &*n\n \
                 p := thread::spawn { m := n\n m.x }\n i32 r = Future::join(p) + l.x\n 0 }");
    assert_eq!(o.reasons("main", RtKind::IsolationCheck), vec![ReasonKind::PathJoin], "`l` is used afterwards");
    // the link ends before the context starts: no link of the program points into the moved object
    let o = run("@copy struct N(i32 x)\nu8 main() { n := new N(1)\n { &N l = &*n\n i32 a = l.x }\n \
                 p := thread::spawn { m := n\n m.x }\n i32 r = Future::join(p)\n 0 }");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // an owner parameter whose object a caller still links into: the region is not closed on entry
    let o = run("use std.io\n@copy struct N(i32 x)\n\
                 i32 start(*mut N n) { p := thread::spawn { m := n\n m.x }\n Future::join(p) }\n\
                 u8 main() { n := new N(1)\n &N l = &*n\n i32 r = start(n)\n io::println(f\"{l.x}\")\n 0 }");
    assert!(o.reasons("start", RtKind::IsolationCheck).contains(&ReasonKind::HeapTarget));
}

/// D149: the view of a context is bookkeeping for the access checks that may run while it is held; accesses after
/// the join do not read it.
#[test]
fn context_views_without_observers_are_erased() {
    let owner = "@affine struct Point(u32 x, u32 y)\nu8 main() { mut p := Point(23, 56)\n future := thread::spawn { p.x += 1 }\n \
                 future->join()\n p.x += 1\n 0 }";
    let o = run(owner);
    assert!(o.all_proven("main", RtKind::ViewRegistration));
    assert!(o.all_proven("main", RtKind::AccessCheck));
    // a write through a link that may point to `p` while the task runs is checked against the view
    let o = run("@affine struct Point(u32 x, u32 y)\nu0 f(u1 b) { mut p := Point(23, 56)\n mut q := Point(1, 2)\n \
                 &mut Point l = if b { &mut p } else { &mut q }\n future := thread::spawn { p.x += 1 }\n \
                 l.y += 1\n future->join() }\nu8 main() { f(true)\n 0 }");
    assert!(o.verdicts("f", RtKind::ViewRegistration).iter().all(|v| matches!(v, Verdict::Residual(_))));
    assert!(o.verdicts("f", RtKind::AccessCheck).iter().any(|v| matches!(v, Verdict::Residual(_))));
}

/// D149: the links a context is given end where its future is joined, also by a function it is passed to or by a
/// consuming loop over an array of futures: destroying the linked locals afterwards needs no lifetime check.
#[test]
fn links_given_to_contexts_end_at_the_join() {
    let point = "@affine struct Point(u32 x, u32 y)\n";
    let joined = [
        "u8 main() { mut p := Point(23, 56)\n future := thread::spawn { p.x += 1 }\n future->join()\n p.x += 1\n 0 }",
        "u0 finish(Future[u0] p) { p->join() }\n\
         u8 main() { mut p := Point(23, 56)\n finish(thread::spawn { p.x += 1 })\n p.x += 1\n 0 }",
        "u8 main() { mut p := Point(1, 2)\n mut q := Point(3, 4)\n ps := [thread::spawn { p.x += 1 }, thread::spawn { q.x += 1 }]\n \
         for pr in ps { pr->join() }\n 0 }",
        "u8 main() { mut p := Point(1, 2)\n mut ws := new [Future[u0]]\n ws.push(thread::spawn { p.x += 1 })\n \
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
                          {{ mut p := Point(1, 2)\n pr := thread::spawn {{ &p }}\n keep = pr->join() }}\n \
                          u32 x = keep.x\n 0 }}"));
    assert!(o.errors().iter().any(|e| e.contains("`keep` may still link into it")), "{:?}", o.errors());
}

#[test]
fn context_views_and_definite_conflicts() {
    let o = run("@copy struct A(i32 t)\nu8 main() { mut a := A(1)\n p := thread::spawn { &A l = &a\n l.t }\n i32 b = a.t\n \
                 i32 r = Future::join(p)\n a.t = 2\n 0 }");
    assert!(o.all_proven("main", RtKind::ViewRegistration), "a read does not conflict with a shared view");
    assert!(o.errors().is_empty(), "reads and accesses after the join are fine: {:?}", o.errors());
    let o = run("@copy struct A(i32 t)\nu8 main() { mut a := A(1)\n \
                 p := thread::spawn { &mut A l = &mut a\n l.t = 3 }\n i32 b = a.t\n \
                 Future::join(p)\n 0 }");
    assert!(o.errors().iter().any(|e| e.contains("`a` cannot be read here: a running task uses it")));
}

/// Every context thread runs the initializers of the `@tls` globals when it starts: their blocks may overlap with
/// the blocks of the thread that starts the context.
#[test]
fn blocks_in_initializers_of_thread_locals_overlap_with_the_surroundings_of_contexts() {
    let o = run_locked("sync i64 c = 0
i64 seed() { lock c as mut v { v += 1 }
 0 }
@tls mut i64 t = seed()
u8 main() { p := thread::spawn { 1 }
 lock c as mut v { v += 1 }
 i32 r = Future::join(p)
 0 }");
    assert_eq!(erased(&o, "main"), [false]);
    assert_eq!(erased(&o, "seed"), [false]);
    assert!(o.errors().is_empty(), "{:?}", o.errors());
}

/// `main` with `body` in it, where every thread runs `at_start` (the initializer of a `@tls` global) and `at_end` (the
/// destructor of its value), which lock `starts` and `ends`: whether these two blocks acquire nothing.
fn erased_around_tasks(body: &str) -> (bool, bool) {
    let o = run(&format!(
        "sync [i64] starts = new [i64]
sync [i64] ends = new [i64]
struct K(i64 v)
i64 at_start() {{ lock starts as mut v {{ v.push(1) }}
 1 }}
u0 at_end() {{ lock ends as mut v {{ v.push(1) }} }}
impl K {{ @implicit pub u0 drop(Self self) {{ at_end() }} }}
@tls K mine = K(at_start())
u0 nested() {{ f := thread::spawn {{ }}
 f->join() }}
struct Starts(i64 v)
impl Starts {{ @implicit pub u0 drop(Self self) {{ nested() }} }}
u8 main() {{ {body}
 0 }}"
    ));
    assert!(o.errors().is_empty(), "{body}: {:?}", o.errors());
    (erased(&o, "at_start")[0], erased(&o, "at_end")[0])
}

/// The thread of every task runs the initializers of the `@tls` globals and the destructors of their values: beside other
/// tasks and beside the code that started it.
#[test]
fn locks_around_a_task_contend_with_everything_beside_it() {
    for body in [
        "f := thread::spawn { }\n g := thread::spawn { }\n f->join()\n g->join()",
        "f := thread::spawn { }\n at_end()\n discard at_start()\n f->join()",
        "f := thread::spawn { }\n nested()\n f->join()",
        "f := thread::spawn { }\n { s := Starts(1)\n discard s.v }\n f->join()",
        "p := thread::Pool(2)\n f := p.spawn { }\n g := p.spawn { }\n f->join()\n g->join()",
        "mut fs := new [Future[u0]]\n for _ in 0..2 { fs.push(thread::spawn { }) }\n for f in fs { f->join() }",
    ] {
        assert_eq!(erased_around_tasks(body), (false, false), "{body}");
    }
    for body in [
        "",
        "f := thread::spawn { }\n f->join()\n g := thread::spawn { }\n g->join()\n at_end()",
        // the inner task runs both between the start and the end of the outer one
        "f := thread::spawn nested()\n f->join()",
    ] {
        assert_eq!(erased_around_tasks(body), (true, true), "{body}");
    }
}

/// A destructor of a `@tls` global that starts a task runs beside that task, whose thread runs the destructor as well.
#[test]
fn a_destructor_of_a_tls_global_that_starts_a_task_contends_with_itself() {
    let o = run("sync [i64] ends = new [i64]
struct K(i64 v)
impl K { @implicit pub u0 drop(Self self) { f := thread::spawn { }
 lock ends as mut v { v.push(1) }
 f->join() } }
@tls K mine = K(1)
u8 main() { 0 }");
    // (such a destructor would never end: the program may be rejected for that)
    assert!(o.errors().iter().all(|e| e.contains("spawns a thread")), "{:?}", o.errors());
    assert_eq!(erased(&o, "K::drop"), [false]);
}

/// The destructor of a `@tls` global runs on the thread of a serial executor's task, which must not wait there: the
/// join is checked at run time. In a program without a serial executor it is proven.
#[test]
fn joins_in_destructors_of_tls_globals_are_checked_on_serial_executors() {
    let drop_verdicts = |start: &str| {
        let o = run(&format!(
            "struct K(i64 v)
impl K {{ @implicit pub u0 drop(Self self) {{ if self.v == 2 {{ f := thread::spawn {{ }}
 f->join() }} }} }}
@tls mut K mine = K(1)
u8 main() {{ {start}
 f->join()
 0 }}"
        ));
        // (a task has nothing else to wait for here than one the destructor starts, which is an error of its own)
        assert!(o.errors().iter().all(|e| e.contains("spawns a thread")), "{start}: {:?}", o.errors());
        o.verdicts("drop", RtKind::DeadlockCheck)
    };
    let serial = drop_verdicts("s := thread::Serial()\n f := s.spawn { mine.v = 2 }");
    assert!(matches!(serial[..], [Verdict::Residual(_)]), "{serial:?}");
    let parallel = drop_verdicts("f := thread::spawn { mine.v = 2 }");
    assert!(matches!(parallel[..], [Verdict::Proven]), "{parallel:?}");
}
