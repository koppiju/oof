//! The lock order (D142): inferred levels of `smu` globals, cycles of nestings, and the lock-order checks `D` of
//! nested `lock` blocks.

use super::*;

/// The messages of the errors hybrid borrow checking reported.
fn errors(o: &Out) -> Vec<String> {
    o.hbc.diags.iter().map(|d| d.msg.clone()).collect()
}

/// The `smu` globals of the program by increasing level.
fn by_level(o: &Out) -> Vec<String> {
    let order = &o.mir.bodies.values().next().expect("a body").locks.order;
    let mut globals: Vec<(u32, String)> =
        order.levels.iter().map(|(g, level)| (*level, o.program.def(*g).name.clone())).collect();
    globals.sort();
    globals.into_iter().map(|(_, name)| name).collect()
}

#[test]
fn nestings_in_one_order_are_proven() {
    // `b` is declared first, but locked inside `a`: the nesting decides
    let o = run("smu i64 b = 0\nsmu i64 a = 1\nsmu i64 c = 2\n\
                 u0 add() { lock a as x { lock b as mut y { y += x } } }\n\
                 u0 add_twice() { lock a as x { add_b(x) } }\nu0 add_b(i64 n) { lock b as mut y { y += n } }\n\
                 u8 main() { p := context { add() }\n add_twice()\n Promise::join(p)\n 0 }");
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    assert_eq!(by_level(&o), ["a", "b", "c"]);
    for f in ["add", "add_twice", "add_b", "main"] {
        assert!(o.all_proven(f, RtKind::DeadlockCheck), "{f}");
    }
}

#[test]
fn opposite_nestings_are_a_cycle() {
    let src = "smu i64 a = 1\nsmu i64 b = 2\n\
               u0 forward() { lock a as x {\n lock b as mut y { y += x } } }\n\
               u0 backward() { lock b as y {\n add_a(y) } }\nu0 add_a(i64 n) { lock a as mut x { x += n } }\n\
               u8 main() { p := context { forward() }\n backward()\n Promise::join(p)\n 0 }";
    let o = run(src);
    let [d] = o.hbc.diags.as_slice() else { panic!("one error expected: {:?}", errors(&o)) };
    assert_eq!(d.msg, "deadlock: `a` and `b` are locked in opposite orders");
    assert_eq!(
        d.labels_by_line(src),
        vec![
            "3: this `lock` block holds the lock of `a` until its end",
            "4: `b` is locked here, while `a` is held",
            "5: this `lock` block holds the lock of `b` until its end",
            "6: `add_a` is called here, while `b` is held",
            "7: `add_a` locks `a` here",
        ]
    );
    assert!(d.hints()[0].starts_with("nest the `lock` blocks of these globals in the same order"), "{:?}", d.hints());
}

#[test]
fn locking_a_held_global_again_is_a_cycle() {
    let o = run("smu i64 a = 1\nu0 inc() { lock a as mut x { x += 1 } }\nu8 main() { lock a as x { inc() }\n 0 }");
    assert_eq!(errors(&o), ["deadlock: `a` is locked while it is already held"]);
}

#[test]
fn unnamed_storage_comes_after_every_global() {
    // a global, then a `smu` local: in order
    let o = run("smu i64 g = 1\nu8 main() { smu i64 l = 0\n lock g as x { lock l as mut y { y += x } }\n 0 }");
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    // the other way round: a global while a local is held
    let o = run("smu i64 g = 1\nu8 main() { smu i64 l = 0\n lock l as x { lock g as mut y { y += x } }\n 0 }");
    assert_eq!(errors(&o), ["deadlock: `g` is locked while a lock that comes later in the lock order is held"]);
}

#[test]
fn locks_through_links_are_checked_at_run_time() {
    let o = run("smu i64 a = 1\nsmu i64 b = 2\n\
                 u0 move(&smu i64 from, &smu i64 to) { lock *from as mut f { lock *to as mut t { t += f } } }\n\
                 u8 main() { move(&a, &b)\n 0 }");
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    let reasons = o.reasons("move", RtKind::DeadlockCheck);
    assert_eq!(reasons, [ReasonKind::LockOrder]);
    // a global through a link may come before any held global: checked too
    let o = run("smu i64 a = 1\nsmu i64 b = 2\n\
                 u0 add(&smu i64 to) { lock b as x { lock *to as mut t { t += x } } }\nu8 main() { add(&a)\n 0 }");
    assert_eq!(o.reasons("add", RtKind::DeadlockCheck), [ReasonKind::LockOrder]);
    // unless every linked global comes after it
    let o = run("smu i64 a = 1\nsmu i64 b = 2\n\
                 u0 add(&smu i64 to) { lock a as x { lock *to as mut t { t += x } } }\nu8 main() { add(&b)\n 0 }");
    assert!(o.all_proven("add", RtKind::DeadlockCheck));
}

#[test]
fn callees_take_the_locks_of_their_callers_into_account() {
    // `add_b` is called while `a` is held, which comes before `b`: proven
    let o = run("smu i64 a = 1\nsmu i64 b = 2\nu0 add_b() { lock b as mut y { y += 1 } }\n\
                 u8 main() { lock a as x { add_b() }\n add_b()\n 0 }");
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    assert!(o.all_proven("add_b", RtKind::DeadlockCheck));
    // while a local is held: `b` comes before it
    let o = run("smu i64 b = 2\nu0 add_b() { lock b as mut y { y += 1 } }\n\
                 u8 main() { smu i64 l = 0\n lock l as x { add_b() }\n 0 }");
    assert_eq!(
        errors(&o),
        ["deadlock: `add_b` may lock `b`, but it is called while a lock that comes later in the lock \
                             order is held"]
    );
}

#[test]
fn erased_inner_locks_keep_the_order() {
    // `b` is only used by `main`: its lock is erased, the nesting stays proven
    let o = run("smu i64 a = 1\nsmu i64 b = 2\nu0 work() { lock a as mut x { x += 1 } }\n\
                 u8 main() { p := context { work() }\n lock a as x { lock b as mut y { y += x } }\n \
                 Promise::join(p)\n 0 }");
    assert!(errors(&o).is_empty(), "{:?}", errors(&o));
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    assert_eq!((o.hbc.table.locks.erased, o.hbc.table.locks.kept), (1, 2));
}
