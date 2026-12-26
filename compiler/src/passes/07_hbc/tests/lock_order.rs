//! The lock order (D142): inferred levels of `sync` globals, cycles of nestings, and the lock-order checks `D` of
//! nested `lock` blocks.

use super::*;

/// The `sync` globals of the program by increasing level.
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
    let o = run("sync i64 b = 0\nsync i64 a = 1\nsync i64 c = 2\n\
                 u0 add() { lock a as x { lock b as mut y { y += x } } }\n\
                 u0 add_twice() { lock a as x { add_b(x) } }\nu0 add_b(i64 n) { lock b as mut y { y += n } }\n\
                 u8 main() { p := thread::spawn { add() }\n add_twice()\n Future::join(p)\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(by_level(&o), ["a", "b", "c"]);
    for f in ["add", "add_twice", "add_b", "main"] {
        assert!(o.all_proven(f, RtKind::DeadlockCheck), "{f}");
    }
}

#[test]
fn opposite_nestings_are_a_cycle() {
    let src = "sync i64 a = 1\nsync i64 b = 2\n\
               u0 forward() { lock a as x {\n lock b as mut y { y += x } } }\n\
               u0 backward() { lock b as y {\n add_a(y) } }\nu0 add_a(i64 n) { lock a as mut x { x += n } }\n\
               u8 main() { p := thread::spawn { forward() }\n backward()\n Future::join(p)\n 0 }";
    let o = run(src);
    let [d] = o.hbc.diags.as_slice() else { panic!("one error expected: {:?}", o.errors()) };
    assert_eq!(d.msg, "potential deadlock: `a` and `b` are locked in opposite orders");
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
    let o = run("sync i64 a = 1\nu0 inc() { lock a as mut x { x += 1 } }\nu8 main() { lock a as x { inc() }\n 0 }");
    assert_eq!(o.errors(), ["potential deadlock: `a` is locked while it is already held"]);
}

#[test]
fn unnamed_storage_comes_after_every_global() {
    // a global, then a `sync` local: in order
    let o = run("sync i64 g = 1\nu8 main() { sync i64 l = 0\n lock g as x { lock l as mut y { y += x } }\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    // the other way round: a global while a local is held
    let o = run("sync i64 g = 1\nu8 main() { sync i64 l = 0\n lock l as x { lock g as mut y { y += x } }\n 0 }");
    assert_eq!(o.errors(), ["potential deadlock: `g` is locked while a lock that comes later in the lock order is held"]);
}

#[test]
fn locks_through_links_are_checked_at_run_time() {
    let o = run("sync i64 a = 1\nsync i64 b = 2\n\
                 u0 move(&mut sync i64 from, &mut sync i64 to) { lock *from as mut f { lock *to as mut t { t += f } } }\n\
                 u8 main() { move(&mut a, &mut b)\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    let reasons = o.reasons("move", RtKind::DeadlockCheck);
    assert_eq!(reasons, [ReasonKind::LockOrder]);
    // a global through a link may come before any held global: checked too
    let o = run("sync i64 a = 1\nsync i64 b = 2\n\
                 u0 add(&mut sync i64 to) { lock b as x { lock *to as mut t { t += x } } }\nu8 main() { add(&mut a)\n 0 }");
    assert_eq!(o.reasons("add", RtKind::DeadlockCheck), [ReasonKind::LockOrder]);
    // unless every linked global comes after it
    let o = run("sync i64 a = 1\nsync i64 b = 2\n\
                 u0 add(&mut sync i64 to) { lock a as x { lock *to as mut t { t += x } } }\nu8 main() { add(&mut b)\n 0 }");
    assert!(o.all_proven("add", RtKind::DeadlockCheck));
}

/// A link lets a task lock the `@tls` variable of another one next to its own: both are ordered by address, so they cannot
/// be nested, by name, in a called function or through the link. Taken together they are in order.
#[test]
fn linked_thread_local_variables_are_ordered_by_address() {
    let program = |body: &str| {
        run(&format!(
            "@tls sync i64 mine = 0\nsync i64 g = 1\nu0 inc() {{ lock mine as mut m {{ m += 1 }} }}\n\
             u0 cross(&mut sync i64 o) {{ {body} }}\nu8 main() {{ l := &mut mine\n p := thread::spawn cross(l)\n \
             Future::join(p)\n 0 }}"
        ))
    };
    for (body, second) in [
        ("lock mine as mut m { lock *o as mut n { n += m } }", "`*o`"),
        ("lock *o as mut n { lock mine as mut m { m += n } }", "`mine`"),
    ] {
        assert_eq!(program(body).errors(), [format!("potential deadlock: {second} is locked while another lock is held")]);
    }
    assert_eq!(program("lock *o as mut n { inc() }").errors().len(), 1);
    let o = program("lock mine as mut m, *o as mut n { m += n }\n lock g as x { lock mine as mut m { m += x } }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("cross", RtKind::DeadlockCheck));
    assert_eq!(by_level(&o), ["g"]);
}

/// Without a link, only the own thread locks a `@tls` variable: it has a level like the other globals.
#[test]
fn unlinked_thread_local_variables_have_a_level() {
    let o = run("sync i64 g = 1\n@tls sync i64 mine = 0\n\
                 u8 main() { lock mine as m { lock g as mut x { x += m } }\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    assert_eq!(by_level(&o), ["mine", "g"]);
}

#[test]
fn callees_take_the_locks_of_their_callers_into_account() {
    // `add_b` is called while `a` is held, which comes before `b`: proven
    let o = run("sync i64 a = 1\nsync i64 b = 2\nu0 add_b() { lock b as mut y { y += 1 } }\n\
                 u8 main() { lock a as x { add_b() }\n add_b()\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("add_b", RtKind::DeadlockCheck));
    // while a local is held: `b` comes before it
    let o = run("sync i64 b = 2\nu0 add_b() { lock b as mut y { y += 1 } }\n\
                 u8 main() { sync i64 l = 0\n lock l as x { add_b() }\n 0 }");
    assert_eq!(
        o.errors(),
        ["potential deadlock: `add_b` may lock `b`, but it is called while a lock that comes later in the lock \
                             order is held"]
    );
}

#[test]
fn erased_inner_locks_keep_the_order() {
    // `b` is only used by `main`: its lock is erased, the nesting stays proven
    let o = run("sync i64 a = 1\nsync i64 b = 2\nu0 work() { lock a as mut x { x += 1 } }\n\
                 u8 main() { p := thread::spawn { work() }\n lock a as x { lock b as mut y { y += x } }\n \
                 Future::join(p)\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("main", RtKind::DeadlockCheck));
    assert_eq!((o.hbc.table.locks.erased, o.hbc.table.locks.kept), (1, 2));
}
