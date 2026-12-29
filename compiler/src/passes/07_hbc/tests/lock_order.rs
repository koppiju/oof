//! The lock order (D142): inferred levels of `sync` globals, cycles of nestings, and the lock-order checks `D` of
//! nested `lock` blocks.

use super::*;
use crate::datastructures::ir::mir::{LockMode, RtOpKind};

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

/// The locks inside roots that `f` takes, in their order: the mode of the root, then marks (`write`) and targets.
fn locks_taken(o: &Out, f: &str) -> Vec<String> {
    let ops = o.mir.bodies[&o.def(f)].blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Rt(op) => Some(&op.kind),
        _ => None,
    });
    ops.filter_map(|op| match op {
        RtOpKind::AcquireLocks { targets } => {
            Some(format!("root {:?}", targets.iter().map(|(_, m)| *m).collect::<Vec<LockMode>>()))
        }
        RtOpKind::InnerMark { depth, write, .. } => Some(format!("mark @{depth} write={write}")),
        RtOpKind::InnerLock { targets, .. } => {
            let targets: Vec<String> = targets.iter().map(|t| format!("@{} {:?}", t.depth, t.mode)).collect();
            Some(format!("lock {}", targets.join(", ")))
        }
        _ => None,
    })
    .collect()
}

const TREE: &str = "struct Leaf(u64 n, u64 m)\nstruct Node(Leaf f, Leaf g)\nstruct Tree(Node a, [Node] v)\n";

/// D142: a place is locked in the strongest mode that the blocks inside of it need, from the start. Raising it later would let
/// two tasks that both hold it wait for each other. The marks on the way to a target are taken from the outside inwards; an
/// element of a growable array is two levels below it, because the array owns its elements.
#[test]
fn outer_blocks_take_the_mode_that_inner_blocks_need() {
    let write = format!(
        "use std.thread\n{TREE}u0 f(&mut sync Tree w) {{ lock *w as frame r {{ lock r.v as frame v {{ if v.len > 0 {{ lock v[0] as frame e {{ lock e.g as frame g {{ \
         lock g.n as mut n {{ n += 1 }} }} }} }} }} }} }}\n\
         u8 main() {{ sync Tree t = Tree(Node(Leaf(0, 0), Leaf(0, 0)), [])\n p := thread::spawn f(&mut t)\n f(&mut t)\n \
         p->join()\n 0 }}"
    );
    let o = run(&write);
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(
        locks_taken(&o, "f"),
        [
            "root [Frame]",
            "lock @1 Intention(true)",
            "mark @1 write=true",
            "lock @3 Intention(true)",
            "lock @4 Intention(true)",
            "lock @5 Write",
        ]
    );
}

/// D142: of a block on several elements only the one with the greatest index is locked further. The check is proven from what is
/// known about the indices, and stays where that isn't enough.
#[test]
fn elements_are_opened_in_the_order_of_their_indices() {
    let program = |inner: &str| {
        format!(
            "{TREE}u0 f(&mut sync Tree w, usize i, usize j) {{ lock *w as frame r {{ lock r.v as frame v {{ if i < v.len && j < v.len {{ \
             {inner} }} }} }} }}\nu8 main() {{ 0 }}"
        )
    };
    let block = "lock v[i] as mut a, v[j] as frame b { a.f.n += 1\n lock b.g as mut g { g.n += 1 } }";
    let o = run(&program(&format!("if i < j {{ {block} }}")));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("f", RtKind::DeadlockCheck));
    for unknown in [block.to_string(), format!("if i <= j {{ {block} }}"), format!("if j < i {{ {block} }}")] {
        let o = run(&program(&unknown));
        assert!(o.errors().is_empty(), "{unknown}: {:?}", o.errors());
        assert!(!o.all_proven("f", RtKind::DeadlockCheck), "{unknown}");
    }
}
