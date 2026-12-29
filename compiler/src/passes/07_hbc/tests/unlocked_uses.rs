//! `sync` storage is used only under its lock (`concurrency::unlocked_uses`), a check of the compiler itself. The type checker
//! rejects the programs that would break the rule, so the tests take the locks out of the MIR of correct ones.

use super::*;
use crate::datastructures::ir::mir::{InnerMode, LockMode, RtOpKind};
use crate::passes::hbc::concurrency::unlocked_uses;

const TYPES: &str = "struct K(i64 v)\nstruct S(*mut K o, i64 n)\ni64 read(&i64 x) { *x }\n";

/// The messages of the check for the program `src`, after `change` was applied to its statements.
fn unlocked(src: &str, change: impl Fn(&mut StatementKind)) -> Vec<String> {
    let (program, typed, mut mir) = build_mir(&format!("{TYPES}{src}"), true);
    let statements = mir.bodies.values_mut().flat_map(|b| &mut b.blocks).flat_map(|b| &mut b.statements);
    statements.for_each(|st| change(&mut st.kind));
    let diags = unlocked_uses::check(&TyCx::new(&program, &typed), &mir.bodies);
    diags.into_iter().map(|d| d.msg).collect()
}

/// Removes the acquisition of locks.
fn without_locks(st: &mut StatementKind) {
    if matches!(st, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. })) {
        *st = StatementKind::Nop;
    }
}

#[test]
fn every_use_needs_the_lock() {
    let programs = [
        ("sync i64 s = 0\nu8 main() { lock s as mut v { v += 1 }\n 0 }", "`s`"),
        ("u8 main() { sync i64 s = 0\n lock s as mut v { v += 1 }\n 0 }", "`s`"),
        ("sync S s = S(new K(1), 2)\nu8 main() { lock s as v { x := v.o.v }\n 0 }", "`s`"),
        ("sync S s = S(new K(1), 2)\nu8 main() { lock s as v { x := read(&v.o.v) }\n 0 }", "`s`"),
        ("sync [i64] s = [1]\nu8 main() { lock s as v { for x in v { y := x } }\n 0 }", "`s`"),
        ("sync [i64] s = [1]\nu8 main() { lock s as mut v { v.push(2) }\n 0 }", "`s`"),
        ("sync ?i64 s = some(1)\nu8 main() { lock s as v { if v == none { return 1 } }\n 0 }", "`s`"),
        ("u8 main() { *mut sync K o = new K(1)\n lock *o as mut v { v.v = 2 }\n 0 }", "`*o`"),
        ("u0 f(&mut sync K l) { lock l as mut v { v.v = 2 } }\nu8 main() { sync K k = K(1)\n f(&mut k)\n 0 }", "`*l`"),
        ("sync i64 s = 0\nu8 main() { f := thread::spawn { lock s as v { x := v } }\n f->join()\n 0 }", "`s`"),
    ];
    for (src, root) in programs {
        assert!(unlocked(src, |_| {}).is_empty(), "{src}: {:?}", unlocked(src, |_| {}));
        let expected = format!("internal error: {root} is used without its lock");
        assert_eq!(unlocked(src, without_locks), [expected], "{src}");
    }
}

/// Turns every lock for writing into one for reading.
fn only_reading(st: &mut StatementKind) {
    let StatementKind::Rt(op) = st else { return };
    match &mut op.kind {
        RtOpKind::AcquireLocks { targets } => {
            targets.iter_mut().filter(|(_, m)| *m == LockMode::Write).for_each(|(_, m)| *m = LockMode::Read)
        }
        RtOpKind::InnerLock { targets, .. } => targets.iter_mut().for_each(|t| t.mode = InnerMode::Read),
        _ => {}
    }
}

/// A write needs a lock for writing; in a root with inner locks, the closest lock decides.
#[test]
fn writes_need_a_lock_for_writing() {
    let inner = "struct W([i64] xs, i64 n)\nsync W w = W([1, 2], 0)\n";
    let programs = [
        ("sync i64 s = 0\nu8 main() { lock s as mut v { v += 1 }\n 0 }", "`s`"),
        ("sync [i64] s = [1]\nu8 main() { lock s as mut v { v.push(2) }\n 0 }", "`s`"),
        ("sync S s = S(new K(1), 2)\nu8 main() { lock s as mut v { v.o = new K(2) }\n 0 }", "`s`"),
        ("sync S s = S(new K(1), 2)\nu8 main() { lock s as mut v { l := &mut *v.o\n l.v = 3 }\n 0 }", "`s`"),
        ("u0 f(&mut sync K l) { lock l as mut v { v.v = 2 } }\nu8 main() { sync K k = K(1)\n f(&mut k)\n 0 }", "`*l`"),
        (&format!("{inner}u8 main() {{ lock w as frame r {{ lock r.xs as mut ys {{ ys[0] = 5 }} }}\n 0 }}"), "`r.xs`"),
        (&format!("{inner}u8 main() {{ lock w as frame r {{ lock r.xs as frame ys {{ lock ys[1] as mut y {{ y = 5 }} }} }}\n 0 }}"), "`ys[..]`"),
    ];
    for (src, locked) in programs {
        assert_eq!(unlocked(src, |_| {}), Vec::<String>::new(), "{src}");
        let expected = format!("internal error: {locked} is written, but only locked for reading");
        assert_eq!(unlocked(src, only_reading), [expected], "{src}");
    }
    let reads = "sync S s = S(new K(1), 2)\nu8 main() { lock s as v { x := v.o.v + read(&v.n) }\n 0 }";
    assert_eq!(unlocked(reads, only_reading), Vec::<String>::new());
}

/// The lock must be held on every path to the use, and still be held there.
#[test]
fn locks_released_too_early_do_not_count() {
    let src = "sync i64 a = 0\nsync i64 b = 0\nu8 main() { lock a as mut x { lock b as mut y { y += 1 }\n x += 1 }\n 0 }";
    assert!(unlocked(src, |_| {}).is_empty());
    // the inner block releases the outer lock as well
    let (program, typed, mut mir) = build_mir(src, true);
    let main = mir.bodies.get_mut(&typed.main.expect("main")).expect("its body");
    let mut releases: Vec<&mut StatementKind> = main.blocks.iter_mut().flat_map(|b| &mut b.statements).map(|s| &mut s.kind)
        .filter(|k| matches!(k, StatementKind::ReleaseLocks { .. })).collect();
    let later = releases.last().map(|k| (**k).clone()).expect("a release");
    *releases[0] = later;
    let diags = unlocked_uses::check(&TyCx::new(&program, &typed), &mir.bodies);
    assert_eq!(diags.len(), 1, "{diags:?}");
}

/// Setting a `sync` local up, ending it and lending it are no uses that need the lock.
#[test]
fn whole_storage_is_set_up_and_lent_without_a_lock() {
    for src in [
        "u8 main() { for i in 0..3 { sync S s = S(new K(1), 2)\n l := &s\n lock l as v { x := v.n } }\n 0 }",
        "u8 main() { sync [i64] s = new [i64]\n if true { return 1 }\n l := &mut s\n lock l as mut v { v.push(1) }\n 0 }",
        "u8 main() { sync ?*mut K s = if true { some(new K(1)) } else { none }\n lock s as mut v { v = none }\n 0 }",
    ] {
        assert_eq!(unlocked(src, |_| {}), Vec::<String>::new(), "{src}");
    }
}

/// A shared object is destroyed with its owner as a whole, which needs no lock, also if the owner is moved on some paths
/// only.
#[test]
fn an_owner_that_is_moved_on_some_paths_is_destroyed_without_a_lock() {
    let types = "struct P(*mut sync S a, i64 k)\nu0 look(&mut sync S l) { lock l as v { x := v.n } }\nu0 take(*mut sync S o) { }\n";
    for main in [
        "*mut sync S o = new S(new K(1), 2)\n look(&mut *o)\n if go { take(o) }",
        "*mut sync S o = new S(new K(1), 2)\n lock *o as mut v { v.n = 3 }\n if go { take(o) }",
        "*mut sync S o = new S(new K(1), 2)\n p := P(o, 2)\n look(&mut *p.a)\n if go { take(p.a) }",
        "*mut sync S o = new S(new K(1), 2)\n mut p := o\n look(&mut *p)\n if go { take(p) }\n p = new S(new K(3), 4)",
    ] {
        let src = format!("{types}u0 f(u1 go) {{ {main} }}\nu8 main() {{ f(true)\n 0 }}");
        assert_eq!(unlocked(&src, |_| {}), Vec::<String>::new(), "{src}");
    }
}

/// Reading the object on the path where its owner was not moved needs the lock as anywhere else.
#[test]
fn an_owner_that_is_moved_on_some_paths_is_read_under_the_lock() {
    let src = "u0 take(*mut sync S o) { }
u0 f(u1 go) { *mut sync S o = new S(new K(1), 2)\n if go { take(o) } else { lock *o as v { x := v.n } } }
u8 main() { f(true)\n 0 }";
    assert_eq!(unlocked(src, |_| {}), Vec::<String>::new());
    assert_eq!(unlocked(src, without_locks), ["internal error: `*o` is used without its lock"]);
}
