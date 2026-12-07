//! Facts from memory predicates (D104): an `assume` (or an `if`) on a predicate proves later checks of its kind until
//! an action that may invalidate it.

use super::*;

/// Nodes that can be linked from other nodes (stored links keep the lifetime checks of their destruction).
const PEER: &str = "@affine struct Node(i32 v, ?&Node peer)\n\
                    u0 link(&mut Node a, &Node b) { a.peer = some(b) }\n";

/// `main` creating two linked nodes and unlinking them, followed by `rest`; `b` is destroyed before `a`, so its
/// destruction is checked (`a` may still store a link to it, as far as the analysis knows).
fn peers(rest: &str) -> String {
    format!(
        "{PEER}u8 main() {{ mut a := new Node(1, none)\n {{ mut b := new Node(2, none)\n link(&mut *a, &*b)\n \
         a.peer = none\n {rest}\n }}\n 0 }}"
    )
}

#[test]
fn assumed_unlinked_proves_the_destruction_check() {
    let without = run(&peers(""));
    assert!(!without.all_proven("main", RtKind::LifetimeCheck), "the destruction of `b` is checked");
    let with = run(&peers("assume unlinked(b)"));
    let verdicts = with.verdicts("main", RtKind::LifetimeCheck);
    // the destruction checks of `a` and `b` are proven, the test of the assumption stays
    assert_eq!(verdicts.len(), 3, "{verdicts:?}");
    assert_eq!(residual(&verdicts), 1, "{verdicts:?}");
}

/// The number of residual verdicts.
fn residual(verdicts: &[Verdict]) -> usize {
    verdicts.iter().filter(|v| matches!(v, Verdict::Residual(_))).count()
}

#[test]
fn a_call_ends_the_fact() {
    let o = run(&peers("assume unlinked(b)\n link(&mut *a, &*b)\n a.peer = none"));
    let verdicts = o.verdicts("main", RtKind::LifetimeCheck);
    assert_eq!(residual(&verdicts), 2, "the destruction of `b` is checked again: {verdicts:?}");
}

#[test]
fn a_repeated_assumption_is_proven_with_a_warning() {
    let o = run(&peers("assume unlinked(b)\n assume unlinked(b)"));
    let warnings: Vec<&String> = o.hbc.diags.iter().map(|d| &d.msg).collect();
    assert_eq!(warnings, vec!["this `assume` always holds: `unlinked(b)`"]);
}

#[test]
fn a_test_in_an_if_proves_the_checks_of_its_branch() {
    let o = run(&format!("{PEER}u0 f(*mut Node n) {{ if unlinked(n) {{ discard n }} }}\nu8 main() {{ 0 }}"));
    let v = o.verdicts("f", RtKind::LifetimeCheck);
    assert!(v.contains(&Verdict::Proven), "the destruction in the branch is proven: {v:?}");
}

#[test]
fn assumed_unlocked_proves_the_deadlock_check_of_a_wait() {
    let src = |assume: &str| {
        format!(
            "smu i64 total = 0\nu0 add_one() {{ {assume}\n lock total as mut t {{ t += 1 }} }}\n\
             u0 apply(fn u0 () f) {{ f() }}\n\
             u8 main() {{ smu i64 other = 0\n lock other as mut o {{ apply(add_one) }}\n 0 }}"
        )
    };
    let without = run(&src(""));
    assert!(matches!(without.verdicts("add_one", RtKind::DeadlockCheck)[..], [Verdict::Residual(_)]));
    let with = run(&src("assume unlocked"));
    let v = with.verdicts("add_one", RtKind::DeadlockCheck);
    assert!(matches!(v[..], [Verdict::Residual(_), Verdict::Proven]), "the test stays, the wait is proven: {v:?}");
}

#[test]
fn a_proven_assumption_offers_its_removal() {
    let src = "u8 main() {\n    assume true\n    mut a := 1\n    assume a > 0 && true\n    0\n}\n";
    let o = run(src);
    let [whole, conjunct] = o.hbc.diags.as_slice() else { panic!("two warnings expected: {:?}", o.hbc.diags) };
    assert_eq!(whole.fixed(src), "u8 main() {\n    mut a := 1\n    assume a > 0 && true\n    0\n}\n");
    assert!(conjunct.fixes.is_empty(), "a conjunct is not removed with its statement");
    assert_eq!(conjunct.hints(), vec!["remove the condition from the `assume`"]);
}

#[test]
fn facts_depend_on_the_index_locals_of_their_places() {
    use crate::datastructures::ir::mir::{Local, Place, Projection};
    let element = Place::local(Local(1)).project(Projection::Index(Local(2)));
    assert!(element.uses_local(Local(1)) && element.uses_local(Local(2)), "writing the index changes the element");
    assert!(!element.uses_local(Local(3)));
}
