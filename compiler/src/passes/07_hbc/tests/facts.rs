//! Facts from memory predicates (D104): an `assume` (or an `if`) on a predicate proves later checks of its kind until
//! an action that may invalidate it.

use super::*;

/// Nodes that can be linked from other nodes (stored links keep the lifetime checks of their destruction).
const PEER: &str = "struct Node(i32 v, ?&Node peer)\n\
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

/// A list whose nodes link back to their predecessors (stored links keep the lifetime checks of overwrites).
const LIST: &str = "struct Node(u32 value, ?*mut Node next, ?&mut Node prev)\n";

/// `append` walking to the last node and storing a new node into its `next` (the owner's example of D132),
/// with `before` run before the store, and a `main` calling it.
fn append(before: &str) -> String {
    format!(
        "{LIST}u0 append(&mut Node head, &mut ?*mut Node other, u32 value) {{ mut &mut Node curr = head\n \
         while some(next) = &mut curr.next {{ curr = next }}\n {before}\n curr.next = new Node(value, none, curr) }}\n\
         u0 fill(&mut ?*mut Node slot) {{ *slot = new Node(0, none, none) }}\n\
         u8 main() {{ mut h := Node(1, none, none)\n mut ?*mut Node o = none\n append(&mut h, &mut o, 2)\n \
         append(&mut h, &mut o, 3)\n 0 }}"
    )
}

/// D132: the loop ends when `curr.next` is `none` (for the `curr` of the last iteration), so overwriting it destroys
/// nothing: no lifetime check, and no bookkeeping that only the check would observe.
#[test]
fn an_optional_known_to_be_none_is_overwritten_without_a_check() {
    let o = run(&append(""));
    assert!(o.all_proven("append", RtKind::LifetimeCheck), "{:?}", o.verdicts("append", RtKind::LifetimeCheck));
    assert!(o.all_proven("append", RtKind::LinkCount), "{:?}", o.verdicts("append", RtKind::LinkCount));
    // the same with an explicit test
    let explicit = append("").replace(" curr.next = new", " if curr.next == none { curr.next = new");
    let o = run(&explicit.replace(") }\nu0 fill", ") } }\nu0 fill"));
    assert!(o.all_proven("append", RtKind::LifetimeCheck), "{:?}", o.verdicts("append", RtKind::LifetimeCheck));
}

/// D132: the fact ends when the optional may have been written: through another link (which may point to it), or by
/// a call, and it is about the place of the link it was shown for (`curr` moving back to the head ends it); an
/// assignment of `none` establishes it again.
#[test]
fn the_none_fact_ends_at_a_possible_write() {
    for before in ["*other = new Node(0, none, none)", "fill(&mut curr.next)", "fill(other)"] {
        let o = run(&append(before));
        assert!(!o.all_proven("append", RtKind::LifetimeCheck), "{before}");
    }
    // the new node links to the last node, which the store at the head may destroy (if the new node linked to the
    // head itself, no link into the nodes would exist anywhere, and the store would need no check for that reason)
    let moved_back = append("last := curr\n curr = head").replace("none, curr) }", "none, last) }");
    assert!(!run(&moved_back).all_proven("append", RtKind::LifetimeCheck), "curr = head");
    let o = run(&append("curr = head"));
    assert!(o.all_proven("append", RtKind::LifetimeCheck), "only links to `h` itself are stored in its nodes");
    let o = run(&append("fill(&mut curr.next)\n curr.next = none"));
    let verdicts = o.verdicts("append", RtKind::LifetimeCheck);
    assert_eq!(residual(&verdicts), 1, "only the overwrite with `none` is checked: {verdicts:?}");
}

/// D132 in nested loops whose joins see the facts conditional on `u1` locals set on both paths (`p == none` inside
/// loops, a flag set in both branches): the analysis terminates, and the walk still proves the store.
#[test]
fn none_facts_in_nested_loops_reach_a_fixpoint() {
    let src = format!(
        "{LIST}u0 walk(&mut Node head, u32 n) {{ mut i := 0u32\n while i < n {{ mut &mut Node curr = head\n \
         mut u1 last = false\n while !last {{ if curr.next == none {{ last = true }} else {{ last = false\n \
         if some(next) = &mut curr.next {{ curr = next }} }} }}\n \
         while some(next) = &mut curr.next {{ curr = next }}\n curr.next = new Node(i, none, curr)\n i += 1 }} }}\n\
         u8 main() {{ mut h := Node(1, none, none)\n walk(&mut h, 3)\n 0 }}"
    );
    let o = run(&src);
    assert!(o.all_proven("walk", RtKind::LifetimeCheck), "{:?}", o.verdicts("walk", RtKind::LifetimeCheck));
}

/// `unlinked` of a field asks only about what the field owns (D159), and its fact proves the check of overwriting
/// the field even while a link points into the object containing the field. (The test itself stays: the regions do
/// not tell the box from the node it owns, so the link `r` may point into the node as far as they know.)
#[test]
fn unlinked_of_a_field_ignores_links_into_its_object() {
    let src = format!(
        "{PEER}struct Box(?*mut Node item)\n\
         u8 main() {{ mut bx := new Box(some(new Node(1, none)))\n mut x := new Node(0, none)\n \
         link(&mut *x, &*bx.item?!)\n x.peer = none\n r := &*bx\n assume unlinked(bx.item)\n bx.item = none\n \
         discard r\n 0 }}"
    );
    let o = run(&src);
    let verdicts = o.verdicts("main", RtKind::LifetimeCheck);
    // only the test of the assumption stays: the overwrite of `bx.item` is proven by it
    assert_eq!(residual(&verdicts), 1, "{verdicts:?}");
}
