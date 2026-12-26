//! The lowering of the ownership checks as a descent (`ownership::descent`): which checks descend, what their
//! descent visits, and which bookkeeping and header fields stay.

use super::*;
use crate::datastructures::instrumentation::OwnershipRepr;
use crate::datastructures::layout::{DescentScope, HeaderLayout};
use crate::passes::hbc::Settings;

/// The type of the function `link` of the tests.
const LINK: &str = "fn u0 (&mut Node, *mut Node)";

/// An install through a link that no rule proves, in a function whose callers are not known.
fn link_program() -> String {
    let main = exposing_main("link", LINK);
    format!("{NODE}u0 link(&mut Node from, *mut Node to) {{ from.next = some(to) }}\n{main}")
}

fn run_repr(src: &str, mode: HbcMode, ownership_repr: OwnershipRepr) -> Out {
    run_with(src, Settings { mode, ownership_repr, ..Settings::default() })
}

/// The descent scopes of the ownership checks of `f`, in id order (`None`: the check does not descend).
fn scopes(o: &Out, f: &str) -> Vec<Option<DescentScope>> {
    let d = o.def(f);
    let checks = o.hbc.table.entries.iter().filter(|e| e.info.id.item == d && e.info.id.kind == RtKind::OwnershipCheck);
    checks.map(|e| o.hbc.ownership.descent(e.info.id).cloned()).collect()
}

/// The header of heap objects of the struct `name`.
fn object_layout(o: &Out, name: &str) -> HeaderLayout {
    let tcx = TyCx { program: &o.program, typed: &o.typed };
    let listed = o.hbc.headers.objects().find(|(t, _)| tcx.ty_str(*t) == name);
    listed.map_or(HeaderLayout::Full, |(_, l)| l)
}

#[test]
fn a_descent_needs_no_parent_updates_and_no_parent_word() {
    let o = run_repr(&link_program(), HbcMode::Optimized, OwnershipRepr::Descent);
    assert!(o.reasons("link", RtKind::OwnershipCheck).contains(&ReasonKind::Parameter), "the check stays");
    assert!(o.all_proven("link", RtKind::ParentUpdate));
    assert_eq!(o.remaining_ops("link"), [RtKind::OwnershipCheck]);
    assert_eq!(object_layout(&o, "Node"), HeaderLayout::None);
}

#[test]
fn the_parent_walk_keeps_the_parent_updates_and_the_parent_word() {
    for repr in [OwnershipRepr::Parent, OwnershipRepr::Label, OwnershipRepr::Interleaved] {
        let o = run_repr(&link_program(), HbcMode::Optimized, repr);
        assert!(o.verdicts("link", RtKind::ParentUpdate).iter().any(|v| *v != Verdict::Proven), "{repr:?}");
        assert_eq!(object_layout(&o, "Node"), HeaderLayout::Full, "{repr:?}");
    }
}

#[test]
fn checks_descend_only_with_the_descending_representations() {
    for (repr, descends) in [
        (OwnershipRepr::Parent, false),
        (OwnershipRepr::Label, false),
        (OwnershipRepr::Descent, true),
        (OwnershipRepr::Interleaved, true),
    ] {
        for mode in [HbcMode::Optimized, HbcMode::Full] {
            let o = run_repr(&link_program(), mode, repr);
            let scopes = scopes(&o, "link");
            assert_eq!(scopes.len(), 1);
            assert_eq!(scopes[0].is_some(), descends, "{repr:?} {mode:?}");
        }
    }
}

/// The descent enters only roots that can own a possible destination root, and compares only possible
/// destination roots: the leaves and the boxes of a node are skipped.
#[test]
fn the_scope_of_a_descent_is_pruned_by_type() {
    let main = exposing_main("link", LINK);
    let src = format!(
        "@copy struct Leaf(i32 x)\nstruct Crate(?*mut Node inner)\n\
         struct Node(i32 v, ?*mut Node next, ?*Leaf leaf, ?*Crate crate)\n\
         u0 link(&mut Node from, *mut Node to) {{ from.next = some(to) }}\n{main}"
    );
    let o = run_repr(&src, HbcMode::Optimized, OwnershipRepr::Descent);
    let scope = scopes(&o, "link").remove(0).expect("a descent");
    let tcx = TyCx { program: &o.program, typed: &o.typed };
    // (the generic parameters of the library are root types of their own; no value has such a type)
    let named = |set: &std::collections::BTreeSet<_>, name: &str| set.iter().any(|t| tcx.ty_str(*t) == name);
    assert!(!scope.any);
    assert!(named(&scope.destinations, "Node"));
    assert!(!named(&scope.destinations, "Crate") && !named(&scope.destinations, "Leaf"));
    assert!(named(&scope.ancestors, "Node") && named(&scope.ancestors, "Crate"), "a crate can own a node");
    assert!(!named(&scope.ancestors, "Leaf"), "a leaf owns nothing");
}

/// A descent never reads shared-mutable storage: a check whose descent would have to enter it keeps the parent
/// walk, and the parent updates that walk observes stay.
#[test]
fn a_descent_through_shared_mutable_storage_falls_back_to_the_parent_walk() {
    let main = exposing_main("put", "fn u0 (&mut sync Inner, *Outer)");
    let src = format!(
        "struct Inner(?*Outer back)\nstruct Outer(*mut sync Inner shared)\n\
         u0 put(&mut sync Inner i, *Outer o) {{ lock *i as mut v {{ v.back = some(o) }} }}\n{main}"
    );
    let o = run_repr(&src, HbcMode::Optimized, OwnershipRepr::Descent);
    assert_eq!(scopes(&o, "put"), [None]);
    assert!(o.verdicts("put", RtKind::ParentUpdate).iter().any(|v| *v != Verdict::Proven));
    // shared-mutable storage that owns nothing the descent looks for does not matter
    let main = exposing_main("link", LINK);
    let src = format!(
        "struct Node(i32 v, ?*mut Node next, *mut sync i64 hits)\n\
         u0 link(&mut Node from, *mut Node to) {{ from.next = some(to) }}\n{main}"
    );
    let o = run_repr(&src, HbcMode::Optimized, OwnershipRepr::Descent);
    assert!(scopes(&o, "link")[0].is_some());
    assert!(o.all_proven("link", RtKind::ParentUpdate));
}

/// The test of `owns` compares the moved value's objects with the destination root by identity and keeps that
/// lowering in every representation.
#[test]
fn the_test_of_owns_does_not_descend() {
    let src = format!("{NODE}u1 f(&mut Node n) {{ owns(n.next?!, n.v) }}\nu8 main() {{ 0 }}");
    let o = run_repr(&src, HbcMode::Optimized, OwnershipRepr::Descent);
    let tests = scopes(&o, "f");
    assert!(!tests.is_empty());
    assert!(tests.iter().all(Option::is_none), "{tests:?}");
}
