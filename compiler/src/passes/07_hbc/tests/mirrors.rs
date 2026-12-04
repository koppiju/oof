//! Mirrors: which back links ownership checks find through a field of their target.

use super::*;
use crate::datastructures::layout::{BackLink, MirrorTier};

/// A back link as (field, mirror fields, owned).
type Shape = (u32, Vec<u32>, bool);

/// The back links of the plan, which name ownership parents.
fn parents(o: &Out) -> Vec<Shape> {
    o.hbc.mirrors.all().map(|l: &BackLink| (l.field, l.mirrors.clone(), l.owned)).collect()
}

/// A doubly linked chain whose nodes are destroyed while links may exist.
const CHAIN: &str = "struct Node(i64 v, ?*mut Node next, ?&mut Node prev)\n\
    u0 push(&mut Node h, i64 v) { mut n := new Node(v, none, none)\n mut ?*mut Node rest = h.next\n \
    if some(mut r) = rest { r.prev = some(&mut *n)\n n.next = some(r) }\n n.prev = some(h)\n h.next = some(n) }\n\
    u0 cut(&mut Node h) { h.next = none }\n";

fn chain(main: &str) -> String {
    format!("{CHAIN}u8 main() {{ mut xs := new [*mut Node]\n xs.push(new Node(0, none, none))\n \
             push(&mut *xs[0], 1)\n cut(&mut *xs[0])\n {main}\n 0 }}")
}

/// The settings of the optimized analysis with ownership parents (the lowering that walks mirrors).
fn parent_settings() -> super::super::Settings {
    use crate::datastructures::instrumentation::OwnershipRepr;
    super::super::Settings { ownership_repr: OwnershipRepr::Parent, ..HbcMode::Optimized.into() }
}

#[test]
fn the_back_link_of_an_owner_field_is_mirrored() {
    let o = run_with(&chain(""), parent_settings());
    assert_eq!(parents(&o), [(2, vec![1], true)], "`prev` names the ownership parent where `next` owns its holder");
}

#[test]
fn the_walk_can_be_turned_off() {
    let off = run_with(&chain(""), super::super::Settings { mirror_tier: MirrorTier::Off, ..parent_settings() });
    assert!(off.hbc.mirrors.is_empty());
}

#[test]
fn a_pair_of_links_is_not_walked() {
    let o = run_with(
        "struct Entry(i64 v, ?&mut Entry newer, ?&mut Entry older)\n\
         u0 pair(&mut Entry a, &mut Entry b) { a.newer = some(b)\n b.older = some(a) }\n\
         u8 main() { mut xs := new [*mut Entry]\n xs.push(new Entry(0, none, none))\n xs.push(new Entry(1, none, none))\n\
         pair(&mut *xs[0], &mut *xs[1])\n discard xs.pop()\n 0 }",
        parent_settings(),
    );
    assert!(parents(&o).is_empty(), "no owner field leads back");
}

#[test]
fn a_value_used_as_a_whole_keeps_its_mirror() {
    // `first` is a `Node` in a variable: the ownership walk needs no restriction on the values
    let o = run_with(&chain("mut first := Node(7, none, none)\n push(&mut first, 8)"), parent_settings());
    assert_eq!(parents(&o).len(), 1);
}

#[test]
fn headers_and_other_lowerings_use_no_mirrors() {
    use crate::datastructures::instrumentation::OwnershipRepr;
    use crate::datastructures::layout::Metadata;
    let headers = run_with(&chain(""), super::super::Settings { metadata: Metadata::Header, ..parent_settings() });
    assert!(headers.hbc.mirrors.is_empty());
    let labels = run_with(&chain(""), super::super::Settings { ownership_repr: OwnershipRepr::Label, ..parent_settings() });
    assert!(labels.hbc.mirrors.is_empty(), "root labels are compared, not walked");
}
