//! Ownership checks (`O`) and parent updates (`o`).

use super::*;

#[test]
fn ownership_type_level() {
    let o = run("copy struct Leaf(i32 x)\n@affine struct Tree(?*Leaf leaf)\n\
                 u0 put(&mut Tree t, *Leaf l) { t.leaf = some(l) }\nu8 main() { 0 }");
    assert!(o.all_proven("put", RtKind::OwnershipCheck));
}

#[test]
fn ownership_fresh_object() {
    let o =
        run(&format!("{NODE}u0 append(&mut Node n, i32 v) {{ n.next = some(new Node(v, none)) }}\nu8 main() {{ 0 }}"));
    assert!(o.all_proven("append", RtKind::OwnershipCheck));
}

#[test]
fn ownership_fresh_object_with_local_link() {
    let o = run(&format!(
        "{NODE}u0 append(&mut Node n, i32 v) {{ mut x := new Node(v, none)\n &Node r = &*x\n n.next = some(x) }}\nu8 main() {{ 0 }}"
    ));
    assert!(o.all_proven("append", RtKind::OwnershipCheck));
}

#[test]
fn ownership_escaped_link_is_not_fresh() {
    let o = run(&format!(
        "{NODE}u0 keep(&Node r) {{ }}\ncopy struct Holder(?&Node r)\n\
         u0 append(&mut Node n, &mut Holder h, i32 v) {{ mut x := new Node(v, none)\n h.r = some(&*x)\n n.next = some(x) }}\n\
         u8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("append", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_disjoint_local_roots() {
    let o = run(&format!("{NODE}u0 join(*Node a, *Node b) {{ mut z := a\n z.next = some(b) }}\nu8 main() {{ 0 }}"));
    assert!(o.all_proven("join", RtKind::OwnershipCheck));
}

#[test]
fn ownership_through_parameter_link_stays() {
    let o = run(&format!("{NODE}u0 link(&mut Node from, *Node to) {{ from.next = some(to) }}\nu8 main() {{ 0 }}"));
    assert!(o.reasons("link", RtKind::OwnershipCheck).contains(&ReasonKind::Parameter));
    // the parent updates observed by the remaining check stay
    assert!(o.verdicts("link", RtKind::ParentUpdate).iter().any(|v| *v != Verdict::Proven));
}

#[test]
fn parent_updates_erased_without_ownership_checks() {
    let o = run(&format!("{NODE}u8 main() {{ mut a := new Node(1, none)\n a.next = some(new Node(2, none))\n 0 }}"));
    assert!(o.all_proven("main", RtKind::OwnershipCheck));
    assert!(o.all_proven("main", RtKind::ParentUpdate));
}

/// `l = n.next; if some(mut x) = l { ...; n.next = some(x) }` with the body of the `if` in `between`.
fn put_back(between: &str) -> String {
    format!(
        "{NODE}u0 touch(&mut Node n) {{ }}\n\
         u0 bump(&mut Node n, &mut Node m) {{ mut ?*Node l = n.next\n\
         if some(mut x) = l {{ {between}\n n.next = some(x) }} }}\n\
         u8 main() {{ 0 }}"
    )
}

#[test]
fn ownership_put_back_into_place_of_origin() {
    let o = run(&put_back("x.v += 1"));
    assert!(o.all_proven("bump", RtKind::OwnershipCheck));
}

#[test]
fn ownership_put_back_after_call_stays() {
    let o = run(&put_back("touch(&mut *x)"));
    assert!(!o.reasons("bump", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_put_back_after_install_stays() {
    // moving `m.next` below `x` adds an edge: `n` may now lie in `x`'s subtree
    let o = run(&put_back("x.next = m.next"));
    assert!(!o.reasons("bump", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_install_into_other_container_stays() {
    let o = run(&format!(
        "{NODE}u0 move_next(&mut Node n, &mut Node m) {{ mut ?*Node l = n.next\n\
         if some(x) = l {{ m.next = some(x) }} }}\n\
         u8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("move_next", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_put_back_through_reassigned_link_stays() {
    let o = run(&format!(
        "{NODE}u0 f(&mut Node n, &mut Node m) {{ mut &mut Node c = n\n mut ?*Node l = c.next\n c = m\n\
         if some(x) = l {{ c.next = some(x) }} }}\nu8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// An owner installed through a link into an element of a growable array: the destination root is the element
/// storage, which records the holder of the handle; an object that can own the holder needs a check.
#[test]
fn ownership_through_a_link_into_element_storage() {
    let src = "@affine struct Elem(i32 v, ?*Holder child)\n@affine struct Holder([Elem] items)\n";
    let o = run(&format!("{src}u0 put(&mut Elem e, *Holder h) {{ e.child = some(h) }}\nu8 main() {{ 0 }}"));
    assert!(o.reasons("put", RtKind::OwnershipCheck).contains(&ReasonKind::Parameter));
    // moving a growable array handle into an element of the same type of array
    let o = run("@affine struct E(?[E] sub)\nu0 put(&mut E e, [E] b) { e.sub = some(b) }\nu8 main() { 0 }");
    assert!(!o.reasons("put", RtKind::OwnershipCheck).is_empty(), "the element storage is an owned root");
}

/// Owners in enum payloads have ownership parents like owners in fields: installing them into a heap object is
/// checked unless the payload types of the enum cannot own the destination (type-level, over all variants).
#[test]
fn ownership_of_owners_in_enum_payloads() {
    let src = "copy struct Leaf(i32 x)\n@affine enum Kid { Leaf(*Leaf), Node(*Tree), Empty }\n@affine enum Leaves { One(*Leaf), Two(*Leaf, *Leaf) }\n\
               @affine struct Tree(Kid kid, Leaves leaves)\n";
    let o = run(&format!("{src}u0 put(&mut Tree t, *Tree k) {{ t.kid = Kid::Node(k) }}\nu8 main() {{ 0 }}"));
    assert!(!o.reasons("put", RtKind::OwnershipCheck).is_empty());
    let o = run(&format!("{src}u0 put(&mut Tree t, *Leaf l) {{ t.leaves = Leaves::One(l) }}\nu8 main() {{ 0 }}"));
    assert!(o.all_proven("put", RtKind::OwnershipCheck), "leaves cannot own a tree");
}

/// A callee receiving a mutable link into a fresh subtree may install owners that are not fresh into it (here the
/// child of `s`, to which `w` links): the object is not fresh any more.
#[test]
fn ownership_fresh_subtree_changed_by_callee() {
    let o = run(&format!(
        "{NODE}u0 graft(&mut Node r, &mut Node src) {{ r.next = src.next }}\n\
         u8 main() {{ mut s := new Node(1, some(new Node(2, none)))\n &mut Node w = &mut *s.next?!\n \
         mut x := new Node(3, none)\n graft(&mut *x, &mut *s)\n w.next = some(x)\n 0 }}"
    ));
    assert!(!o.reasons("main", RtKind::OwnershipCheck).is_empty());
    // a callee that only reads through the link keeps the object fresh
    let o = run(&format!(
        "{NODE}i32 peek(&Node r) {{ r.v }}\n\
         u8 main() {{ mut s := new Node(1, some(new Node(2, none)))\n &mut Node w = &mut *s.next?!\n \
         mut x := new Node(3, none)\n discard peek(&*x)\n w.next = some(x)\n 0 }}"
    ));
    assert!(o.all_proven("main", RtKind::OwnershipCheck));
}

/// `--no-cycle-checks` removes the ownership checks that remain, in both modes, and records them as disabled.
#[test]
fn disabled_cycle_checks_are_removed() {
    let src = format!(
        "{NODE}u0 move_next(&mut Node n, &mut Node m) {{ mut ?*Node l = n.next\n\
         if some(x) = l {{ m.next = some(x) }} }}\n\
         u8 main() {{ 0 }}"
    );
    for mode in [HbcMode::Optimized, HbcMode::Full] {
        let o = run_with(&src, crate::passes::hbc::Settings { mode, cycle_checks: false });
        let checks: Vec<_> =
            o.hbc.table.entries.iter().filter(|e| e.info.id.kind == RtKind::OwnershipCheck).collect();
        assert!(!checks.is_empty(), "{mode:?}");
        assert!(checks.iter().all(|e| e.erased() && o.hbc.table.disabled.contains(&e.info.id)), "{mode:?}");
        assert!(o.remaining_ops("move_next").iter().all(|k| *k != RtKind::OwnershipCheck), "{mode:?}");
    }
}

