//! Ownership checks (`O`) and parent updates (`o`).

use super::*;
use crate::datastructures::instrumentation::OwnershipRepr;

#[test]
fn ownership_type_level() {
    let o = run("@copy struct Leaf(i32 x)\nstruct Tree(?*Leaf leaf)\n\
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
        "{NODE}u0 keep(&Node r) {{ }}\n@copy struct Holder(?&Node r)\n\
         u0 append(&mut Node n, &mut Holder h, i32 v) {{ mut x := new Node(v, none)\n h.r = some(&*x)\n n.next = some(x) }}\n\
         u8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("append", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_disjoint_local_roots() {
    let o = run(&format!("{NODE}u0 join(*mut Node a, *mut Node b) {{ mut z := a\n z.next = some(b) }}\nu8 main() {{ 0 }}"));
    assert!(o.all_proven("join", RtKind::OwnershipCheck));
}

#[test]
fn ownership_through_parameter_link_stays() {
    let src = format!("{NODE}u0 link(&mut Node from, *mut Node to) {{ from.next = some(to) }}\nu8 main() {{ 0 }}");
    let o = run_with(&src, super::super::Settings { ownership_repr: OwnershipRepr::Parent, ..HbcMode::Optimized.into() });
    assert!(o.reasons("link", RtKind::OwnershipCheck).contains(&ReasonKind::Parameter));
    // with ownership parents, the parent updates observed by the remaining check stay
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
         u0 bump(&mut Node n, &mut Node m) {{ mut ?*mut Node l = n.next\n\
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
        "{NODE}u0 move_next(&mut Node n, &mut Node m) {{ mut ?*mut Node l = n.next\n\
         if some(x) = l {{ m.next = some(x) }} }}\n\
         u8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("move_next", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_put_back_through_reassigned_link_stays() {
    let o = run(&format!(
        "{NODE}u0 f(&mut Node n, &mut Node m) {{ mut &mut Node c = n\n mut ?*mut Node l = c.next\n c = m\n\
         if some(x) = l {{ c.next = some(x) }} }}\nu8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// A tree node type used by the tests of the ancestor and sibling rules.
const TREE: &str = "struct Tree(i32 v, ?*mut Tree left, ?*mut Tree right)\n";

/// The ancestor rule: an owner taken from below the destination can be installed there (unlinking a list node).
#[test]
fn ownership_install_above_the_place_of_origin() {
    let o = run(&format!(
        "{NODE}u0 unlink(&mut Node p) {{ mut ?*mut Node victim = p.next\n\
         if some(mut v) = victim {{ p.next = v.next }} }}\nu8 main() {{ 0 }}"
    ));
    assert!(o.all_proven("unlink", RtKind::OwnershipCheck));
    assert!(o.all_proven("unlink", RtKind::ParentUpdate));
}

/// A rotation through a cursor link: every install is above or beside the place its value was taken from.
#[test]
fn ownership_rotation_through_a_cursor_link() {
    let o = run(&format!(
        "{TREE}u0 rotate(&mut ?*mut Tree slot) {{ mut ?*mut Tree taken = *slot\n\
         if some(mut n) = taken {{ mut ?*mut Tree lo = n.left\n\
         if some(mut l) = lo {{ n.left = l.right\n l.right = some(n)\n *slot = some(l) }}\n\
         else {{ *slot = some(n) }} }} }}\n\
         u8 main() {{ 0 }}"
    ));
    assert!(o.all_proven("rotate", RtKind::OwnershipCheck));
}

/// `take the left subtree of t, then install it below the right child` with the statements of `body`.
fn swing(body: &str) -> String {
    format!("{TREE}u0 swing(&mut Tree t, &mut Tree other) {{ {body} }}\nu8 main() {{ 0 }}")
}

/// The sibling rule: an owner taken from below one field of an object can be installed below another field,
/// also through a link derived from the object.
#[test]
fn ownership_install_beside_the_place_of_origin() {
    let o = run(&swing("mut ?*mut Tree l = t.left\n if some(x) = l { if some(r) = &mut t.right { r.left = some(x) } }"));
    assert!(o.all_proven("swing", RtKind::OwnershipCheck));
}

/// A link derived from the base says nothing once an owner may have been moved out from between the two: here
/// the destination lies inside the moved value itself.
#[test]
fn ownership_derived_link_is_forgotten_when_owners_are_moved_out() {
    let o = run(&swing("if some(r) = &mut t.right { mut ?*mut Tree x = t.right\n if some(y) = x { r.left = some(y) } }"));
    assert!(!o.reasons("swing", RtKind::OwnershipCheck).is_empty());
}

/// An owner taken from below another object says nothing about the destination.
#[test]
fn ownership_install_below_an_unrelated_base_stays() {
    let o = run(&swing(
        "mut ?*mut Tree l = other.left\n if some(x) = l { if some(r) = &mut t.right { r.left = some(x) } }",
    ));
    assert!(!o.reasons("swing", RtKind::OwnershipCheck).is_empty());
}

/// A value that received owners of unknown origin in between may own the destination.
#[test]
fn ownership_install_beside_after_foreign_install_stays() {
    let o = run(&swing(
        "mut ?*mut Tree l = t.left\n if some(mut x) = l { x.left = other.left\n \
         if some(r) = &mut t.right { r.left = some(x) } }",
    ));
    assert!(!o.reasons("swing", RtKind::OwnershipCheck).is_empty());
    // owners that come from below the same base keep the fact
    let o = run(&swing(
        "mut ?*mut Tree l = t.left\n if some(mut x) = l { x.left = t.right\n t.right = some(x) }",
    ));
    assert!(o.all_proven("swing", RtKind::OwnershipCheck));
}

/// A destination behind a stored link is not below the base: the link may lead anywhere, also into the moved value.
#[test]
fn ownership_destination_behind_a_stored_link_stays() {
    let o = run(
        "struct Tree(i32 v, ?*mut Tree left, ?&mut Tree other)\n\
         u0 f(&mut Tree t) { mut ?*mut Tree l = t.left\n\
         if some(x) = l { t.other?!.left = some(x) } }\nu8 main() { 0 }",
    );
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// Another thread may install below a value that owns shared-mutable storage: if that storage may own the
/// destination's storage, the origin facts of this thread prove nothing, also inside one lock block.
#[test]
fn ownership_put_back_of_a_value_owning_shared_storage_stays() {
    let o = run(
        "struct Inner(?*mut Node a)\nstruct Hold(?*mut sync Inner held)\nstruct Node(i32 v, *mut sync Hold s)\n\
         u0 f(&mut sync Inner l) { lock *l as mut v { mut ?*mut Node x = v.a\n v.a = x } }\nu8 main() { 0 }",
    );
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
    // shared storage that cannot own the destination does not matter
    let o = run(
        "struct Node(i32 v, ?*mut Node next, *mut sync i64 hits)\n\
         u0 unlink(&mut Node p) { mut ?*mut Node victim = p.next\n if some(mut v) = victim { p.next = v.next } }\n\
         u8 main() { 0 }",
    );
    assert!(o.all_proven("unlink", RtKind::OwnershipCheck));
}

/// The base must not be reassignable through a link to it.
#[test]
fn ownership_addressed_base_stays() {
    let o = run(&format!(
        "{TREE}u0 f(&mut Tree a, &mut Tree b) {{ mut &mut Tree c = a\n &mut &mut Tree cc = &mut c\n\
         mut ?*mut Tree l = c.left\n *cc = b\n if some(x) = l {{ c.right = some(x) }} }}\nu8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// An owner installed through a link into an element of a growable array: the destination root is the element
/// storage, which records the holder of the handle; an object that can own the holder needs a check.
#[test]
fn ownership_through_a_link_into_element_storage() {
    let src = "struct Elem(i32 v, ?*Holder child)\nstruct Holder([Elem] items)\n";
    let o = run(&format!("{src}u0 put(&mut Elem e, *Holder h) {{ e.child = some(h) }}\nu8 main() {{ 0 }}"));
    assert!(o.reasons("put", RtKind::OwnershipCheck).contains(&ReasonKind::Parameter));
    // moving a growable array handle into an element of the same type of array
    let o = run("struct E(?[E] sub)\nu0 put(&mut E e, [E] b) { e.sub = some(b) }\nu8 main() { 0 }");
    assert!(!o.reasons("put", RtKind::OwnershipCheck).is_empty(), "the element storage is an owned root");
}

/// Owners in enum payloads have ownership parents like owners in fields: installing them into a heap object is
/// checked unless the payload types of the enum cannot own the destination (type-level, over all variants).
#[test]
fn ownership_of_owners_in_enum_payloads() {
    let src = "@copy struct Leaf(i32 x)\nenum Kid(Leaf(*Leaf), Node(*mut Tree), Empty)\nenum Leaves(One(*Leaf), Two(*Leaf, *Leaf))\n\
               struct Tree(Kid kid, Leaves leaves)\n";
    let o = run(&format!("{src}u0 put(&mut Tree t, *mut Tree k) {{ t.kid = Kid::Node(k) }}\nu8 main() {{ 0 }}"));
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
        "{NODE}u0 move_next(&mut Node n, &mut Node m) {{ mut ?*mut Node l = n.next\n\
         if some(x) = l {{ m.next = some(x) }} }}\n\
         u8 main() {{ 0 }}"
    );
    for mode in [HbcMode::Optimized, HbcMode::Full] {
        let o = run_with(&src, crate::passes::hbc::Settings { mode, cycle_checks: false, ..Default::default() });
        let checks: Vec<_> =
            o.hbc.table.entries.iter().filter(|e| e.info.id.kind == RtKind::OwnershipCheck).collect();
        assert!(!checks.is_empty(), "{mode:?}");
        assert!(checks.iter().all(|e| e.erased() && o.hbc.table.disabled.contains(&e.info.id)), "{mode:?}");
        assert!(o.remaining_ops("move_next").iter().all(|k| *k != RtKind::OwnershipCheck), "{mode:?}");
    }
}


const HEAP: &str = "struct Item(u32 key, ?*Item more)\nstruct Heap([*Item] items)\n";

#[test]
fn ownership_swap_within_one_array() {
    // both values stay in the element storage they were in: its elements never own it
    let o = run(&format!(
        "{HEAP}u0 up(&mut Heap h, usize i, usize p) {{ swap(&mut h.items[p], &mut h.items[i]) }}\nu8 main() {{ 0 }}"
    ));
    assert!(o.all_proven("up", RtKind::OwnershipCheck));
    let o = run(&format!(
        "{HEAP}u0 first(&mut [*Item] items) {{ last := items.len - 1\n swap(&mut items[0], &mut items[last]) }}\n\
         u8 main() {{ 0 }}"
    ));
    assert!(o.all_proven("first", RtKind::OwnershipCheck));
}

#[test]
fn ownership_swap_of_two_fields_of_one_object() {
    let o = run("struct Tree(?*mut Tree left, ?*mut Tree right)\n\
                 u0 mirror(&mut Tree t) { swap(&mut t.left, &mut t.right) }\nu8 main() { 0 }");
    assert!(o.all_proven("mirror", RtKind::OwnershipCheck));
}

#[test]
fn ownership_swap_between_roots_stays() {
    // two arrays, and a field with a place below it: the roots differ, the values may own each other's root
    let o = run(&format!(
        "{HEAP}u0 across(&mut Heap a, &mut Heap b) {{ swap(&mut a.items[0], &mut b.items[0]) }}\nu8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("across", RtKind::OwnershipCheck).is_empty());
    let o = run("struct Tree(?*mut Tree left, ?*mut Tree right)\n\
                 u0 down(&mut Tree t) { if some(l) = &mut t.left { swap(&mut t.right, &mut l.right) } }\n\
                 u8 main() { 0 }");
    assert!(!o.reasons("down", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_swap_with_a_call_between_the_links_stays() {
    // the second index is computed by a function that may replace the array the first link points into
    let o = run(&format!(
        "{HEAP}usize pick(&mut Heap h) {{ h.items = new [*Item]\n 0 }}\n\
         u0 odd(&mut Heap h) {{ swap(&mut h.items[0], &mut h.items[pick(h)]) }}\nu8 main() {{ 0 }}"
    ));
    assert!(!o.reasons("odd", RtKind::OwnershipCheck).is_empty());
}

/// A tree whose nodes own their members, as a document model builds it.
const DOCUMENT: &str = "struct Member(i64 key, Tree value)\nenum Tree(Leaf(i64), List([Tree]), Obj(*mut Node))\n\
                    struct Node([Member] members)\n";

/// `replace` moves the old value out of the place it is given and installs the new one there: putting the old
/// value back into the place it came from is an installation into its place of origin, whatever the callers pass.
/// A value that received owners from elsewhere in between says nothing.
#[test]
fn ownership_put_back_after_replace() {
    let main = exposing_main("touch", "fn u0 (&mut Tree)");
    let o = run(&format!(
        "{DOCUMENT}u0 touch(&mut Tree t) {{\n match replace(t, Tree::Leaf(0)) {{\n \
         Tree::Leaf(v) => {{ *t = Tree::Leaf(v + 1) }}\n other => {{ *t = other }}\n }}\n}}\n{main}"
    ));
    assert!(o.all_proven("touch", RtKind::OwnershipCheck), "{:?}", o.reasons("touch", RtKind::OwnershipCheck));
    let main = exposing_main("graft", "fn u0 (&mut Tree, &mut Tree)");
    let o = run(&format!(
        "{DOCUMENT}u0 graft(&mut Tree t, &mut Tree from) {{\n match replace(t, Tree::Leaf(0)) {{\n \
         Tree::List(mut items) => {{ items.push(replace(from, Tree::Leaf(1)))\n *t = Tree::List(items) }}\n \
         other => {{ *t = other }}\n }}\n}}\n{main}"
    ));
    assert!(!o.reasons("graft", RtKind::OwnershipCheck).is_empty());
}
