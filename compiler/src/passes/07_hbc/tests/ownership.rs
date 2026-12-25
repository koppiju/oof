//! Ownership checks (`O`) and parent updates (`o`).

use super::*;
use crate::datastructures::instrumentation::OwnershipRepr;

#[test]
fn ownership_type_level() {
    let main = exposing_main("put", "fn u0 (&mut Tree, *Leaf)");
    let o = run(&format!(
        "@copy struct Leaf(i32 x)\nstruct Tree(?*Leaf leaf)\n\
         u0 put(&mut Tree t, *Leaf l) {{ t.leaf = some(l) }}\n{main}"
    ));
    assert!(o.all_proven("put", RtKind::OwnershipCheck));
}

#[test]
fn ownership_fresh_object() {
    let main = exposing_main("append", "fn u0 (&mut Node, i32)");
    let o =
        run(&format!("{NODE}u0 append(&mut Node n, i32 v) {{ n.next = some(new Node(v, none)) }}\n{main}"));
    assert!(o.all_proven("append", RtKind::OwnershipCheck));
}

#[test]
fn ownership_fresh_object_with_local_link() {
    let main = exposing_main("append", "fn u0 (&mut Node, i32)");
    let o = run(&format!(
        "{NODE}u0 append(&mut Node n, i32 v) {{ mut x := new Node(v, none)\n &Node r = &*x\n n.next = some(x) }}\n{main}"
    ));
    assert!(o.all_proven("append", RtKind::OwnershipCheck));
}

/// A link into the new object escapes into another object: the object is not fresh any more, but it still owns
/// nothing older than itself, so it may be installed below the parameter `n`. Installed below the escaped link, read
/// back after the object was built, it would own itself: that check stays.
#[test]
fn ownership_escaped_link_is_not_fresh() {
    let main = exposing_main("append", "fn u0 (&mut Node, &mut Holder, i32)");
    let o = run(&format!(
        "{NODE}struct Holder(?&mut Node r)\n\
         u0 append(&mut Node n, &mut Holder h, i32 v) {{ x := new Node(v, none)\n h.r = some(&mut *x)\n n.next = some(x) }}\n\
         {main}"
    ));
    assert!(o.all_proven("append", RtKind::OwnershipCheck), "{:?}", o.reasons("append", RtKind::OwnershipCheck));
    let main = exposing_main("tie", "fn u0 (&mut Holder, i32)");
    let o = run(&format!(
        "{NODE}struct Holder(?&mut Node r)\n\
         u0 tie(&mut Holder h, i32 v) {{ x := new Node(v, none)\n h.r = some(&mut *x)\n \
         if some(r) = h.r {{ r.next = some(x) }} }}\n{main}"
    ));
    assert!(!o.reasons("tie", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_disjoint_local_roots() {
    let main = exposing_main("join", "fn u0 (*mut Node, *mut Node)");
    let o = run(&format!("{NODE}u0 join(*mut Node a, *mut Node b) {{ mut z := a\n z.next = some(b) }}\n{main}"));
    assert!(o.all_proven("join", RtKind::OwnershipCheck));
}

#[test]
fn ownership_through_parameter_link_stays() {
    let main = exposing_main("link", "fn u0 (&mut Node, *mut Node)");
    let src = format!("{NODE}u0 link(&mut Node from, *mut Node to) {{ from.next = some(to) }}\n{main}");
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
    let main = exposing_main("bump", "fn u0 (&mut Node, &mut Node)");
    format!(
        "{NODE}u0 touch(&mut Node n) {{ }}\n\
         u0 bump(&mut Node n, &mut Node m) {{ mut ?*mut Node l = n.next\n\
         if some(mut x) = l {{ {between}\n n.next = some(x) }} }}\n{main}"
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
    let main = exposing_main("move_next", "fn u0 (&mut Node, &mut Node)");
    let o = run(&format!(
        "{NODE}u0 move_next(&mut Node n, &mut Node m) {{ mut ?*mut Node l = n.next\n\
         if some(x) = l {{ m.next = some(x) }} }}\n{main}"
    ));
    assert!(!o.reasons("move_next", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_put_back_through_reassigned_link_stays() {
    let main = exposing_main("f", "fn u0 (&mut Node, &mut Node)");
    let o = run(&format!(
        "{NODE}u0 f(&mut Node n, &mut Node m) {{ mut &mut Node c = n\n mut ?*mut Node l = c.next\n c = m\n\
         if some(x) = l {{ c.next = some(x) }} }}\n{main}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// A tree node type used by the tests of the ancestor and sibling rules.
const TREE: &str = "struct Tree(i32 v, ?*mut Tree left, ?*mut Tree right)\n";

/// The ancestor rule: an owner taken from below the destination can be installed there (unlinking a list node).
#[test]
fn ownership_install_above_the_place_of_origin() {
    let main = exposing_main("unlink", "fn u0 (&mut Node)");
    let o = run(&format!(
        "{NODE}u0 unlink(&mut Node p) {{ mut ?*mut Node victim = p.next\n\
         if some(mut v) = victim {{ p.next = v.next }} }}\n{main}"
    ));
    assert!(o.all_proven("unlink", RtKind::OwnershipCheck));
    assert!(o.all_proven("unlink", RtKind::ParentUpdate));
}

/// A rotation through a cursor link: every install is above or beside the place its value was taken from.
#[test]
fn ownership_rotation_through_a_cursor_link() {
    let main = exposing_main("rotate", "fn u0 (&mut ?*mut Tree)");
    let o = run(&format!(
        "{TREE}u0 rotate(&mut ?*mut Tree slot) {{ mut ?*mut Tree taken = *slot\n\
         if some(mut n) = taken {{ mut ?*mut Tree lo = n.left\n\
         if some(mut l) = lo {{ n.left = l.right\n l.right = some(n)\n *slot = some(l) }}\n\
         else {{ *slot = some(n) }} }} }}\n\
         {main}"
    ));
    assert!(o.all_proven("rotate", RtKind::OwnershipCheck));
}

/// `take the left subtree of t, then install it below the right child` with the statements of `body`, in a
/// function whose callers are not known.
fn swing(body: &str) -> String {
    let main = exposing_main("swing", "fn u0 (&mut Tree, &mut Tree)");
    format!("{TREE}u0 swing(&mut Tree t, &mut Tree other) {{ {body} }}\n{main}")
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
    let main = exposing_main("f", "fn u0 (&mut Tree)");
    let o = run(&format!(
        "struct Tree(i32 v, ?*mut Tree left, ?&mut Tree other)\n\
         u0 f(&mut Tree t) {{ mut ?*mut Tree l = t.left\n\
         if some(x) = l {{ t.other?!.left = some(x) }} }}\n{main}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// Another thread may install below a value that owns shared-mutable storage: if that storage may own the
/// destination's storage, the origin facts of this thread prove nothing, also inside one lock block.
#[test]
fn ownership_put_back_of_a_value_owning_shared_storage_stays() {
    let main = exposing_main("f", "fn u0 (&mut sync Inner)");
    let o = run(&format!(
        "struct Inner(?*mut Node a)\nstruct Hold(?*mut sync Inner held)\nstruct Node(i32 v, *mut sync Hold s)\n\
         u0 f(&mut sync Inner l) {{ lock *l as mut v {{ mut ?*mut Node x = v.a\n v.a = x }} }}\n{main}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
    // shared storage that cannot own the destination does not matter
    let main = exposing_main("unlink", "fn u0 (&mut Node)");
    let o = run(&format!(
        "struct Node(i32 v, ?*mut Node next, *mut sync i64 hits)\n\
         u0 unlink(&mut Node p) {{ mut ?*mut Node victim = p.next\n if some(mut v) = victim {{ p.next = v.next }} }}\n\
         {main}"
    ));
    assert!(o.all_proven("unlink", RtKind::OwnershipCheck));
}

/// The base must not be reassignable through a link to it.
#[test]
fn ownership_addressed_base_stays() {
    let main = exposing_main("f", "fn u0 (&mut Tree, &mut Tree)");
    let o = run(&format!(
        "{TREE}u0 f(&mut Tree a, &mut Tree b) {{ mut &mut Tree c = a\n &mut &mut Tree cc = &mut c\n\
         mut ?*mut Tree l = c.left\n *cc = b\n if some(x) = l {{ c.right = some(x) }} }}\n{main}"
    ));
    assert!(!o.reasons("f", RtKind::OwnershipCheck).is_empty());
}

/// An owner installed through a link into an element of a growable array: the destination root is the element
/// storage, which records the holder of the handle; an object that can own the holder needs a check.
#[test]
fn ownership_through_a_link_into_element_storage() {
    let src = "struct Elem(i32 v, ?*Holder child)\nstruct Holder([Elem] items)\n";
let main = exposing_main("put", "fn u0 (&mut Elem, *Holder)");
    let o = run(&format!("{src}u0 put(&mut Elem e, *Holder h) {{ e.child = some(h) }}\n{main}"));
    assert!(o.reasons("put", RtKind::OwnershipCheck).contains(&ReasonKind::Parameter));
    // moving a growable array handle into an element of the same type of array
    let main = exposing_main("put", "fn u0 (&mut E, [E])");
    let o = run(&format!("struct E(?[E] sub)\nu0 put(&mut E e, [E] b) {{ e.sub = some(b) }}\n{main}"));
    assert!(!o.reasons("put", RtKind::OwnershipCheck).is_empty(), "the element storage is an owned root");
}

/// Owners in enum payloads have ownership parents like owners in fields: installing them into a heap object is
/// checked unless the payload types of the enum cannot own the destination (type-level, over all variants).
#[test]
fn ownership_of_owners_in_enum_payloads() {
    let src = "@copy struct Leaf(i32 x)\nenum Kid(Leaf(*Leaf), Node(*mut Tree), Empty)\nenum Leaves(One(*Leaf), Two(*Leaf, *Leaf))\n\
               struct Tree(Kid kid, Leaves leaves)\n";
    let main = exposing_main("put", "fn u0 (&mut Tree, *mut Tree)");
    let o = run(&format!("{src}u0 put(&mut Tree t, *mut Tree k) {{ t.kid = Kid::Node(k) }}\n{main}"));
    assert!(!o.reasons("put", RtKind::OwnershipCheck).is_empty());
    let main = exposing_main("put", "fn u0 (&mut Tree, *Leaf)");
    let o = run(&format!("{src}u0 put(&mut Tree t, *Leaf l) {{ t.leaves = Leaves::One(l) }}\n{main}"));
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
    let main = exposing_main("move_next", "fn u0 (&mut Node, &mut Node)");
    let src = format!(
        "{NODE}u0 move_next(&mut Node n, &mut Node m) {{ mut ?*mut Node l = n.next\n\
         if some(x) = l {{ m.next = some(x) }} }}\n\
         {main}"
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
    let main = exposing_main("up", "fn u0 (&mut Heap, usize, usize)");
    let o = run(&format!(
        "{HEAP}u0 up(&mut Heap h, usize i, usize p) {{ swap(&mut h.items[p], &mut h.items[i]) }}\n{main}"
    ));
    assert!(o.all_proven("up", RtKind::OwnershipCheck));
    let main = exposing_main("first", "fn u0 (&mut [*Item])");
    let o = run(&format!(
        "{HEAP}u0 first(&mut [*Item] items) {{ last := items.len - 1\n swap(&mut items[0], &mut items[last]) }}\n\
         {main}"
    ));
    assert!(o.all_proven("first", RtKind::OwnershipCheck));
}

#[test]
fn ownership_swap_of_two_fields_of_one_object() {
    let main = exposing_main("mirror", "fn u0 (&mut Tree)");
    let o = run(&format!(
        "struct Tree(?*mut Tree left, ?*mut Tree right)\n\
         u0 mirror(&mut Tree t) {{ swap(&mut t.left, &mut t.right) }}\n{main}"
    ));
    assert!(o.all_proven("mirror", RtKind::OwnershipCheck));
}

#[test]
fn ownership_swap_between_roots_stays() {
    // two arrays, and a field with a place below it: the roots differ, the values may own each other's root
    let main = exposing_main("across", "fn u0 (&mut Heap, &mut Heap)");
    let o = run(&format!(
        "{HEAP}u0 across(&mut Heap a, &mut Heap b) {{ swap(&mut a.items[0], &mut b.items[0]) }}\n{main}"
    ));
    assert!(!o.reasons("across", RtKind::OwnershipCheck).is_empty());
    let main = exposing_main("down", "fn u0 (&mut Tree)");
    let o = run(&format!(
        "struct Tree(?*mut Tree left, ?*mut Tree right)\n\
         u0 down(&mut Tree t) {{ if some(l) = &mut t.left {{ swap(&mut t.right, &mut l.right) }} }}\n\
         {main}"
    ));
    assert!(!o.reasons("down", RtKind::OwnershipCheck).is_empty());
}

#[test]
fn ownership_swap_with_a_call_between_the_links_stays() {
    // the second index is computed by a function that may replace the array the first link points into
    let main = exposing_main("odd", "fn u0 (&mut Heap)");
    let o = run(&format!(
        "{HEAP}usize pick(&mut Heap h) {{ h.items = new [*Item]\n 0 }}\n\
         u0 odd(&mut Heap h) {{ swap(&mut h.items[0], &mut h.items[pick(h)]) }}\n{main}"
    ));
    assert!(!o.reasons("odd", RtKind::OwnershipCheck).is_empty());
}

/// A tree whose nodes own their members, as a document model builds it.
const DOCUMENT: &str = "struct Member(i64 key, Tree value)\nenum Tree(Leaf(i64), List([Tree]), Obj(*mut Node))\n\
                    struct Node([Member] members)\n";

/// A value from one closed region installed into another one cannot own its destination: `push` and `put` are
/// called with trees that nothing else links into, so the tree of the value and the tree of the destination are
/// apart.
#[test]
fn ownership_install_into_another_closed_region() {
    let o = run(&format!(
        "{DOCUMENT}u0 push(&mut Tree t, Tree value) {{ match t {{ Tree::List(items) => items.push(value), _ => {{}} }} }}\n\
         u0 put(&mut Node n, i64 key, Tree value) {{ n.members.push(Member(key, value)) }}\n\
         u8 main() {{\n mut l := Tree::List(new [Tree])\n push(&mut l, Tree::Leaf(1))\n \
         mut n := new Node(new [Member])\n put(&mut *n, 1, l)\n 0\n}}"
    ));
    assert!(o.all_proven("push", RtKind::OwnershipCheck), "{:?}", o.reasons("push", RtKind::OwnershipCheck));
    assert!(o.all_proven("put", RtKind::OwnershipCheck), "{:?}", o.reasons("put", RtKind::OwnershipCheck));
}

/// The other side: a caller that passes a link into the tree it moves makes the regions of the two parameters one,
/// and the check stays in the callee (the call in `main` would make the node own itself).
#[test]
fn ownership_install_with_a_destination_inside_the_value_stays() {
    let o = run(&format!(
        "{DOCUMENT}u0 graft(&mut Tree t, &mut Tree q) {{\n match replace(t, Tree::Leaf(0)) {{\n \
         Tree::Obj(o) => {{ *q = Tree::Obj(o) }}\n other => {{ *t = other }}\n }}\n}}\n\
         u8 main() {{\n mut ms := new [Member]\n ms.push(Member(1, Tree::Leaf(1)))\n \
         mut root := Tree::Obj(new Node(ms))\n \
         match &mut root {{\n Tree::Obj(o) => {{ graft(&mut root, &mut o.members[0].value) }}\n _ => {{}}\n }}\n 0\n}}"
    ));
    assert!(!o.reasons("graft", RtKind::OwnershipCheck).is_empty());
}

/// A link created into the value before it is taken out is a holder of its region: installing through it stays
/// checked, in the function that built the tree as well.
#[test]
fn ownership_install_through_a_link_into_the_value_stays() {
    let o = run(&format!(
        "{DOCUMENT}u0 inner(&mut Tree t) {{\n mut ?&mut Tree slot = none\n match t {{\n \
         Tree::Obj(o) => {{ if o.members.len > 0 {{ slot = some(&mut o.members[0].value) }} }}\n _ => {{}}\n }}\n \
         old := replace(t, Tree::Leaf(0))\n if some(s) = slot {{ *s = old }}\n}}\n\
         u8 main() {{\n mut ms := new [Member]\n ms.push(Member(1, Tree::Leaf(1)))\n \
         mut root := Tree::Obj(new Node(ms))\n inner(&mut root)\n 0\n}}"
    ));
    assert!(!o.reasons("inner", RtKind::OwnershipCheck).is_empty());
}

/// A link stored in the object itself that points into what the object owns: the value taken out of the object is
/// installed through the stored link, which no holder of the function accounts for.
#[test]
fn ownership_install_through_a_stored_link_into_the_value_stays() {
    let o = run("enum Tree(Leaf(i64), Obj(*mut Node))\nstruct Node(?&mut Tree slot, Tree child, Tree other)\n\
         u0 tie(&mut Node p) {\n old := replace(&mut p.child, Tree::Leaf(0))\n if some(s) = p.slot { *s = old }\n}\n\
         u8 main() {\n n := new Node(none, Tree::Obj(new Node(none, Tree::Leaf(1), Tree::Leaf(2))), Tree::Leaf(3))\n \
         match &mut n.child {\n Tree::Obj(inner) => { n.slot = some(&mut inner.other) }\n _ => {}\n }\n \
         tie(&mut *n)\n 0\n}");
    assert!(!o.reasons("tie", RtKind::OwnershipCheck).is_empty());
    // the link is kept in another object (`heap`), or in a local that a callee is given with the value (`through`)
    let o = run("enum Tree(Leaf(i64), Obj(*mut Node))\nstruct Node(Tree child, Tree other)\nstruct Wrap(?&mut Tree slot)\n\
         u0 through(&mut Wrap w, Tree old) {\n if some(s) = w.slot { *s = old }\n}\n\
         u0 heap(u1 direct) {\n n := new Node(Tree::Obj(new Node(Tree::Leaf(1), Tree::Leaf(2))), Tree::Leaf(3))\n \
         w := new Wrap(none)\n match &mut n.child {\n Tree::Obj(inner) => { w.slot = some(&mut inner.other) }\n _ => {}\n }\n \
         old := replace(&mut n.child, Tree::Leaf(0))\n \
         if direct {\n if some(s) = w.slot { *s = old }\n } else {\n through(&mut *w, old)\n }\n}\n\
         u8 main() {\n heap(true)\n 0\n}");
    assert!(!o.reasons("heap", RtKind::OwnershipCheck).is_empty());
    assert!(!o.reasons("through", RtKind::OwnershipCheck).is_empty());
}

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

/// An access check between the two links of a `swap` only reads the view state: the values still stay in the
/// storage root they were in (the views of the match arms in `bump` make the checks stay in `drop_first`).
#[test]
fn ownership_swap_with_an_access_check_between_the_links() {
    let o = run("struct Member(i64 key, Tree value)\nenum Tree(Leaf(i64), Obj([Member]))\n\
         u0 bump(&mut Tree t) {\n match &mut *t {\n Obj(members) => { for m in &mut members { bump(&mut m.value) } },\n \
         _ => {},\n }\n}\n\
         u0 drop_first(&mut [Member] members) {\n last := members.len - 1\n \
         swap(&mut members[0], &mut members[last])\n discard members.pop()\n}\n\
         u8 main() {\n mut ms := new [Member]\n ms.push(Member(1, Tree::Leaf(1)))\n mut t := Tree::Obj(ms)\n \
         bump(&mut t)\n match &mut t { Obj(members) => drop_first(&mut members), _ => {} }\n 0\n}");
    assert!(!o.verdicts("drop_first", RtKind::AccessCheck).is_empty());
    assert!(o.all_proven("drop_first", RtKind::OwnershipCheck), "{:?}", o.reasons("drop_first", RtKind::OwnershipCheck));
}

/// A new object owns nothing that existed before it: it may take in owners moved out from below a link and be
/// installed below that link (splitting a block of a free list behind `b`), although a link to it escaped into its
/// successor.
#[test]
fn ownership_new_object_holding_an_owner_from_below_the_destination() {
    let main = exposing_main("split", "fn u0 (&mut Block, usize)");
    let o = run(&format!(
        "struct Block(usize size, ?*mut Block next, ?&mut Block prev)\n\
         u0 split(&mut Block b, usize size) {{\n \
         mut rest := new Block(b.size - size, none, some(b))\n \
         if some(mut after) = b.next {{\n after.prev = some(&mut *rest)\n rest.next = some(after)\n }}\n \
         b.next = some(rest)\n b.size = size\n}}\n{main}"
    ));
    assert!(o.all_proven("split", RtKind::OwnershipCheck), "{:?}", o.reasons("split", RtKind::OwnershipCheck));
}

/// The other side: a link made after the new objects existed points into `r`, and `x` takes in `r`: installing `x`
/// below the link would make `r` own `x`, which owns `r`. The check stays.
#[test]
fn ownership_new_object_holding_the_target_of_a_later_link_stays() {
    let o = run(&format!(
        "{NODE}u0 wrap() {{\n r := new Node(1, none)\n x := new Node(0, none)\n &mut Node b = &mut *r\n \
         x.next = some(r)\n b.next = some(x)\n}}\nu8 main() {{\n wrap()\n 0\n}}"
    ));
    assert!(!o.reasons("wrap", RtKind::OwnershipCheck).is_empty());
}

/// A link variable that is linked itself may be redirected through that link: `m` was `b`, and points into the
/// node taken from below `b` afterwards. What `m` was derived from says nothing about the link `r` read from it.
#[test]
fn ownership_link_redirected_through_a_link_keeps_its_check() {
    let assigned = "&mut &mut Node lm = &mut m\n *lm = &mut *x";
    let through_two_links = "mut lm := &mut m\n llm := &mut lm\n **llm = &mut *x";
    let replaced = "discard replace(&mut m, &mut *x)";
    let main = exposing_main("tie", "fn u0 (&mut Node)");
    for redirect in [assigned, through_two_links, replaced] {
        let o = run(&format!(
            "{NODE}u0 tie(&mut Node b) {{\n x := b.next else return\n mut &mut Node m = b\n {redirect}\n \
             &mut Node r = &mut *m\n r.next = some(x) }}\n{main}"
        ));
        assert!(!o.reasons("tie", RtKind::OwnershipCheck).is_empty(), "{redirect}");
    }
}
