//! Header layouts: the metadata fields the header of the heap roots of each type holds.

use super::*;
use crate::datastructures::layout::HeaderLayout::{self, Count, Full, Parent, Views};

/// The heap root types with less than the full header and their layouts: `T` for objects, `[E]` for element
/// storage.
fn layouts(o: &Out) -> Vec<(String, HeaderLayout)> {
    let tcx = TyCx { program: &o.program, typed: &o.typed };
    let h = &o.hbc.headers;
    let objects = h.objects().map(|(t, l)| (tcx.ty_str(t), l));
    objects.chain(h.buffer_elems().map(|(t, l)| (format!("[{}]", tcx.ty_str(t)), l))).collect()
}

/// The layout of the heap root type `name` (types that are not listed have the full header).
fn layout(o: &Out, name: &str) -> HeaderLayout {
    layouts(o).into_iter().find(|(n, _)| n == name).map_or(Full, |(_, l)| l)
}

/// Whether roots of the type `name` have no header.
fn has(o: &Out, name: &str) -> bool {
    layout(o, name) == HeaderLayout::None
}

/// A tree that is built and destroyed without any link into it.
const TREE: &str = "@affine struct Tree(?*Tree l, ?*Tree r)\n\
    *Tree build(u32 d) { if d == 0 { return new Tree(none, none) }\n\
    new Tree(some(build(d - 1)), some(build(d - 1))) }\n";

#[test]
fn objects_without_remaining_operations_lose_their_header() {
    let o = run(&format!("{TREE}u8 main() {{ t := build(3)\n 0 }}"));
    assert!(has(&o, "Tree"), "{:?}", layouts(&o));
}

#[test]
fn full_mode_keeps_every_header_full() {
    let o = run_in_mode(&format!("{TREE}u8 main() {{ t := build(3)\n 0 }}"), HbcMode::Full);
    assert!(layouts(&o).is_empty(), "{:?}", layouts(&o));
}

#[test]
fn objects_inspected_by_a_lifetime_check_keep_the_count() {
    // `f` destroys a `Node` while the link `y` into another one is live: the check on `Node` roots stays
    let o = run(&format!(
        "{NODE}u0 f(&mut Node x, &Node y) {{ x.next = none\n i32 k = y.v }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n f(&mut *a, &*a.next?!)\n 0 }}"
    ));
    assert!(o.verdicts("f", RtKind::LifetimeCheck).iter().any(|v| *v != Verdict::Proven));
    assert_eq!(layout(&o, "Node"), Count, "{:?}", layouts(&o));
}

#[test]
fn views_through_links_keep_the_view_state() {
    // the view of the `lock` block on `*n` is registered in the header of whatever root `n` links into
    let o = run(&format!(
        "{NODE}u0 touch(&mut Node m) {{ m.v += 1 }}\n\
         u0 f(&mut Node n, &mut Node m) {{ lock *n as mut x {{ touch(m)\n x.v += 1 }} }}\n\
         u8 main() {{ mut a := new Node(1, none)\n mut b := new Node(2, none)\n f(&mut *a, &mut *b)\n 0 }}"
    ));
    assert!(!o.all_proven("f", RtKind::ViewRegistration));
    assert_eq!(layout(&o, "Node"), Views, "{:?}", layouts(&o));
}

#[test]
fn fields_moved_out_through_links_keep_the_full_header() {
    let o = run("copy struct Leaf(i32 x)\n@affine struct Box(*Leaf leaf)\n\
         *Leaf steal(&mut Box b) { b.leaf }\nu0 give(&mut Box b, *Leaf l) { b.leaf = l }\n\
         u8 main() { mut b := new Box(new Leaf(1))\n l := steal(&mut *b)\n give(&mut *b, l)\n 0 }");
    assert!(!o.all_proven("steal", RtKind::AvailabilityUpdate));
    assert_eq!(layout(&o, "Box"), Full, "{:?}", layouts(&o));
    assert!(has(&o, "Leaf"), "{:?}", layouts(&o));
}

#[test]
fn uncounted_roots_of_a_checked_group_lose_their_header() {
    // the group destroyed in `f` also owns a `Leaf`, but no link ever points into a `Leaf`
    let o = run("copy struct Leaf(i32 x)\n@affine struct N(i32 v, ?*N next, ?*Leaf leaf)\n\
         u0 f(&mut N x, &N y) { x.next = none\n i32 k = y.v }\n\
         u8 main() { mut a := new N(1, some(new N(2, none, some(new Leaf(3)))), none)\n f(&mut *a, &*a.next?!)\n 0 }");
    assert!(!has(&o, "N"), "{:?}", layouts(&o));
    assert!(has(&o, "Leaf"), "{:?}", layouts(&o));
}

#[test]
fn ownership_operations_keep_the_headers_of_the_whole_tree() {
    // the `O` check in `link` walks the ancestors of `from`: `Node`, and `List`, which can own a `Node`; the
    // unrelated `Leaf` is in no ownership tree with them
    let o = run(&format!(
        "{NODE}@affine struct List(?*Node head)\ncopy struct Leaf(i32 x)\n\
         u0 link(&mut Node from, *Node to) {{ from.next = some(to) }}\n\
         u8 main() {{ mut l := new List(some(new Node(1, none)))\n link(&mut *l.head?!, new Node(2, none))\n\
         leaf := new Leaf(1)\n 0 }}"
    ));
    assert!(!o.all_proven("link", RtKind::OwnershipCheck));
    assert_eq!((layout(&o, "Node"), layout(&o, "List")), (Parent, Parent), "{:?}", layouts(&o));
    assert!(has(&o, "Leaf"), "{:?}", layouts(&o));
}

#[test]
fn element_storage_loses_its_header_unless_a_relocation_check_remains() {
    let o = run("u8 main() { mut b := new [i32]\n b.push(1)\n b.push(2)\n 0 }");
    assert!(has(&o, "[i32]"), "{:?}", layouts(&o));
    // a slice of the array is stored in a heap object while the array grows
    let o = run("copy struct Keep([]i32 s)\nu0 grow(&mut [i32] b, &Keep k) { b.push(k.s[0]) }\n\
         u8 main() { mut b := new [i32]\n b.push(1)\n k := new Keep(b[..])\n grow(&mut b, &*k)\n 0 }");
    assert!(!o.all_proven("grow", RtKind::RelocationCheck));
    assert_eq!(layout(&o, "[i32]"), Count, "{:?}", layouts(&o));
}

#[test]
fn instances_of_generic_types_are_decided_separately() {
    let o = run_monomorphized(&format!(
        "@affine struct Box[T](T v)\n{NODE}u0 f(&mut Node x, &Node y) {{ x.next = none\n i32 k = y.v }}\n\
         u8 main() {{ a := new Box[i32](1)\n mut n := new Node(1, some(new Node(2, none)))\n\
         b := new Box[*Node](new Node(3, none))\n f(&mut *n, &*n.next?!)\n 0 }}"
    ));
    assert!(has(&o, "Box[i32]"), "{:?}", layouts(&o));
    assert_eq!(layout(&o, "Node"), Count, "{:?}", layouts(&o));
}

#[test]
fn programs_with_contexts_keep_every_header_full() {
    let o = run(&format!("{TREE}u8 main() {{ t := build(3)\n p := context {{ 1 }}\n i32 r = Promise::join(p)\n 0 }}"));
    assert!(layouts(&o).is_empty(), "{:?}", layouts(&o));
}

#[test]
fn shared_mutable_objects_keep_the_full_header() {
    let o = run(&format!(
        "{TREE}copy struct Counter(i64 n)\n\
         u8 main() {{ t := build(1)\n *smu Counter c = new Counter(0)\n lock *c as mut v {{ v.n += 1 }}\n 0 }}"
    ));
    assert_eq!(layouts(&o), [("Tree".to_string(), HeaderLayout::None)]);
}
