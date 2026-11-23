//! Header elision: the heap root types whose roots need no metadata header.

use super::*;

/// The names of the heap root types without header: `T` for objects, `[E]` for element storage.
fn headerless(o: &Out) -> Vec<String> {
    let tcx = TyCx { program: &o.program, typed: &o.typed };
    let h = &o.hbc.headerless;
    h.objects().map(|t| tcx.ty_str(t)).chain(h.buffer_elems().map(|t| format!("[{}]", tcx.ty_str(t)))).collect()
}

fn has(o: &Out, name: &str) -> bool {
    headerless(o).iter().any(|n| n == name)
}

/// A tree that is built and destroyed without any link into it.
const TREE: &str = "class Tree(?*Tree l, ?*Tree r)\n\
    *Tree build(u32 d) { if d == 0 { return new Tree(none, none) }\n\
    new Tree(some(build(d - 1)), some(build(d - 1))) }\n";

#[test]
fn objects_without_remaining_operations_lose_their_header() {
    let o = run(&format!("{TREE}u8 main() {{ t := build(3)\n 0 }}"));
    assert!(has(&o, "Tree"), "{:?}", headerless(&o));
}

#[test]
fn full_mode_keeps_every_header() {
    let o = run_in_mode(&format!("{TREE}u8 main() {{ t := build(3)\n 0 }}"), HbcMode::Full);
    assert!(headerless(&o).is_empty(), "{:?}", headerless(&o));
}

#[test]
fn objects_inspected_by_a_lifetime_check_keep_their_header() {
    // `f` destroys a `Node` while the link `y` into another one is live: the check on `Node` roots stays
    let o = run(&format!(
        "{NODE}u0 f(&mut Node x, &Node y) {{ x.next = none\n i32 k = y.v }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n f(&mut *a, &*a.next?!)\n 0 }}"
    ));
    assert!(o.verdicts("f", RtKind::LifetimeCheck).iter().any(|v| *v != Verdict::Proven));
    assert!(!has(&o, "Node"), "{:?}", headerless(&o));
}

#[test]
fn uncounted_roots_of_a_checked_group_lose_their_header() {
    // the group destroyed in `f` also owns a `Leaf`, but no link ever points into a `Leaf`
    let o = run("struct Leaf(i32 x)\nclass N(i32 v, ?*N next, ?*Leaf leaf)\n\
         u0 f(&mut N x, &N y) { x.next = none\n i32 k = y.v }\n\
         u8 main() { mut a := new N(1, some(new N(2, none, some(new Leaf(3)))), none)\n f(&mut *a, &*a.next?!)\n 0 }");
    assert!(!has(&o, "N"), "{:?}", headerless(&o));
    assert!(has(&o, "Leaf"), "{:?}", headerless(&o));
}

#[test]
fn ownership_operations_keep_the_headers_of_the_whole_tree() {
    // the `O` check in `link` walks the ancestors of `from`: `Node`, and `List`, which can own a `Node`; the
    // unrelated `Leaf` is in no ownership tree with them
    let o = run(&format!(
        "{NODE}class List(?*Node head)\nstruct Leaf(i32 x)\n\
         u0 link(&mut Node from, *Node to) {{ from.next = some(to) }}\n\
         u8 main() {{ mut l := new List(some(new Node(1, none)))\n link(&mut *l.head?!, new Node(2, none))\n\
         leaf := new Leaf(1)\n 0 }}"
    ));
    assert!(!o.all_proven("link", RtKind::OwnershipCheck));
    assert!(!has(&o, "Node") && !has(&o, "List"), "{:?}", headerless(&o));
    assert!(has(&o, "Leaf"), "{:?}", headerless(&o));
}

#[test]
fn element_storage_loses_its_header_unless_a_relocation_check_remains() {
    let o = run("u8 main() { mut b := new [i32]\n b.push(1)\n b.push(2)\n 0 }");
    assert!(has(&o, "[i32]"), "{:?}", headerless(&o));
    // a slice of the array is stored in a heap object while the array grows
    let o = run("struct Keep([]i32 s)\nu0 grow(&mut [i32] b, &Keep k) { b.push(k.s[0]) }\n\
         u8 main() { mut b := new [i32]\n b.push(1)\n k := new Keep(b[..])\n grow(&mut b, &*k)\n 0 }");
    assert!(!o.all_proven("grow", RtKind::RelocationCheck));
    assert!(!has(&o, "[i32]"), "{:?}", headerless(&o));
}

#[test]
fn instances_of_generic_types_are_decided_separately() {
    let o = run_monomorphized(&format!(
        "class Box[T](T v)\n{NODE}u0 f(&mut Node x, &Node y) {{ x.next = none\n i32 k = y.v }}\n\
         u8 main() {{ a := new Box[i32](1)\n mut n := new Node(1, some(new Node(2, none)))\n\
         b := new Box[*Node](new Node(3, none))\n f(&mut *n, &*n.next?!)\n 0 }}"
    ));
    assert!(has(&o, "Box[i32]"), "{:?}", headerless(&o));
    assert!(!has(&o, "Node"), "{:?}", headerless(&o));
}

#[test]
fn programs_with_contexts_keep_every_header() {
    let o = run(&format!("{TREE}u8 main() {{ t := build(3)\n p := context {{ 1 }}\n i32 r = Promise::join(p)\n 0 }}"));
    assert!(headerless(&o).is_empty(), "{:?}", headerless(&o));
}

#[test]
fn shared_mutable_objects_keep_their_header() {
    let o = run(&format!(
        "{TREE}struct Counter(i64 n)\n\
         u8 main() {{ t := build(1)\n *smu Counter c = new Counter(0)\n lock *c as mut v {{ v.n += 1 }}\n 0 }}"
    ));
    assert!(has(&o, "Tree"), "{:?}", headerless(&o));
    assert_eq!(headerless(&o).len(), 1, "{:?}", headerless(&o));
}
