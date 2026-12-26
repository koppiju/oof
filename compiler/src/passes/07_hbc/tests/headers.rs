//! Header layouts: the metadata fields the header of the heap roots of each type holds.

use super::*;
use crate::datastructures::instrumentation::OwnershipRepr;
use crate::datastructures::layout::HeaderLayout::{self, Count, Full, Views};

/// The heap root types with less than the full header and their layouts: `T` for objects, `[E]` for element
/// storage.
fn layouts(o: &Out) -> Vec<(String, HeaderLayout)> {
    let tcx = TyCx::new(&o.program, &o.typed);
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
const TREE: &str = "struct Tree(?*mut Tree l, ?*mut Tree r)\n\
    *mut Tree build(u32 d) { if d == 0 { return new Tree(none, none) }\n\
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
fn uncounted_roots_of_a_checked_group_lose_their_header() {
    // the group destroyed in `f` also owns a `Leaf`, but no link ever points into a `Leaf`
    let o = run("@copy struct Leaf(i32 x)\nstruct N(i32 v, ?*N next, ?*Leaf leaf)\n\
         u0 f(&mut N x, &N y) { x.next = none\n i32 k = y.v }\n\
         u8 main() { mut a := new N(1, some(new N(2, none, some(new Leaf(3)))), none)\n f(&mut *a, &*a.next?!)\n 0 }");
    assert!(!has(&o, "N"), "{:?}", layouts(&o));
    assert!(has(&o, "Leaf"), "{:?}", layouts(&o));
}

#[test]
fn ownership_operations_keep_the_headers_of_the_whole_tree() {
    // with ownership parents, the `O` check in `link` walks the ancestors of `from`: `Node`, and `List`, which can
    // own a `Node`; the unrelated `Leaf` is in no ownership tree with them (code the compiler does not see may call
    // `link`: memory is reinterpreted as a pointer to a function of its type)
    let parents = super::super::Settings { ownership_repr: OwnershipRepr::Parent, ..HbcMode::Optimized.into() };
    let o = run_with(&format!(
        "{NODE}struct List(?*mut Node head)\n@copy struct Leaf(i32 x)\n\
         u0 link(&mut Node from, *mut Node to) {{ from.next = some(to) }}\n\
         extern \"C\" {{ #mut u8 malloc(usize n) }}\n\
         u8 main() {{ mut l := new List(some(new Node(1, none)))\n link(&mut *l.head?!, new Node(2, none))\n\
         leaf := new Leaf(1)\n discard link\n discard unsafe malloc(8) as #mut fn u0 (&mut Node, *mut Node)\n 0 }}"
    ), parents);
    assert!(!o.all_proven("link", RtKind::OwnershipCheck));
    assert_eq!((layout(&o, "Node"), layout(&o, "List")), (Full, Full), "{:?}", layouts(&o));
    assert!(has(&o, "Leaf"), "{:?}", layouts(&o));
}

#[test]
fn element_storage_loses_its_header_unless_a_relocation_check_remains() {
    let o = run("u8 main() { mut b := new [i32]\n b.push(1)\n b.push(2)\n 0 }");
    assert!(has(&o, "[i32]"), "{:?}", layouts(&o));
    // a slice of the array is stored in a heap object while the array grows
    let o = run("@copy struct Keep([]i32 s)\nu0 grow(&mut [i32] b, &Keep k) { b.push(k.s[0]) }\n\
         u8 main() { mut b := new [i32]\n b.push(1)\n k := new Keep(b[..])\n grow(&mut b, &*k)\n 0 }");
    assert!(!o.all_proven("grow", RtKind::RelocationCheck));
    assert_eq!(layout(&o, "[i32]"), Count, "{:?}", layouts(&o));
}

#[test]
fn instances_of_generic_types_are_decided_separately() {
    let o = run(&format!(
        "struct Box[T](T v)\n{NODE}u0 f(&mut Node x, &Node y) {{ x.next = none\n i32 k = y.v }}\n\
         u8 main() {{ a := new Box[i32](1)\n mut n := new Node(1, some(new Node(2, none)))\n\
         b := new Box[*mut Node](new Node(3, none))\n f(&mut *n, &*n.next?!)\n 0 }}"
    ));
    assert!(has(&o, "Box[i32]"), "{:?}", layouts(&o));
    assert_eq!(layout(&o, "Node"), Count, "{:?}", layouts(&o));
}

#[test]
fn programs_with_contexts_keep_every_header_full() {
    let o = run(&format!("{TREE}u8 main() {{ t := build(3)\n p := thread::spawn {{ 1 }}\n i32 r = Future::join(p)\n 0 }}"));
    assert!(layouts(&o).is_empty(), "{:?}", layouts(&o));
}

#[test]
fn shared_mutable_objects_keep_the_full_header() {
    let o = run(&format!(
        "{TREE}@copy struct Counter(i64 n)\n\
         u8 main() {{ t := build(1)\n *mut sync Counter c = new Counter(0)\n lock *c as mut v {{ v.n += 1 }}\n 0 }}"
    ));
    assert_eq!(layout(&o, "Tree"), HeaderLayout::None, "{:?}", layouts(&o));
    assert_eq!(layout(&o, "Counter"), Full, "{:?}", layouts(&o));
}

/// A program whose only object is an `A`, handed to a function that views a `B` by `reinterpret` (statements that make a
/// `#mut B p` of the `#mut A a`).
fn reinterpreting(reinterpret: &str) -> Out {
    run(&format!(
        "struct A(i64 v)\nstruct B(i64 v)\nextern \"C\" {{ #mut B as_b(#mut A a)\n u0 keep(#mut A a)\n \
         #mut B kept()\n usize kept_address()\n #mut u8 malloc(usize n)\n \
         @noescape u0 look(#mut A a)\n @noescape #mut B find(#mut A a) }}\n\
         struct Number(usize a)\nstruct Pointer(#mut B p)\n\
         u0 back(#mut B p) {{ unsafe (*p).v = 1 }}\n\
         u0 touch(&mut B m) {{ m.v += 1 }}\n\
         u0 f(&mut B n, &mut B m) {{ lock *n as mut x {{ touch(m)\n x.v += 1 }} }}\n\
         u8 main() {{ mut o := new A(1)\n mut b := B(1)\n mut a := &mut *o as #mut A\n {reinterpret}\n\
         unsafe {{ f(&mut *p, &mut *p) }}\n 0 }}"
    ))
}

#[test]
fn storage_that_unsafe_code_reinterprets_keeps_its_header() {
    for reinterpret in [
        "#mut B p = a as #mut B",
        "#mut u8 bytes = a as #mut u8\n #mut B p = bytes as #mut B",
        "usize address = a as usize\n #mut B p = address as #mut B",
        "#mut #mut B q = &mut a as #mut #mut A as #mut #mut B\n #mut B p = unsafe *q",
        "#mut B p = unsafe as_b(a)",
        "unsafe keep(a)\n #mut B p = unsafe kept()",
        "unsafe keep(a)\n #mut B p = unsafe kept_address() as #mut B",
        "#mut A zero = 0usize as #mut A\n isize d = a - zero\n #mut B p = (zero + d) as #mut B",
        "#mut i64 first = a as #mut i64\n unsafe *(first + 0) = 1\n #mut B p = &mut b as #mut B",
        "#mut B p = unsafe find(a)",
        "discard unsafe malloc(8) as #mut fn u0 (#mut B)\n discard back\n unsafe look(a)\n \
         #mut B p = &mut b as #mut B",
        "mut n := Number(a as usize)\n q := &mut n as #mut Number as #mut Pointer\n #mut B p = unsafe (*q).p",
    ] {
        let o = reinterpreting(reinterpret);
        assert_eq!(layout(&o, "A"), Full, "{reinterpret}: {:?}", layouts(&o));
    }
}

#[test]
fn storage_whose_raw_pointers_keep_their_type_loses_its_header() {
    for harmless in [
        "unsafe look(a)",
        "q := a\n discard q == a\n unsafe (*q).v = 3",
        "unsafe *(a as #mut i64) = 1",
        "unsafe (*(a + 0)).v = 1",
    ] {
        let o = reinterpreting(&format!("{harmless}\n #mut B p = &mut b as #mut B"));
        assert!(has(&o, "A"), "{harmless}: {:?}", layouts(&o));
    }
}

/// The names of the start root types.
fn start_roots(o: &Out) -> Vec<String> {
    let tcx = TyCx::new(&o.program, &o.typed);
    o.hbc.headers.start_roots().map(|t| tcx.ty_str(t)).collect()
}

/// A list whose nodes are linked as whole objects (`List.tail`), destroyed while it may be linked.
const LINKED: &str = "struct Node(i64 v, ?*mut Node next)\n\
    struct List(?*mut Node head, ?&mut Node tail)\n\
    u0 fill(&mut List l) { l.head = some(new Node(1, none))\n if some(h) = &mut l.head { l.tail = some(&mut *h) } }\n";

/// Runs `src` without the inferred object invariants, which would prove the checks of [`LINKED`] and leave its
/// nodes without a count.
fn run_counted(src: &str) -> Out {
    run_with(src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) })
}

#[test]
fn objects_linked_only_as_a_whole_are_start_roots() {
    let o = run_counted(&format!("{LINKED}u8 main() {{ mut x := List(none, none)\n fill(&mut x)\n x.tail = none\n x.head = none\n 0 }}"));
    assert_eq!(layout(&o, "Node"), Count, "{:?}", layouts(&o));
    assert_eq!(start_roots(&o), ["Node"]);
    assert_eq!(start_links(&o), ["Node"]);
}

/// The names of the start link types (typed count updates).
fn start_links(o: &Out) -> Vec<String> {
    let tcx = TyCx::new(&o.program, &o.typed);
    o.hbc.headers.start_links().map(|t| tcx.ty_str(t)).collect()
}

#[test]
fn a_counted_link_to_a_variable_keeps_the_lookup() {
    // `x.tail` links the local node `n` once: the nodes stay start roots (nothing points inside one), but a link
    // to a `Node` may point to a variable, so its count update looks the address up
    let o = run_counted(&format!(
        "{LINKED}u8 main() {{ mut x := List(none, none)\n fill(&mut x)\n mut n := Node(2, none)\n \
         x.tail = some(&mut n)\n x.tail = none\n x.head = none\n 0 }}"
    ));
    assert_eq!(start_roots(&o), ["Node"]);
    assert!(start_links(&o).is_empty(), "{:?}", start_links(&o));
}

#[test]
fn a_counted_link_to_an_inline_value_keeps_the_lookup() {
    // `Box.node` is a node stored inline in another heap object: a link to it has the target type `Node` and
    // points inside a `Box`
    let o = run_counted(&format!(
        "{LINKED}struct Box(Node node)\n\
         u8 main() {{ mut x := List(none, none)\n fill(&mut x)\n mut b := new Box(Node(3, none))\n \
         x.tail = some(&mut b.node)\n x.tail = none\n x.head = none\n 0 }}"
    ));
    assert!(start_roots(&o).contains(&"Node".to_string()), "{:?}", start_roots(&o));
    assert!(start_links(&o).is_empty(), "{:?}", start_links(&o));
}

#[test]
fn a_link_from_c_keeps_the_lookup() {
    // the node of `find_node` comes from C: neither its address nor its registration is known
    let o = run_counted(&format!(
        "{LINKED}extern \"C\" {{ #mut Node find_node() }}\n\
         u8 main() {{ mut x := List(none, none)\n fill(&mut x)\n unsafe {{ x.tail = some(&mut *find_node()) }}\n \
         x.tail = none\n x.head = none\n 0 }}"
    ));
    assert!(start_links(&o).is_empty(), "{:?}", start_links(&o));
}

#[test]
fn a_counted_link_into_an_object_keeps_it_registered() {
    // `Cell.at` stores a link to the field `v` of a node: a counted link that points inside the object
    let o = run_counted(&format!(
        "{LINKED}struct Cell(?&mut i64 at)\n\
         u8 main() {{ mut x := List(none, none)\n fill(&mut x)\n mut c := new Cell(none)\n \
         if some(h) = &mut x.head {{ c.at = some(&mut h.v) }}\n c.at = none\n x.tail = none\n x.head = none\n 0 }}"
    ));
    assert_eq!(layout(&o, "Node"), Count, "{:?}", layouts(&o));
    assert!(start_roots(&o).is_empty(), "{:?}", start_roots(&o));
}

#[test]
fn headers_have_no_start_roots() {
    let settings = super::super::Settings {
        metadata: crate::datastructures::layout::Metadata::Header,
        object_invariants: false,
        ..super::per_analysis(HbcMode::Optimized)
    };
    let o = run_with(
        &format!("{LINKED}u8 main() {{ mut x := List(none, none)\n fill(&mut x)\n x.tail = none\n x.head = none\n 0 }}"),
        settings,
    );
    assert!(start_roots(&o).is_empty());
    assert!(start_links(&o).is_empty());
}
