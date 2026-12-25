//! Owner types with their own mutability: `*T` (read-only target) and `*mut T` (mutable target), freezing, and the
//! deep freeze of everything reached through a read-only owner (`docs/language-reference/src/types/indirection.md`).

use super::*;

/// A singly linked list whose nodes own their successors mutably.
const NODE: &str = "struct Node(i32 v, ?*mut Node next)\n";

#[test]
fn the_owner_type_decides_the_mutability_of_the_target() {
    ok(&format!("{POINT}u8 main() {{ *mut Point p = new Point(1, 2); p.x = 3; 0 }}"));
    ok(&format!("{POINT}u8 main() {{ mut *Point p = new Point(1, 2); p = new Point(3, 4); 0 }}"));
    ok(&format!("{POINT}u8 main() {{ mut *mut Point p = new Point(1, 2); p.x = 3; p = new Point(3, 4); 0 }}"));
    err(&format!("{POINT}u8 main() {{ mut *Point p = new Point(1, 2); p.x = 3; 0 }}"), "read-only owner `*Point`");
    err(&format!("{POINT}u8 main() {{ *Point p = new Point(1, 2); p = new Point(3, 4); 0 }}"), "not declared `mut`");
    // a field holding a `*mut T` gives write access to its target, also in an immutable variable
    ok(&format!("{POINT}struct Box(*mut Point p)\nu8 main() {{ b := Box(new Point(1, 2)); b.p.x = 3; 0 }}"));
}

#[test]
fn new_creates_a_mutable_owner_that_freezes_where_expected() {
    let t = ok_main("p := new 5\n*i32 q = new 6\n?*i32 r = new 7\n*i32 s = p");
    assert_eq!(local_ty(&t, "p"), "*mut i32");
    assert_eq!(local_ty(&t, "q"), "*i32");
    assert_eq!(local_ty(&t, "r"), "?*i32");
    assert!(has_coercion(&ok_main("p := new 5\n*i32 s = p"), Coercion::Freeze));
    ok_main("?*mut i32 a = new 1\n?*i32 b = a");
    err_main("*i32 a = new 1\n*mut i32 b = a", "a read-only owner `*T` never becomes mutable again");
    err_main("?*i32 a = new 1\n?*mut i32 b = a", "mismatched types");
}

#[test]
fn owner_mutability_is_invariant_inside_other_types() {
    let note = "only an owner value converts from `*mut T` to `*T`";
    err_main("mut m := new 1\n&mut *i32 r = &mut m", note);
    err_main("[*mut i32] a = new [new 1]\n[*i32] b = a", note);
    err_main("[*mut i32] a = new [new 1]\n[]*i32 s = a[..]", note);
}

#[test]
fn everything_reached_through_a_read_only_owner_is_frozen() {
    let list = "*Node l = new Node(1, some(new Node(2, none)))";
    err(&format!("{NODE}u8 main() {{ {list}\n l.next?!.v = 3\n 0 }}"), "reached through the read-only owner `*Node`");
    err(&format!("{NODE}u8 main() {{ {list}\n &mut Node n = l.next?!\n 0 }}"), "mismatched types");
    err(&format!("{NODE}u8 main() {{ {list}\n if some(n) = &mut l.next {{ }}\n 0 }}"), "cannot create a mutable link");
    // links into a frozen value only read
    let t = ok(&format!("{NODE}u8 main() {{ {list}\n if some(n) = &l.next {{ }}\n &Node r = l.next?!\n 0 }}"));
    assert_eq!(local_ty(&t, "n"), "&struct");
    // the freeze is deep through links too: a `&mut` field of a frozen value only reads
    let src = "struct C(&mut i32 r)\nu8 main() { mut x := 1\n *C c = new C(&mut x)\n *c.r = 2\n 0 }";
    err(src, "link field `r`");
    // the frozen owner can still be replaced as a whole, if its own place is mutable
    ok(&format!("{NODE}u8 main() {{ mut *Node l = new Node(1, none)\n l = new Node(2, none)\n 0 }}"));
}

#[test]
fn owners_behind_links_keep_their_type() {
    let holder = format!("{POINT}struct H(*Point ro, *mut Point rw)\n");
    ok(&format!("{holder}u0 f(&mut H h) {{ h.rw.x = 1 }}\nu8 main() {{ 0 }}"));
    err(&format!("{holder}u0 f(&mut H h) {{ h.ro.x = 1 }}\nu8 main() {{ 0 }}"), "read-only owner `*Point`");
    // through an immutable link, every owner is frozen
    err(&format!("{holder}u0 f(&H h) {{ h.rw.x = 1 }}\nu8 main() {{ 0 }}"), "reached through the immutable link `&H`");
    // a read-only owner bound through a mutable link is bound as an immutable link
    let t = ok(&format!(
        "{POINT}enum E(A(*Point p), B)\nu8 main() {{ mut e := E::A(new Point(1, 2))\n &mut E r = &mut e\n \
         match *r {{ E::A(p) => {{ }}, E::B => {{ }} }}\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "p"), "&struct");
}

#[test]
fn parts_moved_out_of_a_frozen_value_stay_frozen() {
    let list = "*Node l = new Node(1, some(new Node(2, none)))";
    let t = ok(&format!("{NODE}u8 main() {{ {list}\n x := l.next\n 0 }}"));
    assert_eq!(local_ty(&t, "x"), "?*struct");
    let t = ok(&format!("{NODE}u8 main() {{ {list}\n v, n := *l\n 0 }}"));
    assert_eq!(local_ty(&t, "n"), "?*struct");
    let t = ok(&format!("{NODE}u8 main() {{ {list}\n if some(n) = l.next {{ }}\n 0 }}"));
    assert_eq!(local_ty(&t, "n"), "*struct");
    let t = ok(&format!(
        "{NODE}struct Bag([*mut Node] items)\nu8 main() {{ *Bag b = new Bag(new [*mut Node])\n for n in b.items {{ }}\n 0 }}"
    ));
    assert_eq!(local_ty(&t, "n"), "*struct");
    err(&format!("{NODE}u8 main() {{ {list}\n x := l.next\n x?!.v = 2\n 0 }}"), "read-only owner `*Node`");
    // the parts of a value that is not frozen keep their types
    let t = ok(&format!("{NODE}u8 main() {{ l := new Node(1, none)\n x := l.next\n 0 }}"));
    assert_eq!(local_ty(&t, "x"), "?*mut struct");
}

#[test]
fn generic_calls_freeze_inferred_owner_arguments_for_the_expected_type() {
    let pair = "struct Pair[A, B](A a, B b)\n";
    let t = ok(&format!("{pair}u8 main() {{ Pair[u8, *i32] p = Pair(7, new 40)\n q := Pair(7, new 40)\n 0 }}"));
    assert_eq!(local_ty(&t, "q"), "struct");
    ok(&format!("{pair}T id[T](T x) {{ x }}\nu8 main() {{ *i32 a = id(new 1)\n 0 }}"));
}

/// D244: an owner of shared storage gives write access (through its lock) iff it is `*mut sync T`.
#[test]
fn shared_owners_carry_the_capability() {
    ok_main("*mut sync i32 s = new 1\nlock *s as mut v { v += 1 }");
    err_main("*sync i32 s = new 1\nlock *s as mut v { v += 1 }", "it is reached through the read-only `*sync i32`");
    // shared storage is written through its lock, also inside a frozen value
    ok("struct Acc(i64 balance)\nstruct Bank(*mut sync Acc a)\n\
        u8 main() { *Bank b = new Bank(new Acc(1))\n lock *b.a as mut w { w.balance += 1 }\n 0 }");
}

#[test]
fn errors_on_frozen_places_label_the_read_only_owner() {
    let src = format!("{NODE}u8 main() {{\n *Node l = new Node(1, none)\n l.v = 2\n 0 }}");
    let d = error_with(&src, "cannot assign to this place: it is the target of the read-only owner `*Node`");
    assert_eq!(d.labels_by_line(&src), vec!["4: this owner has the read-only type `*Node`", "3: `l` is declared here"]);
    assert_eq!(d.hints(), vec!["give the owner the type `*mut Node` to change its target"]);
    let src = format!("{NODE}struct List(?*Node head)\nu0 f(&mut List l) {{\n l.head?!.v = 2 }}\nu8 main() {{ 0 }}");
    let d = error_with(&src, "cannot assign to this place");
    assert_eq!(
        d.labels_by_line(&src),
        vec!["4: this owner has the read-only type `*Node`", "2: the field `head` is declared here"]
    );
    let src = format!("{NODE}u8 main() {{\n *Node l = new Node(1, none)\n &mut Node r = l\n 0 }}");
    let d = error_with(&src, "mismatched types");
    assert!(d.notes.iter().any(|n| n.contains("a read-only owner `*T` gives only immutable links")), "{:?}", d.notes);
}

#[test]
fn the_freeze_is_deep_through_mutable_links() {
    let holder = "@copy struct H(&mut i32 r, []mut i32 s)\n";
    let f = |body: &str| format!("{holder}u0 f(&H h) {{ {body} }}\nu8 main() {{ 0 }}");
    err(&f("*h.r = 1"), "it is reached through the link field `r`, which only reads in a frozen value");
    err(&f("h.s[0] = 1"), "link field `s`");
    err(&f("&mut i32 m = h.r"), "the link is read from a frozen value");
    // a link copied out of a frozen value only reads
    let new_h = "mut x := 1\n mut a := [1, 2]\n *H h = new H(&mut x, a[..])";
    let t = ok(&format!("{holder}u8 main() {{ {new_h}\n l := h.r\n 0 }}"));
    assert_eq!(local_ty(&t, "l"), "&i32");
    let t = ok(&format!("{holder}u8 main() {{ {new_h}\n r, s := *h\n 0 }}"));
    assert_eq!((local_ty(&t, "r"), local_ty(&t, "s")), ("&i32".to_string(), "[]i32".to_string()));
    // also behind a mutable link reached from a frozen value
    err(
        "struct N(i32 v)\nstruct L(&mut N n)\nu0 f(&L l) { l.n.v = 1 }\nu8 main() { 0 }",
        "link field `n`",
    );
    // shared-mutable storage stays writable through its lock
    ok("struct A(i64 b)\nstruct S(&mut sync A a)\n\
        u0 f(&S s) { lock *s.a as mut w { w.b += 1 } }\nu8 main() { 0 }");
}

#[test]
fn writes_through_frozen_link_fields_label_the_field_and_the_freezing_value() {
    let src = "@copy struct H(&mut i32 r)\nu0 f(&H h) {\n *h.r = 1 }\nu8 main() { 0 }";
    let d = error_with(src, "cannot assign to this place");
    assert_eq!(
        d.labels_by_line(src),
        vec![
            "1: the field `r` is declared here with a mutable link type",
            "3: this freezes the value: it has the type `&H`"
        ]
    );
    assert!(d.hints()[0].contains("also through its `&mut` fields"), "{:?}", d.hints());
}
