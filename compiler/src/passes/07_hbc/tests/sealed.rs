//! Sealed regions (`lifetime::regions::sealed`): isolation checks (`T`) of values that store links into themselves.

use super::*;

/// A doubly linked list: `prev` and `tail` link into the nodes the list owns.
const LIST: &str = "struct Node(i32 value, ?*Node next, ?&mut Node prev)\n\
    struct List(?*Node head, ?&mut Node tail, usize len)\n\
    impl List {\n \
    List empty() { List(none, none, 0) }\n \
    u0 mut.push_back(i32 value) {\n  mut node := new Node(value, none, this.tail)\n  \
    &mut Node new_tail = &mut *node\n  \
    if some(t) = this.tail { t.next = some(node) } else { this.head = some(node) }\n  \
    this.tail = some(new_tail)\n  this.len += 1 }\n \
    u0 mut.fill(i32 n) { for i in 1..=n { this.push_back(i) } }\n \
    List range(i32 n) {\n  mut l := List::empty()\n  l.fill(n)\n  l }\n \
    ?&Node .last() { this.tail }\n \
    u0 mut.borrow_tail(&mut List other) { this.tail = other.tail }\n \
    ?*Node mut.take_head() { replace(&mut this.head, none) }\n \
    u0 mut.remember() { if some(t) = this.tail { seen = some(&*t) } }\n \
    i64 .sum() {\n  mut i64 s = 0\n  mut ?&Node cur = this.tail\n  \
    while some(n) = cur { s += n.value\n   cur = n.prev }\n  s }\n\
    }\n\
    @tls mut ?&Node seen = none\n";

/// The checks of a program with the list declarations in front of it.
fn list_program(rest: &str) -> Out {
    run(&[LIST, rest].concat())
}

/// The checks of a `main` that starts with `setup` and then moves the list `l` into a context (after the list
/// declarations and the functions `items`).
fn moving(items: &str, setup: &str) -> Out {
    let moved = "p := thread::spawn { mut x := l\n x.sum() }\n i64 r = Future::join(p)\n 0 }";
    list_program(&[items, "u8 main() { ", setup, "\n ", moved].concat())
}

#[test]
fn a_list_built_by_sealing_methods_is_isolated() {
    let o = moving("", "mut l := List::empty()\n for i in 1..=9 { l.push_back(i) }");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // a method that passes `this` on to a sealing method seals it too; reading methods leave it alone
    let o = moving("", "mut l := List::empty()\n l.fill(4)\n i64 s = l.sum()");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // a link read from the list that has ended does not count
    let o = moving("", "mut l := List::empty()\n l.fill(4)\n ?&Node t = l.tail");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
}

#[test]
fn a_fresh_isolated_result_is_sealed() {
    let o = moving("", "mut l := List::range(5)\n l.push_back(6)");
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // a new value of the same variable in every round of a loop
    let o = list_program(
        "u8 main() { mut i64 total = 0\n for k in 1..=3 { mut l := List::empty()\n l.fill(k)\n \
         p := thread::spawn { mut x := l\n x.sum() }\n total += Future::join(p) }\n 0 }",
    );
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // inside another value
    let o = list_program(
        "struct Wrap(List inner, i32 tag)\nu8 main() { mut w := Wrap(List::empty(), 7)\n w.inner.fill(3)\n \
         p := thread::spawn { mut x := w\n x.inner.sum() }\n i64 r = Future::join(p)\n 0 }",
    );
    assert!(o.all_proven("main", RtKind::IsolationCheck));
}

#[test]
fn links_that_leave_or_enter_the_list_keep_the_check() {
    let residual = |then: &str| {
        let o = moving("", &["mut l := List::empty()\n l.push_back(1)\n ", then].concat());
        assert!(!o.verdicts("main", RtKind::IsolationCheck).is_empty());
        assert!(!o.all_proven("main", RtKind::IsolationCheck), "{then}");
    };
    // a link of the function still points into the list (a variable that only holds links ends with its last use, an
    // array at the end of the block)
    residual("held := new [l.last()]");
    let ended = moving("", "mut l := List::empty()\n l.push_back(1)\n held := l.last()");
    assert!(ended.all_proven("main", RtKind::IsolationCheck));
    // the tail of another list
    residual("mut o := List::empty()\n o.push_back(2)\n l.borrow_tail(&mut o)");
    // on some paths only
    residual("mut o := List::empty()\n o.push_back(2)\n if o.len > 0 { l.borrow_tail(&mut o) }");
    // a node leaves the list, the tail still links to it
    residual("n := l.take_head()");
    residual("n := replace(&mut l.head, none)");
    // a link to a node is kept in a global
    residual("l.remember()");
    // a link to an object of the function is stored directly
    residual("mut other := new Node(7, none, none)\n l.tail = some(&mut *other)");
    // through a link into the list (also after another value has left the function, when the link flow no longer
    // knows which local owns the node)
    residual("mut other := new Node(7, none, none)\n if some(t) = l.tail { t.prev = some(&mut *other) }");
    residual(
        "mut gone := new Node(0, none, none)\n q := thread::spawn { gone.value }\n i32 g = Future::join(q)\n \
         mut other := new Node(7, none, none)\n if some(t) = l.tail { t.prev = some(&mut *other) }",
    );
    // a context used the list by link before
    residual("q := thread::spawn { l.push_back(2) }\n Future::join(q)");
}

#[test]
fn a_result_that_is_linked_from_elsewhere_is_not_fresh() {
    let o = moving("List leaky(i32 n) { mut l := List::empty()\n l.fill(n)\n l.remember()\n l }\n", "mut l := leaky(3)");
    assert!(!o.all_proven("main", RtKind::IsolationCheck));
    // a node made by a function that keeps a link to it
    let items = "*mut Node made() { mut n := new Node(3, none, none)\n seen = some(&*n)\n n }\n\
                 u0 add_made(&mut List l) { mut n := made()\n &mut Node t = &mut *n\n l.head = some(n)\n \
                 l.tail = some(t) }\n";
    let o = moving(items, "mut l := List::empty()\n add_made(&mut l)");
    assert!(!o.all_proven("main", RtKind::IsolationCheck));
}

#[test]
fn a_link_stored_through_a_link_into_a_linkless_value_keeps_the_check() {
    let tree = "struct Leaf(i32 v, ?&Leaf peer)\nstruct Tree(*mut Leaf a)\n";
    let moved = "p := thread::spawn { mut x := t\n x.a.v }\n i32 r = Future::join(p)\n 0 }";
    let o = run(&[tree, "u8 main() { mut t := Tree(new Leaf(1, none))\n ", moved].concat());
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // the tree stores no link when the store happens, and another value has left the function before
    let stored = "mut gone := new Leaf(0, none)\n q := thread::spawn { gone.v }\n i32 g = Future::join(q)\n \
                  other := new Leaf(7, none)\n { &mut Leaf h = &mut *t.a\n h.peer = some(&*other) }\n ";
    let o = run(&[tree, "u8 main() { mut t := Tree(new Leaf(1, none))\n ", stored, moved].concat());
    assert!(!o.all_proven("main", RtKind::IsolationCheck));
}
