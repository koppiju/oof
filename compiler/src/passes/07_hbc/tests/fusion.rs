//! Count fusion (`l` updates that no check can observe).

use super::*;
use crate::datastructures::ir::mir::{Local, RtOpKind, StatementKind};

/// A tree node with a parent link, and the helpers the tests fuse.
const TREE: &str = "struct Node(i64 key, ?*mut Node left, ?&mut Node parent)\n\
    u0 adopt(&mut Node n) { mut ?&mut Node c = n.left\n if some(cc) = &mut c { cc.parent = some(n) } }\n\
    &Node leftmost(&Node start) { mut &Node n = start\n mut u1 more = true\n \
    while more { more = false\n if some(l) = &n.left { n = l\n more = true } }\n n }\n\
    i64 first_key(&?*mut Node root) { mut ?&Node cur = none\n if some(r) = &*root { cur = some(leftmost(r)) }\n \
    if some(n) = cur { return n.key }\n 0 }\n\
    i64 checked(&mut Node n) { mut ?&mut Node c = n.left\n n.left = none\n if some(cc) = &mut c { return cc.key }\n 0 }\n";

/// A program that uses every helper of [`TREE`]; `checked` keeps the links to a `Node` counted.
fn tree() -> String {
    format!(
        "{TREE}u8 main() {{ mut ?*mut Node a = some(new Node(1, some(new Node(2, none, none)), none))\n\
         if some(x) = &mut a {{ adopt(x) }}\n k := first_key(&a)\n if some(x) = &mut a {{ discard checked(x) }}\n\
         a = none\n 0 }}"
    )
}

impl Out {
    /// The runtime operations left in the body of a function.
    fn ops(&self, f: &str) -> Vec<&RtOpKind> {
        let statements = self.mir.bodies[&self.def(f)].blocks.iter().flat_map(|b| &b.statements);
        statements.filter_map(|st| if let StatementKind::Rt(op) = &st.kind { Some(&op.kind) } else { None }).collect()
    }

    /// The number of retains left in the body of a function.
    fn retains(&self, f: &str) -> usize {
        self.ops(f).iter().filter(|op| matches!(op, RtOpKind::Retain { .. })).count()
    }
}

#[test]
fn a_link_released_before_any_check_is_not_counted() {
    // `c` is retained when it is read from `n.left` and released at the end of `adopt`; nothing in between reads a
    // count. Its address is taken, so it is no uncounted holder.
    let o = run(&tree());
    let adopt = o.verdicts("adopt", RtKind::LinkCount);
    assert_eq!(adopt.iter().filter(|v| **v != Verdict::Proven).count(), 1, "only the stored parent link counts");
}

#[test]
fn a_check_between_retain_and_release_keeps_the_count() {
    // `n.left = none` destroys a `Node` while `c` holds a link to it: the check must see the count
    let o = run(&tree());
    assert!(o.ops("checked").iter().any(|op| matches!(op, RtOpKind::Retain { .. })));
    // so the argument of `checked` arrives with its count too
    assert!(o.ops("main").iter().any(|op| matches!(op, RtOpKind::Retain { .. })));
}

#[test]
fn a_returned_link_comes_without_its_count() {
    // `leftmost` retains the link it returns and `first_key` releases it after reading the key
    let o = run(&tree());
    assert!(o.all_proven("leftmost", RtKind::LinkCount));
    assert!(o.all_proven("first_key", RtKind::LinkCount));
    assert!(o.ops("leftmost").is_empty() && o.ops("first_key").is_empty());
}

/// A cache whose entries link to each other: links to the cache variable are counted (links found through it
/// are stored in it), and `evict` destroys an `Entry`.
const CACHE: &str = r#"
struct Entry(i64 key, ?&mut Entry newer)
struct Cache([*mut Entry] items, ?&mut Entry newest)

impl Cache {
    ?&mut Entry mut.find(i64 key) {
        for i in 0..this.items.len {
            if this.items[i].key == key { return some(&mut *this.items[i]) }
        }
        none
    }

    i64 mut.get(i64 key) {
        if some(e) = this.find(key) {
            this.newest = some(e)
            return e.key
        }
        0
    }

    u0 mut.evict() {
        this.newest = none
        discard this.items.pop()
    }
}

u8 main() {
    mut c := Cache(new [*mut Entry], none)
    c.items.push(new Entry(1, none))
    k := c.get(1)
    mut ?&Entry cur = c.newest
    while some(e) = cur { cur = e.newer }
    c.evict()
    0
}
"#;

#[test]
fn links_held_across_calls_are_fused() {
    // `main` retains the links it holds in `cur` while it calls `get`; the checks of the program (in `evict`) read the
    // count of an `Entry` only after the loop, so the retains and their releases go. (The receivers of `get` and
    // `evict` are uncounted link holders: their links need no count to begin with.)
    let unfused = run_with(CACHE, super::super::Settings { count_fusion: false, ..HbcMode::Optimized.into() });
    assert!(unfused.retains("main") >= 2, "the links in `cur` are retained without fusion");
    let o = run(CACHE);
    assert_eq!(o.retains("main"), 0);
    for f in ["get", "evict"] {
        let body = &o.mir.bodies[&o.def(f)];
        assert!(body.uncounted_links.contains(&Local(1)), "the receiver of `{f}` is an uncounted link holder");
    }
}

#[test]
fn a_link_stored_over_a_link_is_compared_first() {
    // `cc.parent = some(n)` retains `n` and releases the old parent: one operation that skips both for the same link
    let o = run(&tree());
    assert!(matches!(o.ops("adopt").as_slice(), [RtOpKind::Replace { .. }]));
}

#[test]
fn fusion_can_be_turned_off() {
    let settings = super::super::Settings { count_fusion: false, ..HbcMode::Optimized.into() };
    let o = run_with(&tree(), settings);
    assert!(o.ops("leftmost").iter().any(|op| matches!(op, RtOpKind::Retain { .. })));
    assert!(o.ops("adopt").iter().all(|op| matches!(op, RtOpKind::Retain { .. })));
}

#[test]
fn a_link_that_is_stored_on_one_path_stays_counted_on_all() {
    // the copy of `n` is released at the end on one path and stored into the tree on the other: its retain stays.
    // (Without the object invariants: they show that `checked` is only called for a node without a left child, so
    // no check of the program reads a count.)
    let src = format!(
        "{TREE}u0 maybe(&mut Node n, &mut Node m, u1 keep) {{ mut ?&mut Node l = some(m)\n \
         if keep {{ n.parent = l }} }}\n\
         u8 main() {{ mut a := new Node(1, none, none)\n mut b := new Node(2, none, none)\n \
         maybe(&mut *a, &mut *b, true)\n discard checked(&mut *a)\n a.parent = none\n 0 }}"
    );
    let o = run_with(&src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) });
    assert!(o.verdicts("maybe", RtKind::LinkCount).iter().any(|v| *v != Verdict::Proven));
}

/// The copy of `a.parent` is held by `c1` on one path and by `c2` on the other; `main` destroys a `Node` behind an
/// owner, so links to a `Node` are counted.
const TWO_HOLDERS: &str = "struct Node(i64 key, ?*mut Node left, ?&mut Node parent)\n\
    i64 keys(&mut Node a, &mut Node b, u1 first) { mut ?&mut Node c1 = none\n mut ?&mut Node c2 = b.parent\n \
    if first { c1 = a.parent } else { c2 = a.parent }\n mut i64 k = 0\n \
    if some(c) = &mut c1 { k += c.key }\n if some(c) = &mut c2 { k += c.key }\n k }\n\
    u8 main() { p := new Node(1, none, none)\n mut a := new Node(3, none, none)\n \
    mut b := new Node(4, none, none)\n a.parent = some(&mut *p)\n b.parent = some(&mut *p)\n \
    k := keys(&mut *a, &mut *b, true)\n a.parent = none\n b.parent = none\n \
    mut ?*mut Node pp = some(p)\n pp = none\n 0 }";

#[test]
fn a_carrier_of_one_path_does_not_settle_the_count_of_the_other() {
    // after the join the link whose count was left out is in `c1` or in `c2`, and each of them holds another link
    // on the other path: the release of neither can make up for the retain that was left out, so all three copies
    // (the first value of `c2` and the two copies of `a.parent`) keep their counts
    // (without the object invariants: they execute `keys` as a part of `main`, see that every link to the node is
    // cleared before it is destroyed, and nothing reads the counts any more)
    let o = run_with(TWO_HOLDERS, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) });
    let counted = o.verdicts("keys", RtKind::LinkCount).into_iter().filter(|v| *v != Verdict::Proven).count();
    assert_eq!(counted, 3);
}

/// A list whose tail link is stored in the list: `drop_all` holds a copy of it while the nodes are destroyed.
const LIST: &str = "struct Node(i64 v, ?*mut Node next, ?&mut Node prev)\n\
    struct List(?*mut Node head, ?&mut Node tail)\n";

/// `main` for the functions over [`LIST`]: a list of one node whose tail is linked, handed to `drop_all`.
fn list(drop_all: &str, call: &str) -> String {
    format!(
        "{LIST}{drop_all}\nu8 main() {{ mut x := List(none, none)\n x.head = some(new Node(1, none, none))\n\
         if some(h) = &mut x.head {{ x.tail = some(&mut *h) }}\n {call}\n 0 }}"
    )
}

#[test]
fn a_copy_of_a_stored_link_is_covered_by_it() {
    // `t` is a copy of `l.tail`, read through the pointer of the binding; `l.head = none` destroys the nodes while
    // `l.tail` still holds the link, so the check fails with or without the count of `t`
    let o = run(&list("u0 drop_all(&mut List l) { if some(t) = &mut l.tail { l.head = none\n t.v = 1 } }", "drop_all(&mut x)"));
    assert!(o.ops("drop_all").iter().all(|op| !matches!(op, RtOpKind::Retain { .. })), "{:?}", o.ops("drop_all"));
    assert!(o.verdicts("drop_all", RtKind::LifetimeCheck).iter().any(|v| *v != Verdict::Proven), "the check stays");
}

#[test]
fn a_stored_link_that_may_be_given_back_covers_nothing() {
    // `same` may be `l`: after `same.tail = none` the copy `t` may be the only link to the tail node
    let o = run(&list(
        "u0 drop_all(&mut List l, &mut List same) { if some(t) = &mut l.tail { same.tail = none\n l.head = none\n \
         t.v = 1 } }",
        "drop_all(&mut x, &mut x)",
    ));
    assert!(o.ops("drop_all").iter().any(|op| matches!(op, RtOpKind::Retain { .. })), "{:?}", o.ops("drop_all"));
}

#[test]
fn a_callee_that_may_give_back_the_stored_link_covers_nothing() {
    // `forget` may store `none` over `l.tail` before it destroys the nodes
    let o = run(&list(
        "u0 forget(&mut List l) { l.tail = none\n l.head = none }\n\
         u0 drop_all(&mut List l) { if some(t) = &mut l.tail { forget(l)\n t.v = 1 } }",
        "drop_all(&mut x)",
    ));
    assert!(o.ops("drop_all").iter().any(|op| matches!(op, RtOpKind::Retain { .. })), "{:?}", o.ops("drop_all"));
}

#[test]
fn a_link_to_a_destroyed_object_alone_stays_counted() {
    // `t` links to the node that `l.head = none` destroys and no stored link covers it
    let o = run(&list(
        "u0 drop_all(&mut List l) { mut ?&mut Node t = none\n if some(h) = &mut l.head { t = some(&mut *h) }\n \
         l.tail = none\n l.head = none\n if some(n) = t { n.v = 1 } }",
        "drop_all(&mut x)",
    ));
    assert!(o.ops("drop_all").iter().any(|op| matches!(op, RtOpKind::Retain { .. })), "{:?}", o.ops("drop_all"));
}

/// The call of a function `f(&mut List, &mut Node)` over [`LIST`] for [`list`], followed by the destruction of a
/// node that may be linked: links to a `Node` are counted.
const CALL_F: &str = "mut o := new Node(7, none, none)\n f(&mut x, &mut *o)\n x.head = none\n x.tail = none";

#[test]
fn copies_of_a_stored_link_are_covered_together() {
    // `a` and `b` both copy `l.tail`, which stays stored while the nodes are destroyed: two deficits of one link,
    // each settled by the release of its own variable
    let two = |clear: &str| {
        format!(
            "i64 two(&mut List l, &mut List same) {{ mut ?&mut Node a = l.tail\n mut ?&mut Node b = l.tail\n {clear}\n \
             l.head = none\n mut i64 k = 0\n if some(n) = &mut a {{ k += n.v }}\n if some(n) = &mut b {{ k += n.v }}\n k }}"
        )
    };
    let o = run(&list(&two(""), "discard two(&mut x, &mut x)"));
    assert_eq!(o.retains("two"), 0, "{:?}", o.ops("two"));
    // `same` may be `l`: with the stored link gone, one of the copies keeps its count and covers the other
    let o = run(&list(&two("same.tail = none"), "discard two(&mut x, &mut x)"));
    assert_eq!(o.retains("two"), 1, "{:?}", o.ops("two"));
}

/// Runs `src` without the inferred object invariants, which prove the checks of the small lists below and leave no
/// counting to fuse.
fn run_counted(src: &str) -> Out {
    run_with(src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) })
}

/// Whether the link count `index` of `f(&mut List l, &mut Node other)` with the given body stays; in the tests
/// below it is the count of the copy of `l.tail` that is stored in a node.
fn count_stays(body: &str, index: usize) -> bool {
    let o = run_counted(&list(&format!("u0 f(&mut List l, &mut Node other) {{ {body} }}"), CALL_F));
    o.verdicts("f", RtKind::LinkCount)[index] != Verdict::Proven
}

#[test]
fn a_link_in_an_object_a_local_owns_survives_other_destructions() {
    // the list idiom: the new node's `prev` takes the link that `l.tail` gives up at the end, and `t` is a second
    // copy of it. Overwriting `t.next` destroys nodes, but not the new one, which `node` still owns
    let o = run_counted(&list(
        "u0 push_back(&mut List l) { node := new Node(1, none, l.tail)\n &mut Node last = &mut *node\n \
         if some(t) = &mut l.tail { t.next = some(node) } else { l.head = some(node) }\n l.tail = some(last) }",
        "push_back(&mut x)",
    ));
    assert_eq!(o.retains("push_back"), 1, "only the new tail link is counted: {:?}", o.ops("push_back"));
    // the same with the destruction of an unrelated local
    assert!(!count_stays(
        "node := new Node(1, none, l.tail)\n mut ?*mut Node hold = some(new Node(2, none, none))\n hold = none\n \
         l.tail = some(other)\n l.head = some(node)",
        0
    ));
    // and for a node that was moved into the local
    assert!(!count_stays(
        "mut ?*mut Node fresh = some(new Node(1, none, none))\n if some(mut node) = fresh { node.prev = l.tail\n \
         mut ?*mut Node hold = some(new Node(2, none, none))\n hold = none\n l.tail = some(other)\n \
         l.head = some(node) }",
        0
    ));
}

#[test]
fn a_link_in_an_object_that_may_be_destroyed_stays_counted() {
    // in each body the copy of `l.tail` is released by destruction glue, so the later store to `l.tail` (which
    // gives up the stored link) must not be taken for its release
    // the destroyed local is the one the owner of the new node was moved to
    assert!(count_stays("node := new Node(1, none, l.tail)\n mut ?*mut Node hold = some(node)\n hold = none\n l.tail = some(other)", 0));
    // the new node is moved into a struct, whose owner is destroyed
    assert!(count_stays(
        "node := new Node(1, none, l.tail)\n mut tmp := List(some(node), none)\n tmp.head = none\n l.tail = some(other)",
        0
    ));
    // the new node is moved into another node, which is destroyed with it
    assert!(count_stays(
        "node := new Node(1, none, l.tail)\n mut ?*mut Node hold = some(new Node(2, none, none))\n \
         if some(h) = &mut hold { h.next = some(node) }\n hold = none\n l.tail = some(other)",
        0
    ));
    // the copy is stored in a node that the new node owns, and that node is destroyed
    assert!(count_stays(
        "mut node := new Node(1, some(new Node(5, none, none)), none)\n node.next?!.prev = l.tail\n node.next = none\n \
         l.tail = some(other)\n l.head = some(node)",
        0
    ));
    // on one path the new node is moved into the list, whose nodes are destroyed
    assert!(count_stays(
        "node := new Node(1, none, l.tail)\n mut ?*mut Node hold = none\n \
         if other.v > 0 { hold = some(node) } else { l.head = some(node) }\n l.head = none\n l.tail = some(other)\n \
         hold = none",
        0
    ));
    // a link owns nothing: the node `t` points to is destroyed with the list
    assert!(count_stays(
        "mut ?&mut Node cur = l.tail\n if some(t) = cur { t.prev = l.tail\n l.head = none\n l.tail = some(other) }",
        2
    ));
    // the owner is replaced through a link to the variable
    assert!(count_stays(
        "mut node := new Node(1, none, l.tail)\n p := &mut node\n *p = new Node(2, none, none)\n \
         l.tail = some(other)\n l.head = some(node)",
        0
    ));
}

#[test]
fn a_link_into_a_local_without_a_header_hands_over_no_count() {
    // `a` carries no header, `b` does (`append` checks the ownership of what it is given). `spawn` and `ids` are
    // called on both: the links into `a` have no count to hand over, and those into `b` still arrive without theirs.
    let o = run(include_str!("../../../../tests/programs/object_invariants_scheduler_spliced.oof"));
    assert_eq!(o.retains("main"), 0);
}
