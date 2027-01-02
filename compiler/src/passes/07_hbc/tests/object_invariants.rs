//! Object invariants over optional fields (`object_invariants`): the lifetime checks of an intrusive list are
//! proven from invariants that every write site of the program re-establishes, and stay where some write breaks
//! them.

use super::*;
use crate::passes::hbc::object_invariants::last_proven;

/// The owner's list: `next` owns, `prev` and `tail` link. `methods` are further methods of `List` (one per line or
/// with the lines of a method separated by newlines), `main` are the statements of `main` after two pushes.
fn list(methods: &str, main: &str) -> String {
    let indented = |text: &str, by: &str| text.lines().map(|l| format!("{by}{}\n", l.trim())).collect::<String>();
    let template = r#"struct Node(i64 value, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head, ?&mut Node tail)
impl List {
    Self empty() { List(none, none) }
    u0 mut.push(i64 value) {
        if some(t) = this.tail { t.next = new Node(value, none, t); this.tail = t.next }
        else { this.head = new Node(value, none, none); this.tail = this.head }
    }
METHODS}
u8 main() {
    mut l := List::empty()
    l.push(1)
    l.push(2)
MAIN    0
}
"#;
    template.replace("METHODS", &indented(methods, "    ")).replace("MAIN", &indented(main, "    "))
}

/// `pop` as it should be written: the tail moves to the predecessor before the last node is destroyed.
const POP: &str = "?i64 mut.pop() {\n\
    if some(last) = this.tail {\n\
    if some(pre) = last.prev { v := last.value; this.tail = some(pre); pre.next = none; v } \
    else { v := last.value; this.tail = none; this.head = none; v }\n\
    }\n}";

/// The number of lifetime checks of `f` that stay.
fn checks(o: &Out, f: &str) -> usize {
    o.verdicts(f, RtKind::LifetimeCheck).iter().filter(|v| matches!(v, Verdict::Residual(_))).count()
}

fn without_invariants(src: &str) -> Out {
    run_with(src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) })
}

#[test]
fn push_overwrites_slots_that_the_invariants_show_empty() {
    let src = list("", "");
    assert_eq!(checks(&without_invariants(&src), "push"), 2, "both overwrites are checked without the invariants");
    let o = run(&src);
    assert_eq!(checks(&o, "push"), 0);
    assert!(o.remaining_ops("push").is_empty(), "no link is counted either: {:?}", o.remaining_ops("push"));
}

#[test]
fn pop_destroys_a_node_no_stored_link_points_to() {
    let o = run(&list(POP, "discard l.pop()"));
    assert_eq!((checks(&o, "push"), checks(&o, "pop")), (0, 0));
    assert!(o.remaining_ops("pop").is_empty(), "{:?}", o.remaining_ops("pop"));
}

/// The destruction of the last node while `tail` still links to it stays checked, and the reason names the link.
#[test]
fn a_tail_that_still_links_to_the_destroyed_node_is_named() {
    let buggy = POP.replace("this.tail = some(pre); pre.next = none", "last.prev = none; pre.next = none");
    let o = run(&list(&buggy, "discard l.pop()"));
    assert!(checks(&o, "pop") >= 1);
    let details: Vec<String> = o
        .verdicts("pop", RtKind::LifetimeCheck)
        .into_iter()
        .flat_map(|v| match v {
            Verdict::Residual(reasons) => reasons.into_iter().map(|r| r.detail).collect(),
            _ => Vec::new(),
        })
        .collect();
    assert!(details.iter().any(|d| d.contains("`this.tail` still points into the destroyed object")), "{details:?}");
}

/// What keeps a check is a write after which a stored link may point into the destroyed nodes, not a write that
/// only breaks a fact about `none`: a list whose tail was forgotten, moved back or given a successor still has no
/// link into the chain that an overwrite destroys (`prev` links come from the chain itself, the tail is a node of
/// its own list). A tail taken from another list is such a link.
#[test]
fn only_a_possible_link_into_the_destroyed_nodes_keeps_the_checks() {
    let harmless = [
        "u0 mut.forget() { this.tail = none }",
        "u0 mut.rewind() { if some(t) = this.tail { this.tail = t.prev } }",
        "u0 mut.grow() { if some(t) = this.tail { t.next = new Node(0, none, t) } }",
    ];
    for method in harmless {
        assert_eq!(checks(&run(&list(method, "")), "push"), 0, "{method}");
    }
    let sharing = "u0 mut.share(&mut List other) { this.tail = other.tail }";
    // (a method that is never called breaks nothing)
    assert_eq!(checks(&run(&list(sharing, "")), "push"), 0);
    // (With an empty `o` the call is harmless too, and the inference sees it: the list is filled first. And a
    // shared tail that no call follows breaks nothing either: `share` is executed as a part of `main`, which goes
    // on to push to both lists.)
    let shared = "mut o := List::empty()\no.push(7)\nl.share(&mut o)";
    assert_eq!(checks(&run(&list(sharing, shared)), "push"), 0);
    assert!(checks(&run(&list(sharing, &format!("{shared}\nl.push(8)\no.push(9)"))), "push") >= 1);
}

/// A write through a link to a field is followed like a write that names the field: the chain it destroys is the
/// one `tail` links into, so the check of the write stays; and a head without a tail, which it leaves in an empty
/// list, is no slot that `push` may take for empty — its overwrite is proven as a destruction instead (nothing
/// links to the lone node).
#[test]
fn a_write_through_a_link_to_the_field_is_followed() {
    let put = "u0 put(&mut ?*mut Node slot, i64 v) { *slot = new Node(v, none, none) }\n";
    let reset = "u0 mut.reset(i64 v) { put(&mut this.head, v) }";
    let o = run(&format!("{put}{}", list(reset, "l.reset(3)")));
    assert!(checks(&o, "put") >= 1, "`l.tail` links into the chain that is overwritten");
    let o = run(&format!("{put}{}", list(reset, "mut e := List::empty()\ne.reset(3)\ne.push(4)")));
    assert_eq!((checks(&o, "put"), checks(&o, "push")), (0, 0));
}

/// `pop_front` with the head and its successor taken out of their slots by `replace`; `EMPTIED` is what it does
/// when the list becomes empty.
const POP_FRONT: &str = "?i64 mut.pop_front() {\n\
    if some(node) = replace(&mut this.head, none) {\n\
    if some(h) = replace(&mut node.next, none) { h.prev = none; this.head = some(h) } else { EMPTIED }\n\
    some(node.value)\n\
    } else { none }\n}";

/// Whether some body of the program calls `replace`.
fn calls_replace(o: &Out) -> bool {
    use crate::datastructures::ir::hir::Intrinsic;
    use crate::datastructures::ir::mir::{Callee, TerminatorKind};
    let replace = |kind: &TerminatorKind| {
        matches!(kind, TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Replace, .. }, .. })
    };
    o.mir.bodies.values().any(|body| body.blocks.iter().any(|block| replace(&block.terminator.kind)))
}

/// `replace` on a slot is the moves it stands for: the node it takes out of `this.head` is destroyed without a
/// check, as if the function had moved it out and stored `none`. Only the inference sees the moves.
#[test]
fn a_replace_on_a_slot_is_followed_as_moves() {
    let src = list(&POP_FRONT.replace("EMPTIED", "this.tail = none"), "discard l.pop_front()");
    assert!(checks(&without_invariants(&src), "pop_front") >= 1, "the destruction is checked without the invariants");
    let o = run(&src);
    assert_eq!((checks(&o, "push"), checks(&o, "pop_front")), (0, 0));
    assert!(o.remaining_ops("pop_front").is_empty(), "{:?}", o.remaining_ops("pop_front"));
    assert!(calls_replace(&o), "the bodies keep the call");
}

/// The moves of a `replace` are judged like written ones: a `tail` left on the last node that is taken out (the
/// second call empties the list) keeps the check of its destruction.
#[test]
fn a_replace_that_leaves_a_link_to_the_taken_node_keeps_the_check() {
    let twice = "discard l.pop_front()\ndiscard l.pop_front()";
    let o = run(&list(&POP_FRONT.replace("EMPTIED", "discard 0"), twice));
    assert!(checks(&o, "pop_front") >= 1, "`tail` still links to the node");
    assert_eq!(checks(&run(&list(&POP_FRONT.replace("EMPTIED", "this.tail = none"), twice)), "pop_front"), 0);
}

/// `take_all` empties the list by exchanging its head with an empty variable; `TAIL` is what it does to the tail.
const TAKE_ALL: &str = "?*mut Node mut.take_all() {\n\
    mut ?*mut Node all = none\n\
    swap(&mut this.head, &mut all)\n\
    TAIL\n\
    all\n}";

/// `swap` of a slot with a variable is followed like the moves between two different places: the list stays
/// consistent, no destruction is checked and no link counted (the ownership checks of the swap itself stay), and
/// the chain is destroyed in `main` without a check. A `tail` that is left on the chain keeps the check of its
/// destruction.
#[test]
fn a_swap_of_a_slot_with_a_variable_is_followed() {
    let main = "discard l.take_all()\nl.push(3)";
    let o = run(&list(&TAKE_ALL.replace("TAIL", "this.tail = none"), main));
    assert_eq!((checks(&o, "push"), checks(&o, "take_all"), checks(&o, "main")), (0, 0, 0));
    assert!(!o.remaining_ops("take_all").contains(&RtKind::LinkCount), "{:?}", o.remaining_ops("take_all"));
    let o = run(&list(&TAKE_ALL.replace("TAIL", "discard 0"), main));
    assert!(checks(&o, "main") + checks(&o, "push") >= 1, "`l.tail` still links into the chain that is destroyed");
}

/// A binary tree with parent links. `helpers` are further functions, `main` the statements of `main` after the
/// tree `1 → (2 → (4, 5), 3 → (6, 7))` is built.
fn parent_tree(helpers: &str, main: &str) -> String {
    let template = r#"struct Node(i64 key, ?*mut Node left, ?*mut Node right, ?&mut Node parent)
u0 grow(&mut Node n, i64 key) {
    n.left = new Node(key, none, none, n)
    n.right = new Node(key + 1, none, none, n)
}
u0 cut(&mut Node n) { n.left = none }
HELPERS
u8 main() {
    root := new Node(1, none, none, none)
    grow(&mut *root, 2)
    if some(l) = &mut root.left { grow(l, 4) }
    if some(r) = &mut root.right { grow(r, 6) }
MAIN
    cut(&mut *root)
    0
}
"#;
    template.replace("HELPERS", helpers).replace("MAIN", main)
}

/// Two fields of one object that are swapped hold the same children as before: every child still links to its
/// parent, and the subtree that `cut` destroys needs no check. Also when both links name one field.
#[test]
fn a_swap_of_two_fields_of_one_object_keeps_the_invariants() {
    for mirror in ["swap(&mut n.left, &mut n.right)", "swap(&mut n.left, &mut n.left)"] {
        let helper = format!("u0 mirror(&mut Node n) {{ {mirror} }}");
        let o = run(&parent_tree(&helper, "    mirror(&mut *root)\n    if some(l) = &mut root.left { mirror(l) }"));
        assert_eq!((checks(&o, "cut"), checks(&o, "mirror"), checks(&o, "main")), (0, 0, 0), "{mirror}");
        assert!(!o.remaining_ops("cut").contains(&RtKind::LinkCount), "{mirror}: {:?}", o.remaining_ops("cut"));
    }
}

/// Children swapped between two parents keep their old parent links unless the function sets them: the subtree
/// that is destroyed may then be linked from a node that lives on.
#[test]
fn a_swap_between_two_objects_is_judged_like_two_assignments() {
    let trade = "u0 trade(&mut Node a, &mut Node b) {\n    swap(&mut a.left, &mut b.left)\nFIX}";
    let main = "    if some(l) = &mut root.left { if some(r) = &mut root.right { trade(l, r) } }";
    let fixed = "    if some(c) = &mut a.left { c.parent = a }\n    if some(c) = &mut b.left { c.parent = b }\n";
    let o = run(&parent_tree(&trade.replace("FIX", fixed), main));
    assert_eq!((checks(&o, "cut"), checks(&o, "trade")), (0, 0));
    let o = run(&parent_tree(&trade.replace("FIX", ""), main));
    assert!(checks(&o, "cut") >= 1, "a child of the node that lives on links up into the destroyed subtree");
}

/// Two elements of one array that are swapped (possibly one element with itself) are still children of the node
/// that holds the array: the tree needs no check. Elements swapped between the arrays of two nodes are not.
#[test]
fn a_swap_of_two_elements_of_one_array_keeps_the_invariants() {
    let rotate = "u0 rotate(&mut Node p, usize i, usize j) { if i < p.kids.len && j < p.kids.len { swap(&mut p.kids[i], &mut p.kids[j]) } }";
    let main = "    rotate(&mut *t.root, 0, 1)\n    rotate(&mut *t.root, 1, 1)\n    drop_first(&mut *t.root)\n    if some(n) = t.root.find(2) { discard take_first(n) }";
    let o = run(&kids_tree(rotate, main));
    assert_eq!((tree_checks(&o), checks(&o, "rotate")), (0, 0));
    for f in ["rotate", "drop_first", "take_first", "main"] {
        assert!(!o.remaining_ops(f).contains(&RtKind::LinkCount), "{f}: {:?}", o.remaining_ops(f));
    }
    let trade = "u0 trade(&mut Node a, &mut Node b) { if a.kids.len > 0 && b.kids.len > 0 { swap(&mut a.kids[0], &mut b.kids[0]) } }";
    let main = "    spare := new Node(9, new [*mut Node], none)\n    spare.add(8)\n    if some(n) = t.root.find(2) { trade(&mut *spare, n) }\n    drop_first(&mut *t.root)";
    let o = run(&kids_tree(trade, main));
    assert!(checks(&o, "drop_first") >= 1, "the child that came from `spare` still links to it");
}

/// Both links of a `swap` may name the one element of an array: nothing happens, and the path goes on. What the
/// function does afterwards is judged: a tail taken from another list keeps the checks of `pop`.
#[test]
fn a_swap_of_one_element_with_itself_changes_nothing() {
    let steal = "u0 mut.steal(&mut List other, usize i, usize j) {\n\
        mut v := new [*mut Item]\n\
        v.push(new Item(1))\n\
        swap(&mut v[i], &mut v[j])\n\
        TAIL\n}";
    let main = "mut o := List::empty()\no.push(7)\nl.steal(&mut o, 0, 0)\ndiscard o.pop()";
    let program = |tail: &str| format!("struct Item(i64 id)\n{}", list(&format!("{POP}\n{}", steal.replace("TAIL", tail)), main));
    let o = run(&program("discard other.tail"));
    assert_eq!((checks(&o, "push"), checks(&o, "pop"), checks(&o, "steal"), checks(&o, "main")), (0, 0, 0, 0));
    let o = run(&program("this.tail = other.tail"));
    assert!(checks(&o, "pop") + checks(&o, "main") >= 1, "`l.tail` links to the node that `o` pops");
}

/// What a path read at a position of an array says nothing once two elements were swapped: the leaf of the first
/// item is `none` before the swap, the leaf that is overwritten afterwards is that of the other item.
#[test]
fn a_swap_of_two_elements_forgets_what_was_read_at_positions() {
    let src = |swap: &str| {
        format!(
            "struct Leaf(i64 v)\nstruct Item(i64 id, ?*mut Leaf leaf)\nstruct Box([*mut Item] items, ?&mut Leaf cur)\n\
             impl Box {{\n    u0 mut.put() {{\n        if this.items.len < 2 {{ return }}\n        this.items[0].leaf = none\n        \
             if some(l) = &mut this.items[1].leaf {{ this.cur = some(l) }}\n        {swap}\n        \
             this.items[0].leaf = new Leaf(7)\n    }}\n}}\n\
             u8 main() {{\n    mut b := Box(new [*mut Item], none)\n    b.items.push(new Item(1, new Leaf(1)))\n    \
             b.items.push(new Item(2, new Leaf(2)))\n    b.put()\n    0\n}}\n"
        )
    };
    assert_eq!(checks(&run(&src("discard 0")), "put"), 0, "the leaf of the first item is known to be `none`");
    assert!(checks(&run(&src("swap(&mut this.items[0], &mut this.items[1])")), "put") >= 1);
    assert_eq!(checks(&run(&src("swap(&mut this.items[1], &mut this.items[1])")), "put"), 1, "any two elements may have been swapped");
}

/// A local that holds links to elements holds any link once something points to the local itself: here the two
/// locals are given the heads of two lists through such pointers, and the swap moves nodes between the lists.
#[test]
fn a_link_local_that_is_pointed_to_is_no_link_to_an_element() {
    let src = |redirect: &str| {
        format!(
            "struct Node(i64 id, ?*mut Node next)\nstruct List(?*mut Node head, ?&mut Node tail)\n\
             impl List {{\n    u0 mut.push(i64 id) {{\n        n := new Node(id, none)\n        link := &mut *n\n        \
             if some(t) = this.tail {{ t.next = n }} else {{ this.head = n }}\n        this.tail = some(link)\n    }}\n}}\n\
             u0 exchange(&mut List a, &mut List b) {{\n    mut arr := new [?*mut Node]\n    arr.push(none)\n    arr.push(none)\n    \
             mut la := &mut arr[0]\n    mut lb := &mut arr[1]\n    {redirect}\n    swap(la, lb)\n}}\n\
             u8 main() {{\n    mut l := List(none, none)\n    l.push(1)\n    {{\n        mut m := List(none, none)\n        m.push(2)\n        \
             exchange(&mut l, &mut m)\n    }}\n    0\n}}\n"
        )
    };
    assert_eq!(checks(&run(&src("")), "main"), 0, "only elements of the local array are swapped");
    let by_assignment = "pa := &mut la\n    *pa = &mut a.head\n    pb := &mut lb\n    *pb = &mut b.head";
    let by_swap = "mut lc := &mut a.head\n    mut ld := &mut b.head\n    swap(&mut la, &mut lc)\n    swap(&mut lb, &mut ld)";
    for redirect in [by_assignment, by_swap] {
        assert!(checks(&run(&src(redirect)), "main") >= 1, "the nodes of one list may be in the other:\n{redirect}");
    }
}

/// A link that a caller holds across the call is no stored link: the check in the callee stays.
#[test]
fn a_link_held_by_a_caller_keeps_the_check_of_the_callee() {
    let last = format!("{POP}\n?&mut Node mut.last() {{ this.tail }}");
    let o = run(&list(&last, "if some(n) = l.last() { discard l.pop(); n.value = 3 }"));
    assert!(checks(&o, "pop") >= 1);
}

/// `insert_after` may assume that its node is one of the list, because every call passes a node `find` returned
/// for the same list; a call with a node of another list takes that away.
#[test]
fn a_node_parameter_is_a_node_of_the_list_if_every_call_passes_one() {
    let methods = "?&mut Node mut.find(i64 v) {\n\
                   mut ?&mut Node cur = this.head\n\
                   while some(n) = cur { if n.value == v { return n }; cur = n.next }\n\
                   none\n\
                   }\n\
                   u0 mut.insert_after(&mut Node at, i64 v) {\n\
                   node := new Node(v, none, at)\n\
                   if some(rest) = at.next { rest.prev = &mut *node; node.next = rest } else { this.tail = &mut *node }\n\
                   at.next = node\n\
                   }\n\
                   u0 mut.clear() { this.tail = none; this.head = none }";
    let own = run(&list(methods, "if some(n) = l.find(1) { l.insert_after(n, 5) }\nl.clear()"));
    assert_eq!((checks(&own, "insert_after"), checks(&own, "clear"), checks(&own, "push")), (0, 0, 0));
    let foreign = "mut m := List::empty()\nif some(n) = l.find(1) { m.insert_after(n, 5) }\nl.clear()";
    let other = run(&list(methods, foreign));
    assert!(checks(&other, "clear") >= 1, "the tail of `m` may link into the chain of `l`");
}

/// A task that shares nothing with the list leaves its invariants alone: no other thread reaches a node.
#[test]
fn tasks_that_share_nothing_with_a_structure_keep_its_invariants() {
    let src = list("", "p := thread::spawn { 1 }\ndiscard p->join()");
    assert_eq!(checks(&run(&src), "push"), 0);
}

/// A list that is moved into a task changes threads as a whole, at a sync point of both: it is isolated (check
/// `T`), so no link connects its nodes with those that stay.
#[test]
fn a_structure_moved_into_a_task_keeps_its_invariants() {
    let main = "mut k := List::empty()\nk.push(3)\np := thread::spawn {\nmut m := l\nm.push(4)\n1\n}\ndiscard p->join()";
    assert_eq!(checks(&run(&list("", main)), "push"), 0);
}

/// A task that uses the list by link or returns one may be in the middle of a window of its own on the nodes while
/// this thread is at a sync point: the invariants about nodes are dropped. (`sync` storage holds no links, so a
/// list cannot be shared that way.)
#[test]
fn a_structure_another_thread_reaches_loses_its_invariants() {
    let by_link = "p := thread::spawn {\nl.push(4)\n1\n}\ndiscard p->join()";
    let read = "p := thread::spawn { if some(t) = l.tail { t.value } else { 0 } }\ndiscard p->join()";
    let result = "p := thread::spawn {\nmut m := List::empty()\nm.push(4)\nm\n}\ndiscard p->join()";
    for main in [by_link, read, result] {
        assert_eq!(checks(&run(&list("", main)), "push"), 2, "{main}");
    }
}

/// A closure is no value at run time: a closure in a task takes its captures from the task's variables, which the
/// task start shares, so the list is shared as if the task used it directly, also through a function the closure
/// is passed to.
#[test]
fn a_closure_in_a_task_shares_what_it_captures() {
    let called = "p := thread::spawn {\nadd := (i64 v) => l.push(v)\nadd(4)\n1\n}\ndiscard p->join()";
    let passed = "p := thread::spawn {\napply((i64 v) => l.push(v), 4)\n1\n}\ndiscard p->join()";
    let program = |main: &str| list("", main) + "u0 apply(fn u0 (i64) f, i64 v) { f(v) }\n";
    for main in [called, passed] {
        assert_eq!(checks(&run(&program(main)), "push"), 2, "{main}");
    }
}

/// The rule is about types: once a task reaches one list, the nodes of every list may be reached.
#[test]
fn one_shared_structure_shares_its_type() {
    let main = "mut k := List::empty()\nk.push(3)\np := thread::spawn {\nk.push(4)\n1\n}\ndiscard p->join()";
    assert_eq!(checks(&run(&list("", main)), "push"), 2);
}

/// A singly linked list with a tail link (no `prev`): `methods` are further methods, `main` the statements of
/// `main` after two pushes.
fn slist(methods: &str, main: &str) -> String {
    let indented = |text: &str, by: &str| text.lines().map(|l| format!("{by}{}\n", l.trim())).collect::<String>();
    let template = r#"struct Node(i64 value, ?*mut Node next)
struct List(?*mut Node head, ?&mut Node tail)
impl List {
    Self empty() { List(none, none) }
    u0 mut.push(i64 value) {
        if some(t) = this.tail { t.next = new Node(value, none); this.tail = t.next }
        else { this.head = new Node(value, none); this.tail = this.head }
    }
METHODS}
u8 main() {
    mut l := List::empty()
    l.push(1)
    l.push(2)
MAIN    0
}
"#;
    template.replace("METHODS", &indented(methods, "    ")).replace("MAIN", &indented(main, "    "))
}

/// An in-place `reverse`: the list is taken apart in a loop and the reversed part hangs in `done`. `END` is the
/// statement after the loop, `BODY` an extra statement of the loop.
const REVERSE: &str = "u0 mut.reverse() {\n\
    mut ?*mut Node rest = this.head\n\
    mut ?*mut Node done = none\n\
    this.tail = none\n\
    while some(n) = rest {\n\
    rest = n.next\n\
    if done == none { this.tail = &mut *n }\n\
    BODY\n\
    n.next = done\n\
    done = n\n\
    }\n\
    END\n\
    }";

/// A loop that takes the list apart keeps the invariants: its head is seen as if the variable that holds the
/// part that is done were stored in the field the code after the loop puts it in.
#[test]
fn a_loop_that_takes_the_list_apart_keeps_its_invariants() {
    let reverse = REVERSE.replace("BODY", "").replace("END", "this.head = done");
    let o = run(&slist(&reverse, "l.reverse()\nl.push(3)"));
    assert_eq!((checks(&o, "reverse"), checks(&o, "push")), (0, 0));
    assert!(o.remaining_ops("push").is_empty(), "{:?}", o.remaining_ops("push"));
}

/// ... but only if the code after the loop re-establishes them, and no call sees the list while it is apart.
#[test]
fn a_loop_that_leaves_the_list_apart_drops_its_invariants() {
    let lost = REVERSE.replace("BODY", "").replace("END", "this.head = rest");
    let o = run(&slist(&lost, "l.reverse()\nl.push(3)"));
    assert!(checks(&o, "reverse") >= 1, "the reversed chain is destroyed while the tail links into it");
    assert!(checks(&o, "push") >= 1);
    let interrupted = REVERSE.replace("BODY", "if n.value == 2 { this.push(9) }").replace("END", "this.head = done");
    let o = run(&slist(&interrupted, "l.reverse()"));
    assert!(checks(&o, "reverse") >= 1, "`push` appends behind the tail while the list is apart");
}

/// A search with a trailing cursor: `before.next` is `cur`, and while there is no `before`, `cur` is the head.
/// Removing the node that was found keeps the invariants of the list; forgetting to move the tail does not.
#[test]
fn a_trailing_cursor_knows_its_successor() {
    let remove = "?*mut Node mut.remove(i64 v) {\n\
                  mut ?&mut Node before = none\n\
                  mut ?&mut Node cur = this.head\n\
                  while some(n) = cur { if n.value == v { break }; before = n; cur = n.next }\n\
                  found := cur else return none\n\
                  rest := found.next\n\
                  TAIL\n\
                  if some(b) = before { node := b.next; b.next = rest; return node }\n\
                  node := this.head\n\
                  this.head = rest\n\
                  node\n\
                  }";
    let good = remove.replace("TAIL", "if rest == none { this.tail = before }");
    let o = run(&slist(&good, "discard l.remove(2)\nl.push(3)"));
    assert_eq!((checks(&o, "remove"), checks(&o, "push"), checks(&o, "main")), (0, 0, 0));
    let stale = remove.replace("TAIL", "");
    let o = run(&slist(&stale, "discard l.remove(2)\nl.push(3)"));
    assert!(checks(&o, "main") + checks(&o, "push") >= 1, "the tail may link to the removed node");
}

/// A link to the target of an optional owner (`c = this.head`) is `none` for an empty list: what the function
/// does on that path counts.
#[test]
fn the_path_of_an_empty_list_is_checked() {
    let sneak = "u0 mut.sneak(&mut Node foreign) {\n?&mut Node c = this.head\nif c == none { this.tail = foreign }\n}\n\
                 ?&mut Node mut.last() { this.tail }";
    let o = run(&list(&format!("{POP}\n{sneak}"), "mut m := List::empty()\nif some(n) = l.last() { m.sneak(n) }\ndiscard l.pop()"));
    assert!(checks(&o, "pop") >= 1, "the tail of `m` links to the node `pop` destroys");
}

/// A binary tree with parent links, rotated through a link to the slot that owns the rotated node.
fn tree(rotate_end: &str, main: &str) -> String {
    let template = r#"struct Node(i64 key, ?*mut Node left, ?*mut Node right, ?&mut Node parent)
struct Tree(?*mut Node root)
u0 rotate_left(&mut ?*mut Node slot) {
    x := *slot else return
    y := x.right else { *slot = x; return }
    y.parent = x.parent
    x.right = y.left
    if some(c) = &mut x.right { c.parent = &mut *x }
    ROTATE_END
    y.left = x
    *slot = y
}
impl Tree {
    u0 mut.insert(i64 key) {
        if this.root == none { this.root = new Node(key, none, none, none); return }
        mut &mut Node cur = this.root?!
        loop {
            if key < cur.key {
                if some(l) = &mut cur.left { cur = l } else { cur.left = new Node(key, none, none, cur); break }
            } else {
                if some(r) = &mut cur.right { cur = r } else { cur.right = new Node(key, none, none, cur); break }
            }
        }
    }
    u0 mut.rotate_root() { rotate_left(&mut this.root) }
    u0 mut.rotate_below() { if some(r) = &mut this.root { rotate_left(&mut r.right) } }
    u0 mut.drop_left() { if some(r) = &mut this.root { r.left = none } }
}
u8 main() {
    mut t := Tree(none)
    t.insert(2)
    t.insert(1)
    t.insert(4)
    t.insert(3)
    t.insert(5)
MAIN
    0
}
"#;
    template.replace("ROTATE_END", rotate_end).replace("MAIN", main)
}

/// A write through a link to an owner slot is followed to the fields the link may point to: a rotation keeps
/// "a child's parent link points to its owner" and "a parent link points to the owner of its node", which prove
/// the destruction of a subtree.
#[test]
fn a_rotation_through_a_slot_link_keeps_the_parent_links() {
    let main = "t.rotate_root()\nt.rotate_below()\nt.drop_left()";
    let o = run(&tree("x.parent = &mut *y", main));
    for f in ["rotate_left", "drop_left", "insert", "main"] {
        assert_eq!(checks(&o, f), 0, "{f}");
    }
    // a rotation that leaves the parent link of the rotated node behind breaks them
    let o = run(&tree("", main));
    assert!(checks(&o, "drop_left") >= 1, "a parent link may point into the destroyed subtree from outside");
}

/// The report of a check that stays names the invariant that would have proven it, the write that breaks it, and
/// the `assume` that states what it would have shown.
#[test]
fn a_dropped_invariant_is_named_with_the_write_that_breaks_it() {
    // (the pushes are in a loop, whose head is a sync point: the invariant is dropped there, after `steal`)
    let steal = "u0 mut.steal(&mut List other) { this.tail = other.tail }";
    let o = run(&list(steal, "mut m := List::empty()\nm.steal(&mut l)\nfor i in 3..5 { l.push(i) }"));
    let reasons: Vec<crate::datastructures::instrumentation::Reason> = o
        .verdicts("push", RtKind::LifetimeCheck)
        .into_iter()
        .flat_map(|v| match v {
            Verdict::Residual(reasons) => reasons,
            _ => Vec::new(),
        })
        .collect();
    let details: Vec<&str> = reasons.iter().map(|r| r.detail.as_str()).collect();
    assert!(details.iter().any(|d| d.contains("the target of List.tail") && d.contains("in `steal` breaks it")), "{details:?}");
    let hints: Vec<&str> = reasons.iter().filter_map(|r| Some(r.remedy.as_ref()?.hint.as_str())).collect();
    assert!(hints.iter().any(|h| h.contains("`assume t.next == none`")), "{hints:?}");
}

/// The report of a check in a function that stores a pointer where the compiler does not follow it names that statement:
/// in the function itself, and where an invariant falls because of it.
#[test]
fn a_store_without_a_name_is_named_as_the_reason() {
    let give = "struct Other(i64 v)\n\
        u0 give([&mut [*mut Other]; 1] all, *mut Other n, *mut List _gone) {\n    all[0].push(n)\n}";
    let main = "g := new List(none, none)\nfor i in 0..3 { g.push(i) }\nmut others := new [*mut Other]\n\
        give([&mut others], new Other(9), g)";
    let o = run(&format!("{give}\n{}", list("", main)));
    let details = |f: &str| -> Vec<String> {
        let verdicts = o.verdicts(f, RtKind::LifetimeCheck).into_iter();
        let residual = verdicts.flat_map(|v| if let Verdict::Residual(reasons) = v { reasons } else { Vec::new() });
        residual.map(|r| r.detail).collect()
    };
    let (in_give, in_push) = (details("give"), details("push"));
    assert!(in_give.iter().any(|d| d.contains("not used in `give`") && d.contains("in `give`")), "{in_give:?}");
    let named = "a pointer is stored where the compiler does not follow it";
    assert!(in_push.iter().any(|d| d.contains(named) && d.contains("in `main` breaks it")), "{in_push:?}");
}

/// A tree whose nodes own their children in a growable array and link to their parent. `helpers` are further
/// functions, `main` the statements of `main` after the tree `1 → [2 → [4], 3]` is built.
fn kids_tree(helpers: &str, main: &str) -> String {
    let template = r#"struct Node(i64 id, [*mut Node] kids, ?&mut Node parent)
struct Tree(*mut Node root)
impl Node {
    u0 mut.add(i64 id) { this.kids.push(new Node(id, new [*mut Node], this)) }
    ?&mut Node mut.find(i64 id) {
        if this.id == id { return this }
        for i in 0..this.kids.len {
            if some(n) = this.kids[i].find(id) { return n }
        }
        none
    }
}
u0 drop_first(&mut Node p) {
    if p.kids.len > 0 { discard p.kids.swap_remove(0) }
}
?*mut Node take_first(&mut Node p) {
    if p.kids.len == 0 { return none }
    first := p.kids.swap_remove(0) else return none
    first.parent = none
    first
}
HELPERS
u8 main() {
    t := Tree(new Node(1, new [*mut Node], none))
    t.root.add(2)
    t.root.add(3)
    if some(n) = t.root.find(2) { n.add(4) }
MAIN
    0
}
"#;
    template.replace("HELPERS", helpers).replace("MAIN", main)
}

/// The lifetime checks of the tree's functions that stay.
fn tree_checks(o: &Out) -> usize {
    ["drop_first", "take_first", "main"].iter().map(|f| checks(o, f)).sum()
}

/// A parent link points to the node that holds the child in its array, if anywhere: the destruction of a subtree
/// and of the whole tree need no check, and no link is counted.
#[test]
fn children_in_an_array_link_up_to_their_holder() {
    let src = kids_tree("", "    drop_first(&mut *t.root)\n    if some(n) = t.root.find(3) { discard take_first(n) }");
    assert!(tree_checks(&without_invariants(&src)) >= 2, "checked without the invariants");
    let o = run(&src);
    assert_eq!(tree_checks(&o), 0);
    for f in ["add", "drop_first", "take_first", "main"] {
        assert!(!o.remaining_ops(f).contains(&RtKind::LinkCount), "{f}: {:?}", o.remaining_ops(f));
    }
}

/// What enters an array without the link to its new holder breaks the invariant: a node pushed by a helper that
/// only has a link to the array, an element replaced by a node that links elsewhere, a whole array moved or
/// swapped.
#[test]
fn a_child_that_enters_an_array_with_another_parent_keeps_the_checks() {
    let stale = "    fresh := new Node(7, new [*mut Node], none)\n    if some(n) = t.root.find(2) { fresh.parent = n }\n";
    let breakers = [
        ("u0 put(&mut [*mut Node] into, *mut Node n) { into.push(n) }", format!("{stale}    if some(n) = t.root.find(3) {{ put(&mut n.kids, fresh) }}")),
        ("", format!("{stale}    if some(n) = t.root.find(2) {{ if n.kids.len > 0 {{ discard replace(&mut n.kids[0], fresh) }} }}")),
        (
            "u0 steal(&mut Node a, &mut Node b) { a.kids = replace(&mut b.kids, new [*mut Node]) }",
            "    spare := new Node(9, new [*mut Node], none)\n    if some(n) = t.root.find(2) { steal(&mut *spare, n) }".to_string(),
        ),
        (
            "u0 exchange(&mut Node a, &mut Node b) { swap(&mut a.kids, &mut b.kids) }",
            "    spare := new Node(9, new [*mut Node], none)\n    if some(n) = t.root.find(2) { exchange(&mut *spare, n) }".to_string(),
        ),
    ];
    for (helper, main) in breakers {
        let o = run(&kids_tree(helper, &format!("{main}\n    drop_first(&mut *t.root)")));
        assert!(checks(&o, "drop_first") >= 1, "{helper}\n{main}");
    }
}

/// A node that no object holds may link anywhere. One in a variable of the destroying function is inspected (its
/// link may point into what is destroyed); one in a variable of a caller is a premise no callee can discharge.
#[test]
fn a_detached_child_in_a_variable_keeps_the_checks_of_what_it_may_link_to() {
    let take_stale = "?*mut Node take_stale(&mut Node p) {\n    if p.kids.len == 0 { return none }\n    p.kids.swap_remove(0)\n}";
    let held = "    mut ?*mut Node held = none\n    if some(n) = t.root.find(2) { held = take_stale(n) }\n";
    let in_frame = format!("{held}    if t.root.kids.len > 0 {{ discard t.root.kids.swap_remove(0) }}\n    discard held");
    assert!(checks(&run(&kids_tree(take_stale, &in_frame)), "main") >= 1);
    let in_caller = format!("{held}    drop_first(&mut *t.root)\n    discard held");
    assert!(checks(&run(&kids_tree(take_stale, &in_caller)), "drop_first") >= 1);
}

/// A destroyed object that owns others through an array has members the path has not named: a mirror pair across
/// the group's border keeps the check.
#[test]
fn a_group_with_an_array_of_owners_is_open() {
    let src = "struct Pair(i64 id, ?&mut Peer peer)\nstruct Peer(i64 id, ?&mut Pair pair)\nstruct Bag([*mut Pair] items)\n\
        u8 main() {\n    peer := new Peer(7, none)\n    {\n        mut bag := Bag(new [*mut Pair])\n        pair := new Pair(1, none)\n\
        pair.peer = &mut *peer\n        peer.pair = &mut *pair\n        bag.items.push(pair)\n    }\n\
        if some(p) = peer.pair { return p.id as u8 }\n    0\n}\n";
    assert!(checks(&run(src), "main") >= 1);
}

/// The list a call result was moved into is the list the next call works on: `find` returns a node of it.
#[test]
fn a_struct_moved_into_a_variable_is_still_that_object() {
    let methods = "?&mut Node mut.find(i64 v) {\nmut ?&mut Node cur = this.head\nwhile some(n) = cur {\nif n.value == v { return n }\ncur = n.next\n}\nnone\n}\n\
        u0 mut.insert_after(&mut Node at, i64 v) {\nnode := new Node(v, none, at)\n\
        if some(rest) = at.next { rest.prev = &mut *node; node.next = rest } else { this.tail = &mut *node }\nat.next = node\n}";
    let o = run(&list(methods, "l = List::empty()\nl.push(1)\nif some(n) = l.find(1) { l.insert_after(n, 3) }"));
    assert_eq!(checks(&o, "insert_after"), 0);
}

#[test]
fn an_unused_pub_method_that_breaks_an_invariant_keeps_the_checks() {
    // the method leaves the tail linked to a node of another list; nothing calls it
    let steal = "u0 mut.steal(&mut List other) { this.tail = other.tail }";
    let private = run(&list(&format!("{POP}\n{steal}"), "discard l.pop()"));
    assert_eq!(checks(&private, "pop"), 0, "a private method that cannot run breaks nothing");
    let public = run(&list(&format!("{POP}\npub {steal}"), "discard l.pop()"));
    assert!(checks(&public, "pop") > 0, "a `pub` method may be called by code that is not there yet");
}

/// A call between taking a child out and putting it back does not end what the caller knows: the callee is executed
/// as a part of the caller's window, so the child is still known to be one of this parent.
#[test]
fn a_callee_is_executed_as_a_part_of_the_callers_window() {
    let cycle = "u0 cycle(&mut Node n) {\n    if n.kids.len < 2 { return }\n    first := n.kids.swap_remove(0) else return\n    \
                 n.kids.push(first)\n}";
    let o = run(&kids_tree(cycle, "    cycle(&mut *t.root)\n    drop_first(&mut *t.root)"));
    assert_eq!(tree_checks(&o) + checks(&o, "cycle"), 0);
    // a helper that puts the child below another node leaves a parent link that does not point up
    let wrong = "u0 cycle(&mut Node n) {\n    if n.kids.len < 2 { return }\n    first := n.kids.swap_remove(0) else return\n    \
                 hang(&mut *n.kids[0], first)\n}\n\
                 u0 hang(&mut Node at, *mut Node child) { at.kids.push(child) }";
    let o = run(&kids_tree(wrong, "    cycle(&mut *t.root)\n    drop_first(&mut *t.root)"));
    assert!(tree_checks(&o) >= 1, "the invariant falls in the caller's window");
}

/// An object that no object holds has no parent link at a sync point, so a detached child in a variable of a
/// calling function does not keep the check of a destruction; a child that is passed with its link does.
#[test]
fn a_detached_child_has_no_parent_link() {
    let held = "    mut ?*mut Node held = none\n    if some(n) = t.root.find(2) { held = take_first(n) }\n";
    let o = run(&kids_tree("", &format!("{held}    drop_first(&mut *t.root)\n    discard held")));
    assert_eq!(tree_checks(&o), 0, "the child in `held` has `none` as its parent");
    // the receiving function holds the passed child, with its link, across the call that destroys
    let passed = "u0 keep(*mut Node child, &mut Node p) { drop_first(p) }\n\
                  ?*mut Node take_linked(&mut Node p) { p.kids.pop() }";
    let main = "    if some(n) = t.root.find(2) {\n        if some(c) = take_linked(n) { keep(c, &mut *t.root) }\n    }";
    assert!(checks(&run(&kids_tree(passed, main)), "drop_first") >= 1);
}

/// The report names a dropped invariant as one that would have proven a destruction only if the proof, run again
/// with it, bounds every link into the destroyed nodes; otherwise it says where the proof fails. A tail taken from
/// another list breaks "the tail is a node of its own list": the destruction of the head when the list runs empty
/// would be proven with it, that of the last node in front of it would not.
#[test]
fn a_dropped_invariant_is_named_as_enough_only_if_it_would_prove_the_check() {
    let steal = "u0 mut.steal(&mut List other) { this.tail = other.tail }";
    let main = "mut m := List::empty()\nm.push(4)\nm.steal(&mut l)\nfor i in 0..3 { discard l.pop() }";
    let o = run(&list(&format!("{POP}\n{steal}"), main));
    let details: Vec<String> = o
        .verdicts("pop", RtKind::LifetimeCheck)
        .into_iter()
        .flat_map(|v| match v {
            Verdict::Residual(reasons) => reasons.into_iter().map(|r| r.detail).collect(),
            _ => Vec::new(),
        })
        .collect();
    let named = "the links into the destroyed object would be known if this held everywhere: the target of List.tail";
    assert!(details.iter().any(|d| d.contains(named) && d.contains("in `steal` breaks it")), "{details:?}");
    let fails = "the proof fails because no invariant bounds the links in `List.tail` into the destroyed objects";
    assert!(details.iter().any(|d| d.contains(fails) && !d.contains("would be known")), "{details:?}");
}

/// A header stored inline in the node it heads: `Hdr` owns a `Node`, which holds a `Hdr` inline, so a `Hdr` owns a
/// `Hdr`, also when an owner field of the node (`extra`) owns nodes of its own. The `link` of the outer header may
/// point anywhere below it: the second move into `extra` destroys the nodes the first one moved there, the last of
/// which `l0.link` links to, and keeps its check.
#[test]
fn an_owner_in_a_struct_stored_inline_is_a_way_of_owning() {
    let src = r#"struct Hdr(?*mut Node child, ?&mut Node link)
struct Node(i64 value, Hdr h, ?*mut Node extra)

u0 push_front(&mut Hdr top, i64 v) {
    ?*mut Node old = top.child
    ?&mut Node last = top.link
    node := new Node(v, Hdr(old, last), none)
    &mut Node me = &mut *node
    top.child = some(node)
    if top.link == none { top.link = some(me) }
}

i64 work(i64 cnt) {
    mut l0 := Hdr(none, none)
    for i in 0..cnt { push_front(&mut l0, i + 1) }
    mut i64 s = cnt
    ?&mut Node f2 = l0.child
    if some(a) = f2 {
        a.extra = a.h.child
        a.h.link = none
    }
    ?&mut Node f3 = l0.child
    if some(a) = f3 {
        a.extra = a.h.child
        if some(t) = l0.link { s += t.value }
        l0.link = none
    }
    s
}

u8 main() {
    discard work(3)
    0
}
"#;
    assert_eq!(checks(&run(src), "work"), 1);
}

/// A list stored inline in an object that an owner field of the holder owns (`Top.o` owns an `Outer` that stores a
/// `List`), next to an owner field of the list type (`Top.spare`): `Top` owns the `List` that `cur` links to
/// through `o`, also when `spare` is `none`. Dropping `t.o` in that case destroys it, and reading `t.cur` keeps its
/// check; it does with `t.o` dropped unconditionally and with a second owner field of the list type.
#[test]
fn a_struct_stored_inline_below_the_holder_may_be_the_owned_one() {
    let cut = |guard: &str, spare2: &str| {
        let none2 = if spare2.is_empty() { "" } else { ", none" };
        format!(
            r#"struct Node(i64 value, ?*mut Node next)
struct List(?*mut Node head, i64 len)
struct Outer(List inner, ?*mut Node x)
struct Top(?*mut Outer o, ?*mut List spare, ?&mut List cur{spare2})

u0 fill(&mut Top t, i64 n) {{
    ob := new Outer(List(none, n), none)
    t.o = some(ob)
    ?&mut Outer ol = t.o
    if some(q) = ol {{ t.cur = some(&mut q.inner) }}
}}

i64 cut(&mut Top t) {{
    mut i64 v = 0
    if {guard} {{
        {{
            ?*mut Outer _gone = t.o
        }}
    }}
    if some(c) = t.cur {{ v = c.len }}
    t.cur = none
    v
}}

i64 work(i64 n) {{
    mut t := Top(none, none, none{none2})
    for i in 0..n {{ fill(&mut t, i + 5) }}
    cut(&mut t)
}}

u8 main() {{
    discard work(2)
    0
}}
"#
        )
    };
    for (guard, spare2) in [("t.spare == none", ""), ("true", ""), ("t.spare == none", ", ?*mut List spare2")] {
        assert_eq!(checks(&run(&cut(guard, spare2)), "cut"), 1, "{guard} {spare2}");
    }
}

/// `pop_front` as the scaling programs write it, with moves instead of `replace` ([`POP_FRONT`]): the old head is
/// moved out of `head` and destroyed, the new head hangs below `head` again.
const POP_FRONT_BY_MOVES: &str = "?i64 mut.pop_front() {\n\
    ?*mut Node old_head = this.head\n\
    if some(first) = old_head {\n\
    v := first.value\n\
    ?*mut Node next = first.next\n\
    if some(rest) = next { rest.prev = none; this.head = some(rest) } else { this.tail = none }\n\
    return some(v)\n\
    }\n\
    none\n}";

/// A list popped at the front and destroyed in one window: the new head hung below the old head at the start of
/// the window, which is destroyed now, so the chain of its owners at the start leads to the list through a dead
/// object and no `tail` of another list can link into it. Nodes that hung below another list at the start keep the
/// check of their destruction.
#[test]
fn a_list_popped_and_destroyed_in_one_window_needs_no_check() {
    let o = run(&list(POP_FRONT_BY_MOVES, "discard l.pop_front()"));
    assert_eq!((checks(&o, "main"), checks(&o, "pop_front")), (0, 0));
    let moved = "{\n    mut b := List::empty()\n    b.head = l.head\n    l.head = none\n}\nl.tail = none";
    let o = run(&list(POP_FRONT_BY_MOVES, &format!("discard l.pop_front()\n{moved}")));
    assert!(checks(&o, "main") >= 1, "the nodes hung below `l` at the start, and `l.tail` links to the last one");
}

/// The number of ownership checks of `f` that stay.
fn ownership_checks(o: &Out, f: &str) -> usize {
    o.verdicts(f, RtKind::OwnershipCheck).iter().filter(|v| matches!(v, Verdict::Residual(_))).count()
}

/// `remove` unlinks a node of the list: the rest of the list is taken from below the node and hung behind its
/// predecessor.
const REMOVE: &str = "u0 mut.remove(&mut Node at) {\n\
    mut rest := at.next\n\
    if some(r) = &mut rest { r.prev = at.prev } else { this.tail = at.prev }\n\
    if some(p) = at.prev { p.next = rest } else { this.head = rest }\n}";

/// An owner that is hung behind an object which owned it at the start of the window closes no cycle, as long as no
/// owner was stored in the window before: the rest of a list behind the predecessor of the unlinked node. Once the
/// list was hung below the rest, the predecessor may hang below it too, and the check stays.
#[test]
fn an_owner_taken_from_below_its_destination_needs_no_ownership_check() {
    let main = "l.push(3)\nif some(n) = l.tail { if some(m) = n.prev { l.remove(m) } }";
    let o = run(&list(REMOVE, main));
    assert_eq!(ownership_checks(&o, "remove"), 0);
    let hung_below = REMOVE.replace("r.prev = at.prev }", "r.prev = none; r.next = this.head }");
    let o = run(&list(&hung_below, main));
    assert!(ownership_checks(&o, "remove") >= 1, "the list hangs below `rest` when `rest` is hung behind `p`");
    let by_slot = REMOVE.replace("r.prev = at.prev }", "r.prev = none; slot := &mut r.next; *slot = this.head }");
    let o = run(&list(&by_slot, main));
    assert!(ownership_checks(&o, "remove") >= 1, "the same through a link to the slot");
}

/// A `swap` between two objects stores owners: the list that is swapped below the rest may hold the predecessor
/// the rest is then hung behind, so the check stays. A swap of one slot with itself, or of two variables, stores no
/// owner in an object, and the check is proven as without it.
#[test]
fn a_swap_between_two_holders_keeps_the_ownership_check_of_a_later_store() {
    let main = "l.push(3)\nif some(n) = l.tail { if some(m) = n.prev { l.remove(m) } }";
    let with = |swap: &str| REMOVE.replace("r.prev = at.prev }", &format!("r.prev = at.prev; {swap} }}"));
    let hung_below = with("r.prev = none; swap(&mut r.next, &mut this.head)");
    let o = run(&list(&hung_below, main));
    assert!(ownership_checks(&o, "remove") >= 3, "the two checks of the swap and that of the store");
    for harmless in ["swap(&mut this.head, &mut this.head)", "mut ?*mut Node a = none; mut ?*mut Node b = none; swap(&mut a, &mut b)"] {
        let o = run(&list(&with(harmless), main));
        assert_eq!(ownership_checks(&o, "remove"), 0, "{harmless}");
    }
}

/// `append` hangs a node it is given behind the tail.
const APPEND: &str = "u0 mut.append(*mut Node node) {\n\
    link := &mut *node\n\
    if some(t) = this.tail { t.next = node } else { this.head = node }\n\
    this.tail = link\n}";

/// An owner that a variable held at the start of the window, hung behind the target of a link with an `Owned`
/// invariant, closes no cycle if its type cannot hold the holder of that link: a node behind the tail of a list. A
/// caller that points the tail into the nodes of the appended chain breaks the invariant, and the check stays.
#[test]
fn an_unowned_owner_hung_behind_the_tail_needs_no_ownership_check() {
    let o = run(&list(APPEND, "l.append(new Node(3, none, none))"));
    assert_eq!(ownership_checks(&o, "append"), 0);
    let stale = "mut inner := new Node(8, none, none)\nl.tail = &mut *inner\nl.append(new Node(9, inner, none))";
    let o = run(&list(APPEND, stale));
    assert!(ownership_checks(&o, "append") >= 1, "the tail may be a node of the appended chain");
}

/// The type test of the rule above: a task that holds a queue may be the object above the tail it is hung behind
/// (`Owned(Queue.tail)` holds here too).
#[test]
fn an_owner_that_may_hold_the_queue_keeps_its_ownership_check() {
    let append = APPEND.replace("Node", "Task").replace('\n', "\n    ");
    let src = format!(
        "struct Task(i64 id, ?*mut Task next, Queue sub)\nstruct Queue(?*mut Task head, ?&mut Task tail)\n\
         impl Queue {{\n    {append}\n}}\n\
         u8 main() {{\n    mut a := new Task(1, none, Queue(none, none))\n    \
         a.sub.append(new Task(2, none, Queue(none, none)))\n    \
         mut q := Queue(none, none)\n    q.append(a)\n    0\n}}\n"
    );
    assert!(ownership_checks(&run(&src), "append") >= 1);
}

/// Two pools of cells. A cell owns a leaf that links back to it (`home`); the spare leaves of a pool are held by no
/// cell and link to none. `op` are the statements of `op(p, q, i, j)` behind `c := &mut *p.cells[i]`, `main` the
/// statements of `main` after the pools `a` (three cells) and `b` (one) are built.
fn pools(op: &str, main: &str) -> String {
    let indented = |text: &str, by: &str| text.lines().map(|l| format!("{by}{}\n", l.trim())).collect::<String>();
    let template = r#"struct Leaf(i64 v, ?&mut Cell home)
struct Cell(i64 id, *mut Leaf leaf)
struct Pool([*mut Leaf] spare, [*mut Cell] cells)
u0 add(&mut Pool p, i64 id) {
    c := new Cell(id, new Leaf(id * 10, none))
    c.leaf.home = some(&mut *c)
    p.cells.push(c)
    p.spare.push(new Leaf(id * 10 + 1, none))
}
u0 drop_cell(&mut Pool p) { discard p.cells.pop() }
u0 op(&mut Pool p, &mut Pool q, usize i, usize j) {
    if i < p.cells.len {
        c := &mut *p.cells[i]
OP    }
}
u8 main() {
    a := new Pool(new [*mut Leaf], new [*mut Cell])
    for i in 1..4 { add(&mut *a, i) }
    b := new Pool(new [*mut Leaf], new [*mut Cell])
    add(&mut *b, 5)
MAIN    0
}
"#;
    template.replace("OP", &indented(op, "        ")).replace("MAIN", &indented(main, "    "))
}

/// Spare leaves are swapped between the two pools and their links cleared, each statement behind its own guards:
/// every round multiplies the paths of the body (the two arrays may be one), and four rounds are more than the
/// window check follows as one piece.
fn guarded_swaps(rounds: usize) -> String {
    let round = "if j < p.spare.len && i < q.spare.len { swap(&mut p.spare[j], &mut q.spare[i]) }\n\
                 if j < p.spare.len { p.spare[j].home = none }\n\
                 if i < q.spare.len { q.spare[i].home = none }\n";
    round.repeat(rounds)
}

/// All lifetime checks of the pool program that stay.
fn pool_checks(o: &Out) -> usize {
    ["add", "drop_cell", "op", "main"].iter().map(|f| checks(o, f)).sum()
}

/// A body with too many paths is executed in pieces: its joins end its windows, and the invariants that hold at
/// every join are kept. With them the program needs no check, as it does when the body is short enough to be
/// executed whole.
#[test]
fn a_body_with_too_many_paths_keeps_the_invariants_that_hold_at_its_joins() {
    let main = "op(&mut *a, &mut *b, 2, 0)\ndrop_cell(&mut *a)";
    let whole = run(&pools(&format!("{}c.leaf.home = some(c)", guarded_swaps(1)), main));
    assert_eq!(pool_checks(&whole), 0, "one round is executed whole");
    let pieces = run(&pools(&format!("{}c.leaf.home = some(c)", guarded_swaps(4)), main));
    assert_eq!(pool_checks(&pieces), 0, "four rounds are executed in pieces");
    for f in ["op", "drop_cell", "main"] {
        assert!(!pieces.remaining_ops(f).contains(&RtKind::LinkCount), "{f}: {:?}", pieces.remaining_ops(f));
    }
}

/// A join of such a body is a sync point: an invariant that does not hold there is dropped, also if a later piece
/// re-establishes it, and the report names the join. Here a spare leaf links to a cell of the other pool over the
/// joins of the last three rounds.
#[test]
fn an_invariant_that_is_broken_at_a_join_of_a_body_in_pieces_is_dropped() {
    let op = |last: &str| format!("if j < q.spare.len {{ q.spare[j].home = some(c) }}\n{}{last}", guarded_swaps(4));
    let main = "op(&mut *a, &mut *b, 2, 0)\ndrop_cell(&mut *a)";
    for last in ["discard 0", "if j < q.spare.len { q.spare[j].home = none }\nif j < p.spare.len { p.spare[j].home = none }"] {
        let o = run(&pools(&op(last), main));
        assert!(checks(&o, "drop_cell") >= 1, "the cell may go while a spare leaf of the other pool links to it:\n{last}");
        let details: Vec<String> = o
            .verdicts("drop_cell", RtKind::LifetimeCheck)
            .into_iter()
            .flat_map(|v| match v {
                Verdict::Residual(reasons) => reasons,
                _ => Vec::new(),
            })
            .map(|r| r.detail)
            .collect();
        assert!(details.iter().any(|d| d.contains("at a join of the many paths of op")), "{details:?}");
    }
}

/// What a piece knew ends with it: a link that was taken before a join is a link of unknown origin behind it, and a
/// write through it may reach the `home` of any leaf.
#[test]
fn a_link_taken_in_one_piece_is_of_unknown_origin_in_the_next() {
    let op = format!("{}if j < q.spare.len {{\nh := &mut q.spare[j].home\nif i > 5 {{ discard 0 }}\n*h = some(c)\n}}", guarded_swaps(4));
    let o = run(&pools(&op, "op(&mut *a, &mut *b, 2, 0)\ndrop_cell(&mut *a)"));
    assert!(checks(&o, "drop_cell") >= 1, "a spare leaf of `b` links to the cell that `a` drops");
}

/// Rooms owned by a growable array in a variable of `FUNC` (`main` if it has no parameters), linked to each other,
/// and a player who walks through them, takes an item and drops it through the link to the room it is in (the
/// links into the rooms are left to the object invariants); `BODY` and `TAIL` complete `FUNC`.
fn rooms(params: &str, body: &str, tail: &str) -> String {
    let func = if params.is_empty() { "u8 main()".to_string() } else { format!("u0 build({params})") };
    let main = if params.is_empty() { "" } else { "u8 main() {\n    mut h := Hold(none)\n    build(&mut h)\n    0\n}\n" };
    format!(
        "struct Item(i64 w)
struct Room(i64 id, ?&mut Room north, ?&mut Room south, [*Item] items)
struct Player(&mut Room here, [*Item] bag)
struct Hold(?&mut Room at)
u0 connect(&mut Room a, &mut Room b) {{
    a.north = some(b)
    b.south = some(a)
}}
impl Player {{
    u0 mut.go() {{
        if some(n) = this.here.north {{ this.here = n }}
    }}
    u0 mut.take() {{
        if some(it) = this.here.items.pop() {{ this.bag.push(it) }}
    }}
    u0 mut.put() {{
        if some(it) = this.bag.pop() {{ this.here.items.push(it) }}
    }}
}}
{func} {{
    {body}
    mut rooms := new [*mut Room]
    for i in 0..3 {{ rooms.push(new Room(i, none, none, new [*Item])) }}
    rooms[1].items.push(new Item(3))
    connect(&mut *rooms[0], &mut *rooms[1])
    connect(&mut *rooms[1], &mut *rooms[2])
    mut p := Player(&mut *rooms[0], new [*Item])
    p.go()
    p.take()
    p.go()
    p.put()
    {tail}
    {ret}
}}
{main}"
,
        ret = if params.is_empty() { "0" } else { "" }
    )
}

/// A structure destroyed at the end of the function that built it, which hands none of its types out: every link
/// into it is held by what is destroyed with it (module documentation, "Frame exits").
#[test]
fn a_structure_destroyed_where_it_was_built_needs_no_check() {
    assert_eq!(checks(&run(&rooms("", "", "")), "main"), 0);
    // (without the rule, nothing bounds the links into the rooms of an array in a variable)
    assert_eq!(checks(&without_invariants(&rooms("", "", "")), "main"), 1);
}

/// A parameter whose type can hold a link into the rooms keeps the check: the caller's `Hold` may point into them.
#[test]
fn a_parameter_that_can_link_into_the_structure_keeps_the_check() {
    let o = run(&rooms("&mut Hold h", "", "h.at = some(&mut *rooms[0])"));
    assert_eq!(checks(&o, "build"), 1);
}

/// Only the exit of the function is judged by the types: a structure destroyed earlier, while a variable that can
/// link into it lives on, keeps its check.
#[test]
fn a_structure_destroyed_before_the_exit_keeps_the_check() {
    let o = run(&rooms("", "mut h := Hold(none)\n{", "h.at = some(&mut *rooms[0])\n}\nh.at = none"));
    assert_eq!(checks(&o, "main"), 1);
}

/// A function that starts a task is left out: the task may link into its variables until the join.
#[test]
fn a_function_that_starts_a_task_keeps_the_check() {
    let o = run(&format!("use std.thread\n{}", rooms("", "", "t := thread::spawn { 1 }\ndiscard t->join()")));
    assert_eq!(checks(&o, "main"), 1);
}

/// The destruction checks of `f` that the types of the frames prove at its exits, by themselves (without the
/// premises the other analyses add).
fn frame_exit_proofs(src: &str, f: &str) -> usize {
    let (program, typed, mir) = build_mir(src, true);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let is_f = |d: &DefId| program.def(*d).name == f && program.def(*d).module == program.root;
    super::super::object_invariants::frame_exit_proofs(&rel, &mir.bodies).iter().filter(|id| is_f(&id.item)).count()
}

/// A task that is given a value links to what that value links to, also when the value is moved into it: a holder
/// of a link to a local of the frame that is moved into a task keeps the exit check of the local, and so does a
/// holder of a link to an element of an array of the frame (the task may still read it after the return).
#[test]
fn a_value_moved_into_a_task_keeps_what_it_links_to_checked() {
    let go = |hold: &str, body: &str| {
        format!(
            "use std.thread\nstruct Room(i64 id)\nstruct {hold}\n\
             Future[i64] go(*mut Hold h) {{\n thread::spawn {{\n hh := h\n mut i64 s = 0\n {body}\n s\n }}\n}}\n"
        )
    };
    let main = "u8 main() {\n f := build()\n discard f->join()\n 0\n}";
    let sync_local = go("Hold(?&sync Room at)", "if some(r) = hh.at { lock r as v { s += v.id } }")
        + "Future[i64] build() {\n sync Room r = Room(4)\n h := new Hold(none)\n h.at = some(&r)\n go(h)\n}\n"
        + main;
    assert_eq!(frame_exit_proofs(&sync_local, "build"), 0);
    let element = go("Hold(?&Room at)", "if some(r) = hh.at { s += r.id }")
        + "Future[i64] build() {\n mut rooms := new [*mut Room]\n rooms.push(new Room(4))\n h := new Hold(none)\n\
           h.at = some(&*rooms[0])\n go(h)\n}\n"
        + main;
    assert_eq!(frame_exit_proofs(&element, "build"), 0);
    assert!(checks(&run(&element), "build") >= 1);
}

/// A structure that receives an object from a parameter keeps the check: the caller may still link into it
/// (`h` in `main`), and nothing in this frame says otherwise.
#[test]
fn a_structure_holding_an_object_from_a_parameter_keeps_the_check() {
    let o = run("struct Room(i64 id, ?&mut Room north)\n\
         struct Hold(?&mut Room at)\n\
         u0 keep(*mut Room r) {\n mut rooms := new [*mut Room]\n rooms.push(r)\n}\n\
         u8 main() {\n r := new Room(1, none)\n mut h := Hold(none)\n h.at = some(&mut *r)\n keep(r)\n h.at = none\n 0\n}");
    assert_eq!(checks(&o, "keep"), 1);
}

/// Rooms as in [`rooms`], built and destroyed by `build(PARAMS)`, with a `char` in a field of their own (`FIELDS`
/// adds an array of them); `TAIL` ends `build`, `main` calls it with `ARGS` after `SETUP`.
fn lettered_rooms(params: &str, fields: &str, tail: &str, setup: &str, args: &str) -> String {
    let src = rooms("&mut Hold h", "", tail)
        .replace("struct Room(i64 id,", &format!("struct Room(char id, {fields}"))
        .replace("new Room(i,", if fields.is_empty() { "new Room('a'," } else { "new Room('a', ['b', 'c'], new [char]," })
        .replace("&mut Hold h", params)
        .replace("mut h := Hold(none)\n    build(&mut h)", &format!("{setup}\n    build({args})"));
    format!("struct Text(?[]char s)\n{src}")
}

/// A slice parameter points into arrays only: rooms that hold its element type in a field of their own, but in no
/// array a slice can view, are destroyed at the exit without a check (module documentation, "Frame exits").
#[test]
fn a_slice_parameter_does_not_reach_single_fields() {
    let o = run(&lettered_rooms("[]char src", "", "", "", "\"text\""));
    assert_eq!(checks(&o, "build"), 0);
    // a link to a `char` may point into the field of a room
    let o = run(&lettered_rooms("&char at", "", "", "c := 'x'", "&c"));
    assert_eq!(checks(&o, "build"), 1);
}

/// A slice of the fixed array in a room, or of its growable array, handed out through a parameter keeps the check:
/// the caller's `Text` points into the room.
#[test]
fn a_slice_of_an_array_in_the_structure_keeps_the_check() {
    let fields = "[char; 2] pair, [char] more, ";
    for tail in ["t.s = some(&rooms[0].pair)", "t.s = some(&rooms[0].more)"] {
        let o = run(&lettered_rooms("&mut Text t", fields, tail, "mut t := Text(none)", "&mut t"));
        assert_eq!(checks(&o, "build"), 1, "{tail}");
    }
}

/// A program that may reinterpret memory behind a raw pointer as a slice of `char` may have a slice into a single
/// field: its slices of `char` are taken to point anywhere a `char` is stored, and the check stays.
#[test]
fn a_slice_that_unsafe_code_may_forge_keeps_the_check() {
    let src = lettered_rooms("[]char src", "", "", "", "\"text\"");
    assert_eq!(checks(&run(&format!("u0 forge(#[]char p) {{}}\n{src}")), "build"), 1);
}

/// Unsafe code may view a single `char` field as an array through a cast between raw pointer types (`#char as
/// #[char; 1]`), and then as a slice: a raw pointer to an array of `char` makes slices of `char` reach every `char`.
#[test]
fn a_slice_over_a_field_viewed_as_an_array_keeps_the_check() {
    let src = lettered_rooms("[]char src", "", "", "", "\"text\"");
    assert_eq!(checks(&run(&format!("u0 view(#char p) {{ q := p as #[char; 1] }}\n{src}")), "build"), 1);
}

/// A cast between raw pointer types may view the storage of one type as an array of another (`#i64 as #[u8; 8]`):
/// slices of `u8` then also reach the rooms, which hold an `i64` but no `u8`.
#[test]
fn a_slice_over_a_punned_field_keeps_the_check() {
    let src = rooms("[]u8 src", "", "").replace("mut h := Hold(none)\n    build(&mut h)", "build(&[1u8, 2])");
    assert_eq!(checks(&run(&src), "build"), 0);
    assert_eq!(checks(&run(&format!("u0 view(#i64 p) {{ q := p as #[u8; 8] }}\n{src}")), "build"), 1);
}

/// A link to a struct that is stored in a node reads what is written when the struct is overwritten as a whole through
/// the node: `mark.set` is true behind the store, and `victim` links to the destroyed node. The struct lies in a field,
/// in a struct in a field, in an array, in a tuple.
#[test]
fn a_struct_overwritten_as_a_whole_changes_what_a_link_to_it_reads() {
    let kept = |field: &str, value: &dyn Fn(bool) -> String, link: &str| {
        let src = format!(
            r#"struct Mark(i64 row, u1 set)
struct Place(i64 page, Mark mark)
struct Node({field} held, u32 id, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head)
impl List {{
    u0 mut.push() {{
        n := new Node({}, 0, none, none)
        if some(old) = this.head {{
            old.prev = some(&mut *n)
            n.next = some(old)
        }}
        this.head = some(n)
    }}
}}
u32 cut(&mut Node at, &mut Mark mark) {{
    mut ?&mut Node victim = none
    mark.set = false
    at.held = {}
    if mark.set {{ victim = at.next }}
    if some(n) = at.next {{
        if some(rest) = n.next {{
            rest.prev = some(at)
            at.next = some(rest)
        }}
        n.prev = none
    }}
    if some(v) = victim {{ return v.id }}
    0
}}
u8 main() {{
    mut l := List(none)
    for _ in 0..4 {{ l.push() }}
    ?&mut Node first = l.head
    if some(at) = first {{
        mark := &mut at.held{link}
        discard cut(at, mark)
    }}
    0
}}
"#,
            value(false),
            value(true)
        );
        checks(&run(&src), "cut") >= 1
    };
    assert!(kept("Mark", &|b| format!("Mark(1, {b})"), ""));
    assert!(kept("Place", &|b| format!("Place(0, Mark(1, {b}))"), ".mark"));
    assert!(kept("[Mark; 2]", &|b| format!("[Mark(1, {b}), Mark(2, {b})]"), "[0]"));
    assert!(kept("(u32, Mark)", &|b| format!("(0, Mark(1, {b}))"), ".1"));
    assert!(kept("[(u32, Mark); 2]", &|b| format!("[(0, Mark(1, {b})), (1, Mark(2, {b}))]"), "[0].1"));
    assert!(kept("(u32, Place)", &|b| format!("(0, Place(0, Mark(1, {b})))"), ".1.mark"));
}

/// An optional struct whose payload was named is `none` after it was set to `none`, directly or through a link to the
/// optional: the branch for `none` is taken, and `victim` links to the destroyed node.
#[test]
fn an_optional_struct_set_to_none_holds_no_struct() {
    let kept = |clear: &str| {
        let src = format!(
            r#"@affine struct Mark(i64 row, u1 set)
struct Node(?Mark mark, u32 id, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head)
impl List {{
    u0 mut.push() {{
        n := new Node(some(Mark(1, true)), 0, none, none)
        if some(old) = this.head {{
            old.prev = some(&mut *n)
            n.next = some(old)
        }}
        this.head = some(n)
    }}
}}
u32 cut(&mut Node at) {{
    mut ?&mut Node victim = none
    if some(mark) = &mut at.mark {{ mark.set = false }}
    {clear}
    if some(_) = &mut at.mark {{}} else {{ victim = at.next }}
    if some(n) = at.next {{
        if some(rest) = n.next {{
            rest.prev = some(at)
            at.next = some(rest)
        }}
        n.prev = none
    }}
    if some(v) = victim {{ return v.id }}
    0
}}
u8 main() {{
    mut l := List(none)
    for _ in 0..4 {{ l.push() }}
    ?&mut Node first = l.head
    if some(at) = first {{ discard cut(at) }}
    0
}}
"#
        );
        checks(&run(&src), "cut")
    };
    assert_eq!(kept("at.mark = none"), 1);
    assert_eq!(kept("whole := &mut at.mark\n    *whole = none"), 1);
}

/// What is known survives the store of a struct that no known link can point into: `victim` stays `none` where the
/// overwritten struct is not of the type `mark` links to, and where it is a variable nothing links to.
#[test]
fn a_store_no_link_can_reach_keeps_what_is_known() {
    let kept = |store: &str| {
        let src = format!(
            r#"struct Mark(u1 set)
struct Size(i64 width)
struct Node(Mark mark, Size size, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head)
impl List {{
    u0 mut.push() {{
        n := new Node(Mark(false), Size(1), none, none)
        if some(old) = this.head {{
            old.prev = some(&mut *n)
            n.next = some(old)
        }}
        this.head = some(n)
    }}
}}
i64 cut(&mut Node at, &mut Mark mark) {{
    mut ?&mut Node victim = none
    mark.set = false
    {store}
    if mark.set {{ victim = at.next }}
    if some(n) = at.next {{
        if some(rest) = n.next {{
            rest.prev = some(at)
            at.next = some(rest)
        }}
        n.prev = none
    }}
    if some(v) = victim {{ return v.size.width }}
    0
}}
u8 main() {{
    mut l := List(none)
    for _ in 0..4 {{ l.push() }}
    ?&mut Node first = l.head
    if some(at) = first {{
        mark := &mut at.mark
        discard cut(at, mark)
    }}
    0
}}
"#
        );
        checks(&run(&src), "cut")
    };
    assert_eq!(kept("at.size = Size(2)"), 0);
    assert_eq!(kept("mut own := Mark(false)\n    own = Mark(true)\n    if !own.set { return 1 }"), 0);
    assert_eq!(kept("at.mark = Mark(false)"), 0);
}

/// A link to a struct that is stored in a destroyed node dangles, also where the function has not named the struct as a
/// part of the node: in a field (`MARK mark`), in a struct in a field, in an array, in a growable array. The list and
/// the link to the struct are parameters, and the link is written in front of the destruction and read behind it.
#[test]
fn a_link_to_a_struct_stored_in_the_destroyed_node_keeps_the_check() {
    let kept = |field: &str, value: &str, link: &str| {
        let src = format!(
            r#"struct Mark(i64 row, i64 column)
struct Place(i64 page, Mark mark)
struct Node({field}, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head)
impl List {{
    u0 mut.push() {{
        n := new Node({value}, none, none)
        if some(old) = this.head {{
            old.prev = some(&mut *n)
            n.next = some(old)
        }}
        this.head = some(n)
    }}
    u0 mut.drop_next(&mut Node at, &mut Mark mark) {{
        mark.row += 1
        if some(n) = at.next {{
            if some(rest) = n.next {{
                rest.prev = some(at)
                at.next = some(rest)
            }}
            n.prev = none
        }}
        mark.row += 1
    }}
}}
u8 main() {{
    mut l := List(none)
    for _ in 0..4 {{ l.push() }}
    ?&mut Node first = l.head
    if some(at) = first {{
        ?&mut Node second = at.next
        if some(n) = second {{ l.drop_next(at, {link}) }}
    }}
    0
}}
"#
        );
        checks(&run(&src), "drop_next") >= 1
    };
    assert!(kept("Mark mark", "Mark(1, 2)", "&mut n.mark"));
    assert!(kept("Place place", "Place(0, Mark(1, 2))", "&mut n.place.mark"));
    assert!(kept("[Mark; 2] marks", "[Mark(1, 2), Mark(3, 4)]", "&mut n.marks[1]"));
    assert!(kept("[Mark] marks", "[Mark(1, 2)]", "&mut n.marks[0]"));
}

/// A list whose nodes hold a value of type `held`, with a second structure `links` that links into every node (`store`);
/// `drop_newest` does `before` and destroys the first node, whose link stays behind.
fn list_linked_into(held: &str, value: &str, links: (&str, &str), store: &str, before: &str) -> String {
    let (ty, empty) = links;
    format!(
        r#"struct Mark(i64 id, i64 row)
struct Place(i64 page, Mark mark)
struct Node({held} held, ?*mut Node next)
struct Table(?*mut Node first, {ty} links)
impl Table {{
    u0 mut.push(i64 id) {{
        n := new Node({value}, none)
        {store}
        if some(old) = this.first {{ n.next = some(old) }}
        this.first = some(n)
    }}
    u0 mut.drop_newest() {{
        if some(n) = this.first {{
            {before}
            if some(rest) = n.next {{ this.first = some(rest) }} else {{ this.first = none }}
        }}
    }}
    u0 mut.forget(i64 id) {{
        for i in 0..this.links.len {{
            if this.links[i].id == id {{
                discard this.links.swap_remove(i)
                return
            }}
        }}
    }}
}}
u8 main() {{
    mut t := Table(none, {empty})
    for i in 0..3 {{ t.push(i as i64) }}
    t.drop_newest()
    t.forget(1)
    0
}}
"#
    )
}

/// An array of links to structs that lie inside the nodes of a list: the destruction of a node takes its struct with it,
/// so the links in the array keep the check, wherever the struct lies in the node and whatever the function names.
#[test]
fn an_array_of_links_into_the_destroyed_node_keeps_the_check() {
    let kept = |held: &str, value: &str, path: &str, before: &str| {
        let store = format!("this.links.push(&mut n.held{path})");
        let src = list_linked_into(held, value, ("[&mut Mark]", "new [&mut Mark]"), &store, before);
        checks(&run(&src), "drop_newest") >= 1
    };
    assert!(kept("Mark", "Mark(id, 0)", "", ""));
    assert!(kept("Mark", "Mark(id, 0)", "", "n.held.row += 1"));
    assert!(kept("Place", "Place(0, Mark(id, 0))", ".mark", ""));
    assert!(kept("(u32, Mark)", "(0, Mark(id, 0))", ".1", ""));
    assert!(kept("[Mark; 2]", "[Mark(id, 0), Mark(9, 0)]", "[0]", ""));
    assert!(kept("[Mark]", "[Mark(id, 0)]", "[0]", ""));
}

/// The key a link is found by changes when the struct that holds it is overwritten as a whole: taking out the links with
/// the old key says nothing about the struct any more.
#[test]
fn an_overwritten_struct_has_another_key() {
    let store = "this.links.push(&mut n.held)";
    let before = "id := n.held.id\n            n.held = Mark(500, 0)\n            this.forget(id)";
    let src = list_linked_into("Mark", "Mark(id, 0)", ("[&mut Mark]", "new [&mut Mark]"), store, before);
    assert!(checks(&run(&src), "drop_newest") >= 1);
}

/// A list whose nodes have a further field of type `held` (with the start value `init`), and `f`, which takes the first
/// node `a` and the node `g` it owned out of the list and links to `a` while it executes `steps` and destroys `g`.
fn former_owner(held: &str, init: &str, steps: &str) -> usize {
    let src = format!(
        r#"enum Slot(Empty, Full(*mut Node))
struct Node(u32 id, ?*mut Node next, ?&mut Node prev, {held} spare)
struct List(?*mut Node first)
impl List {{
    u0 mut.push(u32 id) {{
        n := new Node(id, none, none, {init})
        if some(old) = this.first {{
            old.prev = some(&mut *n)
            n.next = some(old)
        }}
        this.first = some(n)
    }}
}}
u32 f(*mut Node a) {{
    link := &*a
    g := a.next else return 0
    a.next = none
    g.prev = none
    {steps}
    {{ _gone := g }}
    link.id
}}
u8 main() {{
    mut l := List(none)
    for i in 0..4 {{ l.push(i) }}
    x := l.first else return 1
    l.first = none
    discard f(x)
    0
}}
"#
    );
    checks(&run(&src), "f")
}

/// The former owner of a node is moved into that node and destroyed with it: that it owned the node when the window
/// started says nothing about the time after.
#[test]
fn a_former_owner_moved_into_what_it_owned_keeps_the_check() {
    let array = |steps: &str| former_owner("[?*mut Node; 2]", "[none, none]", steps);
    assert!(array("g.spare = [none, some(a)]") >= 1);
    assert!(array("g.spare[1] = some(a)") >= 1);
    assert!(array("w := new Node(9, some(a), none, [none, none])\n    g.spare = [none, some(w)]") >= 1);
    assert!(former_owner("Slot", "Empty", "g.spare = Full(a)") >= 1);
    assert!(former_owner("?*mut Node", "none", "g.spare = some(a)") >= 1);
    assert!(former_owner("(u32, ?*mut Node)", "(0, none)", "g.spare = (1, some(a))") >= 1);
    assert!(former_owner("[*mut Node]", "new [*mut Node]", "g.spare.push(a)") >= 1);
    assert!(former_owner("[*mut Node]", "new [*mut Node]", "mut v := new [*mut Node]\n    v.push(a)\n    g.spare = v") >= 1);
}

/// Where the former owner stays in its variable, or moves to another variable, it survives what it owned.
#[test]
fn a_former_owner_that_stays_in_a_variable_needs_no_check() {
    let array = |steps: &str| former_owner("[?*mut Node; 2]", "[none, none]", steps);
    assert_eq!(array("g.id = 1"), 0);
    assert_eq!(array("_b := a"), 0);
}

/// A tree whose nodes have a further field of type `held`, and a function `f` that takes children out of nodes, destroys
/// a node and reads the link of a child to its parent.
fn orphan(held: &str, init: &str, f: &str, call: &str) -> usize {
    let src = format!(
        r#"enum Slot(Empty, Full(*mut Node))
struct Node(u32 id, ?*mut Node left, ?*mut Node right, ?&mut Node parent, {held} spare)
*mut Node leaf(u32 id) {{ new Node(id, none, none, none, {init}) }}
u0 set_left(&mut Node p, *mut Node k) {{
    k.parent = some(p)
    p.left = some(k)
}}
u0 set_right(&mut Node p, *mut Node k) {{
    k.parent = some(p)
    p.right = some(k)
}}
u32 parent_id(&mut Node c) {{
    mut id := 0u32
    if some(p) = c.parent {{ id = p.id }}
    c.parent = none
    id
}}
{f}
u8 main() {{
    a := leaf(1)
    set_left(&mut *a, leaf(2))
    set_right(&mut *a, leaf(3))
    {call}
    0
}}
"#
    );
    checks(&run(&src), "f")
}

/// The node a child links to lies below the destroyed node in a field the check does not follow: it was moved there, is
/// new there, or was there before and only lost the child. The child survives, with a link to it.
#[test]
fn a_child_of_a_node_destroyed_unseen_keeps_the_check() {
    for (held, init, full) in [("[?*mut Node; 2]", "[none, none]", ["[none, some(", ")]"]), ("Slot", "Empty", ["Full(", ")"])] {
        let hold = |n: &str| full.join(n);
        let moved = format!(
            "u32 f(*mut Node a) {{
    g := a.left else return 0
    a.left = none
    g.parent = none
    c := a.right else return 0
    a.right = none
    g.spare = {}
    {{ _gone := g }}
    parent_id(&mut *c)
}}",
            hold("a")
        );
        assert!(orphan(held, init, &moved, "discard f(a)") >= 1, "moved into {held}");
        let new = format!(
            "u32 f(*mut Node g) {{
    n := leaf(5)
    c := leaf(6)
    c.parent = some(&mut *n)
    g.spare = {}
    {{ _gone := g }}
    parent_id(&mut *c)
}}",
            hold("n")
        );
        assert!(orphan(held, init, &new, "discard f(a)") >= 1, "new in {held}");
        let before = "u32 f(*mut Node g, &mut Node x) {
    c := x.left else return 0
    x.left = none
    { _gone := g }
    parent_id(&mut *c)
}";
        let call = format!(
            "?&mut Node l = some(&mut *a)
    g := leaf(4)
    g.spare = {}
    if some(x) = l {{ discard f(g, x) }}",
            hold("a")
        );
        assert!(orphan(held, init, before, &call) >= 1, "in {held} before");
    }
}

/// The object behind a link that is moved into a call, or returned, stays where it is: `b` is held by `o`, while its child,
/// which is taken out of it, links to it. That link dangles once `o` is destroyed.
#[test]
fn an_object_whose_link_is_passed_on_is_not_passed_on_itself() {
    let kept = |callee: &str, call: &str| {
        let src = format!(
            r#"struct Node(u32 id, ?*mut Node left, ?&mut Node parent)
struct Outer(u32 id, ?*mut Node held)
u0 set_left(&mut Node p, *mut Node k) {{
    k.parent = some(p)
    p.left = some(k)
}}
{callee}
u32 f(*mut Outer o) {{
    ?&mut Node m = o.held
    n := m else return 0
    {call}
    {{ _gone := o }}
    mut out := 0u32
    if some(p) = c.parent {{ out = p.id }}
    c.parent = none
    out
}}
u8 main() {{
    o := new Outer(1, none)
    b := new Node(2, none, none)
    set_left(&mut *b, new Node(3, none, none))
    o.held = some(b)
    discard f(o)
    0
}}
"#
        );
        checks(&run(&src), "f") >= 1
    };
    let take = "?*mut Node take(&mut Node n, u32 depth) {
    if depth > 0 { return take(n, depth - 1) }
    k := n.left else return none
    n.left = none
    some(k)
}";
    assert!(kept(take, "c := take(n, 2) else return 0"));
    let same = "&mut Node same(&mut Node n, u32 depth) {
    if depth > 0 { return same(n, depth - 1) }
    n
}";
    assert!(kept(same, "x := same(n, 2)\n    c := x.left else return 0\n    x.left = none"));
    // the link in an optional, and in a struct: the struct is passed on, not what it links to
    let maybe = take.replace("&mut Node n, u32", "?&mut Node at, u32").replace("take(n, depth", "take(at, depth").replace("    k := n", "    n := at else return none\n    k := n");
    assert!(kept(&maybe, "c := take(some(n), 2) else return 0"));
    let wrapped = format!("struct Ref(?&mut Node to)\n{}", maybe.replace("?&mut Node at", "Ref at").replace(":= at else", ":= at.to else"));
    assert!(kept(&wrapped, "c := take(Ref(some(n)), 2) else return 0"));
}

/// An object that is passed on by its owner is held by nothing on the way, also in an optional: the scheduler may
/// still link to the task it hands out, and to the one it gets back.
#[test]
fn an_owner_that_is_passed_on_leaves_the_object_free() {
    let src = r#"struct Task(u32 id, ?*mut Task next)
struct Sched(?*mut Task ready, ?&mut Task last)
?*mut Task hand(*mut Task t, u32 depth) {
    if depth > 0 { return hand(t, depth - 1) }
    some(t)
}
?*mut Task take(&mut Sched s, u32 depth) {
    if depth > 0 { return take(s, depth - 1) }
    t := s.ready else return none
    s.ready = t.next
    t.next = none
    s.last = some(&mut *t)
    hand(t, 1)
}
u0 push(&mut Sched s, u32 id) {
    t := new Task(id, none)
    t.next = s.ready
    s.ready = some(t)
}
u32 finish(*mut Task t, u32 depth) {
    if depth > 0 { return finish(t, depth - 1) }
    t.id
}
u8 main() {
    mut s := Sched(none, none)
    for i in 0..4 { push(&mut s, i) }
    for _ in 0..9 {
        t := take(&mut s, 1) else break
        s.last = none
        discard finish(t, 1)
    }
    0
}
"#;
    run(src);
    let proven = last_proven();
    let free = "the target of Sched.last is owned by its holder or held by no object";
    assert!(proven.iter().any(|c| c == free), "{proven:#?}");
}

/// `main` creates the nodes `a` and `g` and executes `steps`, which destroy `g`; `held` is the type of a further field of
/// the nodes, `init` its start value. No struct field holds a link to a node.
fn variable_link(held: &str, init: &str, steps: &str) -> usize {
    let src = format!(
        r#"enum Slot(Empty, Full(*mut Node))
struct Node(usize slot, u32 id, ?*mut Node next, {held} box)
u8 main() {{
    a := new Node(0, 1, none, {init})
    g := new Node(0, 2, none, {init})
    {steps}
    0
}}
"#
    );
    checks(&run(&src), "main")
}

/// What a field that is not followed owns is destroyed too, although no struct field links to such objects: a variable
/// or an array of links in a variable does. That the object is new does not say where its owner went.
#[test]
fn a_variable_that_links_into_a_payload_keeps_the_check() {
    let payload = |steps: &str| variable_link("Slot", "Slot::Empty", steps);
    let read = "{ _h := g }\n    discard lk.id";
    assert!(payload(&format!("lk := &*a\n    g.box = Slot::Full(a)\n    {read}")) >= 1);
    assert!(payload(&format!("lk := &*a\n    w := new Node(0, 3, some(a), Slot::Empty)\n    g.box = Slot::Full(w)\n    {read}")) >= 1);
    let array = "mut ms := new [&mut Node]\n    ms.push(&mut *a)\n    g.box = Slot::Full(a)\n    { _h := g }\n    discard ms[0].id";
    assert!(payload(array) >= 1);
}

/// A field that owns no objects hides no member, and neither does an owner the path has seen.
#[test]
fn a_variable_beside_a_destroyed_node_needs_no_check() {
    let read = "lk := &*a\n    { _h := g }\n    discard lk.id";
    assert_eq!(variable_link("[char]", "new [char]", read), 0);
    assert_eq!(variable_link("[u32]", "new [u32]", read), 0);
    assert_eq!(variable_link("u32", "0", &format!("g.next = some(new Node(0, 3, none, 0))\n    {read}")), 0);
}

/// A field that is known not to be `none`, with an unknown target, contradicts nothing: the path learns from the link
/// back what it points to. The item links to its panel twice, so the path hears of the second link before it has
/// followed the first one back.
#[test]
fn two_links_to_the_holder_do_not_rule_out_the_path() {
    let src = r#"struct Item(u32 id, ?&mut Panel parent, ?&mut Panel window)
struct Panel(u32 id, ?*mut Item item, ?&mut Item focus)
u0 attach(&mut Panel p, *mut Item c) {
    c.parent = some(&mut *p)
    c.window = some(&mut *p)
    p.item = some(c)
}
u0 set_focus(&mut Panel p) {
    ?&mut Item i = p.item
    p.focus = i
}
u0 close_item(&mut Panel p) { p.item = none }
u32 twice(u32 d) {
    if d > 0 { return twice(d - 1) + 2 }
    0
}
u8 main() {
    p := new Panel(1, none, none)
    attach(&mut *p, new Item(2, none, none))
    set_focus(&mut *p)
    discard twice(2)
    close_item(&mut *p)
    if some(f) = p.focus { discard f.id }
    0
}
"#;
    assert!(checks(&run(src), "close_item") >= 1);
}

/// `keep` stores a node in the field `box` (of type `held`) of another one with the statement `store`, which is then
/// destroyed while a third node links to the first. The number of checks in `main`.
fn owner_kept_in(decls: &str, held: &str, init: &str, store: &str) -> usize {
    let src = format!(
        r#"{decls}
struct Node(u32 id, ?*mut Node next, ?&mut Node last, {held} box)
*mut Node leaf(u32 id) {{ new Node(id, none, none, {init}) }}
u0 keep(&mut Node g, *mut Node a, u32 depth) {{
    if depth > 0 {{
        keep(g, a, depth - 1)
        return
    }}
    {store}
}}
u8 main() {{
    z := leaf(9)
    a := leaf(1)
    g := leaf(2)
    z.last = some(&mut *a)
    keep(&mut *g, a, 2)
    {{ _h := g }}
    if some(n) = z.last {{ discard n.id }}
    0
}}
"#
    );
    checks(&run(&src), "main")
}

/// An owner in an optional of an optional is in a place the state does not follow, whatever way the type comes about:
/// `Owned` and `OwnedOrFree` must not speak about its struct.
#[test]
fn an_owner_in_a_nested_optional_is_not_followed() {
    let cell = "struct Cell[T](?T value)";
    assert!(owner_kept_in("", "?(?*mut Node)", "none", "g.box = some(some(a))") >= 1);
    assert!(owner_kept_in(cell, "Cell[?*mut Node]", "Cell[?*mut Node](none)", "g.box.value = some(some(a))") >= 1);
    assert!(owner_kept_in("", "?(?(?*mut Node))", "none", "g.box = some(some(some(a)))") >= 1);
}

/// `push` hangs a node behind another one and does not look at every link of the list: that the list is named does not
/// say where such a link points. The target of `cur` has a `next` then, and `trim` needs its check.
#[test]
fn a_filled_node_may_be_the_target_of_a_link_nobody_read() {
    let src = r#"struct Node(u32 id, ?*mut Node next)
struct List(?*mut Node head, ?&mut Node tail, ?&mut Node cur)
struct Lists([*mut List] all)
u0 push(&mut List l, u32 id) {
    n := new Node(id, none)
    ?&mut Node t = some(&mut *n)
    if some(old) = l.tail { old.next = some(n) } else { l.head = some(n) }
    l.tail = t
}
u0 mark(&mut List l) { l.cur = l.tail }
u0 trim(&mut List l) {
    if some(c) = l.cur { c.next = none }
}
u8 main() {
    mut ls := Lists([])
    ls.all.push(new List(none, none, none))
    l := new List(none, none, none)
    push(&mut *l, 1)
    mark(&mut *l)
    push(&mut *l, 2)
    trim(&mut *l)
    if some(t) = l.tail { discard t.id }
    0
}
"#;
    assert!(checks(&run(src), "trim") >= 1);
}

/// The invariants of a directory that owns a file and links to it, with the further fields `fields` (as `init`).
fn file_kept_open(fields: &str, init: &str) -> Vec<String> {
    run(&format!(
        r#"struct File(u32 id, u32 size)
struct Dir(u32 id, ?*mut File file, ?&mut File cur{fields})
u0 open(&mut Dir d, u32 id) {{
    d.cur = none
    f := new File(id, 0)
    ?&mut File link = some(&mut *f)
    d.file = some(f)
    d.cur = link
}}
u8 main() {{
    d := new Dir(1, none, none{init})
    open(&mut *d, 2)
    if some(f) = d.cur {{ discard f.id }}
    0
}}
"#
    ));
    last_proven()
}

/// `Owned` is not proposed for a struct that can own objects of its own type: the check of `End` takes a named holder
/// above an object for the only one.
#[test]
fn a_struct_below_itself_is_not_the_one_owner() {
    let owned = "the target of Dir.cur is owned by its holder".to_string();
    assert!(file_kept_open("", "").contains(&owned));
    assert!(!file_kept_open(", ?*mut Dir sub", ", none").contains(&owned));
}
