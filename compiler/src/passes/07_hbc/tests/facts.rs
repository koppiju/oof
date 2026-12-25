//! Facts from memory predicates (D104): an `assume` (or an `if`) on a predicate proves later checks of its kind until
//! an action that may invalidate it.

use super::*;

/// Nodes that can be linked from other nodes (stored links keep the lifetime checks of their destruction).
const PEER: &str = "struct Node(i32 v, ?&Node peer)\n\
                    u0 link(&mut Node a, &Node b) { a.peer = some(b) }\n";

/// `main` creating two linked nodes and unlinking them, followed by `rest`; `b` is destroyed before `a`, so its
/// destruction is checked (`a` may still store a link to it, as far as the analysis knows).
fn peers(rest: &str) -> String {
    format!(
        "{PEER}u8 main() {{ mut a := new Node(1, none)\n {{ mut b := new Node(2, none)\n link(&mut *a, &*b)\n \
         a.peer = none\n {rest}\n }}\n 0 }}"
    )
}

#[test]
fn assumed_unlinked_proves_the_destruction_check() {
    // (without the object invariants, which see through the call of `link` that the link is cleared again)
    let facts_only = |src: String| {
        run_with(&src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) })
    };
    let without = facts_only(peers(""));
    assert!(!without.all_proven("main", RtKind::LifetimeCheck), "the destruction of `b` is checked");
    assert!(run(&peers("")).all_proven("main", RtKind::LifetimeCheck), "the object invariants prove it");
    let with = facts_only(peers("assume unlinked(b)"));
    let verdicts = with.verdicts("main", RtKind::LifetimeCheck);
    // the destruction checks of `a` and `b` are proven, the test of the assumption stays
    assert_eq!(verdicts.len(), 3, "{verdicts:?}");
    assert_eq!(residual(&verdicts), 1, "{verdicts:?}");
}

/// The number of residual verdicts.
fn residual(verdicts: &[Verdict]) -> usize {
    verdicts.iter().filter(|v| matches!(v, Verdict::Residual(_))).count()
}

/// The check of a destruction runs after the destructors: the fact proves it only if they leave no link into the value,
/// wherever they would store it, and move no storage into it that may be linked already.
#[test]
fn a_destructor_that_may_link_into_its_value_keeps_the_check() {
    let keeps_check = |destructor: &str| {
        let o = run(&format!(
            "struct C(i32 v)\nstruct Pool(?*mut C spare, ?&C shown)\nstruct Slot(?*mut C child)\n\
             @tls mut ?&C LAST = none\nu0 remember(&C c) {{ LAST = some(c) }}\nu0 look(&C c) {{ }}\n\
             u0 show(&mut Pool p) {{ if some(c) = &p.spare {{ p.shown = some(&*c) }} }}\n\
             struct Node(*mut C c, *mut Slot slot, &mut Pool pool)\n\
             impl Node {{ @implicit pub u0 drop(Self self) {{ {destructor} }} }}\n\
             u0 f(*mut Node n) {{ assume unlinked(n) }}\n\
             u8 main() {{ mut pool := Pool(none, none)\n n := new Node(new C(1), new Slot(none), &mut pool)\n \
             remember(&*n.c)\n f(n)\n 0 }}"
        ));
        // (one of the residual checks is the test of the assumption itself)
        residual(&o.verdicts("f", RtKind::LifetimeCheck)) > 1
    };
    for linking in [
        "LAST = some(&*self.c)",
        "remember(&*self.c)",
        "self.pool.shown = some(&*self.c)",
        "self.slot.child = replace(&mut self.pool.spare, none)",
    ] {
        assert!(keeps_check(linking), "{linking}");
    }
    for harmless in ["", "x := &*self.c", "look(&*self.c)", "self.pool.shown = none", "self.c.v = 1"] {
        assert!(!keeps_check(harmless), "{harmless}");
    }
}

/// The residual lifetime checks of `main` with the statements `change` between `assume unlinked(*n)` and `*n = S(none)`,
/// where `n` points to `target`, a part of the variable `o`; the test of the assumption is one of them.
fn checks_after(change: &str, target: &str) -> usize {
    let o = run(&format!(
        "struct C(i32 v)\nstruct S(?*mut C at)\nstruct B(S s, i32 k)\nstruct L(&mut S at)\n\
         @tls mut ?&C LAST = none\n@tls mut i32 COUNT = 0\n\
         u0 fill(&mut S s, *mut C c) {{ s.at = some(c) }}\nS full(*mut C c) {{ return S(some(c)) }}\n\
         u8 main() {{ c := new C(7)\n LAST = some(&*c)\n mut k := 0\n mut p := S(none)\n mut o := B(S(none), 1)\n \
         mut e := [S(none), S(none)]\n n := &mut {target}\n assume unlinked(*n)\n {change}\n *n = S(none)\n \
         LAST = none\n 0 }}"
    ));
    residual(&o.verdicts("main", RtKind::LifetimeCheck))
}

/// Every way to change what `unlinked(*n)` is about ends the fact, also those that name neither `n` nor `*n`.
#[test]
fn every_write_that_reaches_the_target_ends_unlinked() {
    let unchanged = checks_after("", "o.s");
    for change in [
        "o.s.at = some(c)",
        "o.s = S(some(c))",
        "o = B(S(some(c)), 2)",
        "o.s = full(c)",
        "m := &mut o.s\n m.at = some(c)",
        "m := &mut o\n m.s = S(some(c))",
        "l := L(&mut o.s)\n l.at.at = some(c)",
        "fill(&mut o.s, c)",
        "discard replace(&mut o.s.at, some(c))",
        "p.at = some(c)\n swap(&mut o.s, &mut p)",
    ] {
        assert!(checks_after(change, "o.s") > unchanged, "{change}");
    }
    assert!(checks_after("e[0].at = some(c)", "e[0]") > checks_after("", "e[0]"), "an element of an array");
    for harmless in ["p.at = some(c)", "k = 1", "discard o.k"] {
        assert_eq!(checks_after(harmless, "o.s"), unchanged, "{harmless}");
    }
}

/// `unlinked` includes the storage of the variable: a value moved into a variable that is linked itself is linked.
#[test]
fn a_linked_variable_does_not_take_over_unlinked() {
    let checks = |link: &str| {
        let o = run(&format!(
            "struct B(i32 v)\nstruct H(?&B at)\n\
             u0 f(&mut H h) {{ mut a := B(1)\n mut z := B(1)\n h.at = some(&{link})\n b := B(2)\n assume unlinked(b)\n \
             a = b }}\nu8 main() {{ mut h := H(none)\n f(&mut h)\n h.at = none\n 0 }}"
        ));
        o.verdicts("f", RtKind::LifetimeCheck)
    };
    assert!(residual(&checks("a")) >= 1, "`h.at` points to `a` at the end of the scope: {:?}", checks("a"));
}

/// A variable that holds the result of a test may change through a link, also in a callee; the facts that hold under
/// its value end then.
#[test]
fn a_test_result_changed_through_a_link_proves_nothing() {
    let waits = |change: &str| {
        let o = run(&format!(
            "sync i64 total = 0\nu0 set(&mut u1 b) {{ *b = true }}\n\
             u0 add_one() {{ mut u1 free = false\n p := &mut free\n free = unlocked\n {change}\n \
             if free {{ lock total as mut t {{ t += 1 }} }} }}\nu0 apply(fn u0 () f) {{ f() }}\n\
             u8 main() {{ sync i64 other = 0\n lock other as mut o {{ apply(add_one) }}\n 0 }}"
        ));
        o.verdicts("add_one", RtKind::DeadlockCheck).last().cloned()
    };
    for change in ["*p = true", "set(p)", "set(&mut free)"] {
        assert!(matches!(waits(change), Some(Verdict::Residual(_))), "{change}: {:?}", waits(change));
    }
}

/// The reason of a check that stays only because of a destructor is the destructor; an `assume` before the destruction
/// is neither suggested nor called unnecessary.
#[test]
fn a_check_kept_by_a_destructor_names_it() {
    let destroying = |destructor: &str| {
        run(&format!(
            "struct C(i32 v)\n@tls mut ?&C LAST = none\nstruct N(*mut C c)\n\
             impl N {{ @implicit pub u0 drop(Self self) {{ {destructor} }} }}\n\
             u0 f(*mut N b) {{ assume unlinked(b) }}\nu8 main() {{ f(new N(new C(7)))\n LAST = none\n 0 }}"
        ))
    };
    let kept = destroying("LAST = some(&*self.c)");
    let reasons = kept.verdicts("f", RtKind::LifetimeCheck).into_iter().find_map(|v| match v {
        Verdict::Residual(reasons) if reasons.iter().any(|r| r.kind == ReasonKind::Destructor) => Some(reasons),
        _ => None,
    });
    let reasons = reasons.expect("the destruction of `b` stays checked");
    assert_eq!(reasons.len(), 1, "{reasons:?}");
    let reason = &reasons[0];
    assert!(reason.detail.starts_with("`unlinked(b)` holds before the destruction, but the destructor `N::drop` runs"));
    assert_eq!(reason.about.len(), 1);
    let warnings = |o: &Out| o.hbc.diags.iter().filter(|d| d.msg.contains("always holds")).count();
    assert_eq!(warnings(&kept), 0, "{:?}", kept.hbc.diags);
    assert_eq!(warnings(&destroying("self.c.v = 1")), 1, "this destructor leaves no link, so nothing is checked");
}

#[test]
fn a_call_ends_the_fact() {
    let src = peers("assume unlinked(b)\n link(&mut *a, &*b)\n a.peer = none");
    let o = run_with(&src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) });
    let verdicts = o.verdicts("main", RtKind::LifetimeCheck);
    assert_eq!(residual(&verdicts), 2, "the destruction of `b` is checked again: {verdicts:?}");
}

#[test]
fn a_repeated_assumption_is_proven_with_a_warning() {
    let o = run(&peers("assume unlinked(b)\n assume unlinked(b)"));
    let warnings: Vec<&String> = o.hbc.diags.iter().map(|d| &d.msg).collect();
    assert_eq!(warnings, vec!["this `assume` always holds: `unlinked(b)`"]);
}

#[test]
fn a_test_in_an_if_proves_the_checks_of_its_branch() {
    let o = run(&format!("{PEER}u0 f(*mut Node n) {{ if unlinked(n) {{ discard n }} }}\nu8 main() {{ 0 }}"));
    let v = o.verdicts("f", RtKind::LifetimeCheck);
    assert!(v.contains(&Verdict::Proven), "the destruction in the branch is proven: {v:?}");
}

#[test]
fn assumed_unlocked_proves_the_deadlock_check_of_a_wait() {
    let src = |assume: &str| {
        format!(
            "sync i64 total = 0\nu0 add_one() {{ {assume}\n lock total as mut t {{ t += 1 }} }}\n\
             u0 apply(fn u0 () f) {{ f() }}\n\
             u8 main() {{ sync i64 other = 0\n lock other as mut o {{ apply(add_one) }}\n 0 }}"
        )
    };
    let without = run(&src(""));
    assert!(matches!(without.verdicts("add_one", RtKind::DeadlockCheck)[..], [Verdict::Residual(_)]));
    let with = run(&src("assume unlocked"));
    let v = with.verdicts("add_one", RtKind::DeadlockCheck);
    assert!(matches!(v[..], [Verdict::Residual(_), Verdict::Proven]), "the test stays, the wait is proven: {v:?}");
}

/// A proven `assume` suggests `ensure` (D-2026-12-21j) or its removal; a proven conjunct only names them.
#[test]
fn a_proven_assumption_suggests_ensure_or_its_removal() {
    let src = "u8 main() {\n    assume true\n    mut a := 1\n    assume a > 0 && true\n    0\n}\n";
    let o = run(src);
    let [whole, a, conjunct] = o.hbc.diags.as_slice() else { panic!("three warnings expected: {:?}", o.hbc.diags) };
    assert_eq!(whole.fixed(src), "u8 main() {\n    ensure true\n    mut a := 1\n    assume a > 0 && true\n    0\n}\n");
    let removal = crate::utils::diag::Diag { fixes: whole.fixes[1..].to_vec(), ..whole.clone() };
    assert_eq!(removal.fixed(src), "u8 main() {\n    mut a := 1\n    assume a > 0 && true\n    0\n}\n");
    // `a > 0` holds by the facts, `true` is a constant
    assert_eq!(a.msg, "this `assume` always holds: `a > 0`");
    assert!(conjunct.fixes.is_empty(), "a conjunct is not removed with its statement");
    let hint = "state the condition with `ensure` instead, which the compiler proves, or remove it from the `assume`";
    assert_eq!(conjunct.hints(), vec![hint]);
}

#[test]
fn facts_depend_on_the_index_locals_of_their_places() {
    use crate::datastructures::ir::mir::{Local, Place, Projection};
    let element = Place::local(Local(1)).project(Projection::Index(Local(2)));
    assert!(element.uses_local(Local(1)) && element.uses_local(Local(2)), "writing the index changes the element");
    assert!(!element.uses_local(Local(3)));
}

/// A list whose nodes link back to their predecessors (stored links keep the lifetime checks of overwrites).
const LIST: &str = "struct Node(u32 value, ?*mut Node next, ?&mut Node prev)\n";

/// `append` walking to the last node and storing a new node into its `next` (the owner's example of D132),
/// with `before` run before the store, and a `main` calling it.
fn append(before: &str) -> String {
    format!(
        "{LIST}u0 append(&mut Node head, &mut ?*mut Node other, u32 value) {{ mut &mut Node curr = head\n \
         while some(next) = &mut curr.next {{ curr = next }}\n {before}\n curr.next = new Node(value, none, curr) }}\n\
         u0 fill(&mut ?*mut Node slot) {{ *slot = new Node(0, none, none) }}\n\
         u8 main() {{ mut h := Node(1, none, none)\n mut ?*mut Node o = none\n append(&mut h, &mut o, 2)\n \
         append(&mut h, &mut o, 3)\n 0 }}"
    )
}

/// D132: the loop ends when `curr.next` is `none` (for the `curr` of the last iteration), so overwriting it destroys
/// nothing: no lifetime check, and no bookkeeping that only the check would observe.
#[test]
fn an_optional_known_to_be_none_is_overwritten_without_a_check() {
    let o = run(&append(""));
    assert!(o.all_proven("append", RtKind::LifetimeCheck), "{:?}", o.verdicts("append", RtKind::LifetimeCheck));
    assert!(o.all_proven("append", RtKind::LinkCount), "{:?}", o.verdicts("append", RtKind::LinkCount));
    // the same with an explicit test
    let explicit = append("").replace(" curr.next = new", " if curr.next == none { curr.next = new");
    let o = run(&explicit.replace(") }\nu0 fill", ") } }\nu0 fill"));
    assert!(o.all_proven("append", RtKind::LifetimeCheck), "{:?}", o.verdicts("append", RtKind::LifetimeCheck));
}

/// D132: the fact ends when the optional may have been written: through another link (which may point to it), or by
/// a call, and it is about the place of the link it was shown for (`curr` moving back to the head ends it); an
/// assignment of `none` establishes it again.
#[test]
fn the_none_fact_ends_at_a_possible_write() {
    // (without the object invariants, which prove the overwrite another way: whatever such a write puts into the
    // slot is a new node that nothing links to)
    let facts_only = super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) };
    for before in ["*other = new Node(0, none, none)", "fill(&mut curr.next)", "fill(other)"] {
        let o = run_with(&append(before), facts_only);
        assert!(!o.all_proven("append", RtKind::LifetimeCheck), "{before}");
    }
    // the new node links to the last node, which the store at the head may destroy
    let moved_back = append("last := curr\n curr = head").replace("none, curr) }", "none, last) }");
    assert!(!run(&moved_back).all_proven("append", RtKind::LifetimeCheck), "curr = head");
    // a new node that links to the head itself puts no link into the nodes anywhere. The store is checked while
    // `other` is still used: it may lead into a node that the store destroys. If it is not used, it has ended
    let at_head = append("curr = head");
    let using_other = |src: &str| src.replace("none, curr) }", "none, curr)\n fill(other) }");
    let o = run(&using_other(&at_head));
    assert!(!o.all_proven("append", RtKind::LifetimeCheck), "`other` may lead into a node of `h`");
    let o = run(&at_head);
    assert!(o.all_proven("append", RtKind::LifetimeCheck), "`other` has ended: {:?}", o.verdicts("append", RtKind::LifetimeCheck));
    let o = run(&using_other(&append("fill(&mut curr.next)\n curr.next = none")));
    let verdicts = o.verdicts("append", RtKind::LifetimeCheck);
    assert_eq!(residual(&verdicts), 1, "only the overwrite with `none` is checked: {verdicts:?}");
}

/// D132 in nested loops whose joins see the facts conditional on `u1` locals set on both paths (`p == none` inside
/// loops, a flag set in both branches): the analysis terminates, and the walk still proves the store.
#[test]
fn none_facts_in_nested_loops_reach_a_fixpoint() {
    let src = format!(
        "{LIST}u0 walk(&mut Node head, u32 n) {{ mut i := 0u32\n while i < n {{ mut &mut Node curr = head\n \
         mut u1 last = false\n while !last {{ if curr.next == none {{ last = true }} else {{ last = false\n \
         if some(next) = &mut curr.next {{ curr = next }} }} }}\n \
         while some(next) = &mut curr.next {{ curr = next }}\n curr.next = new Node(i, none, curr)\n i += 1 }} }}\n\
         u8 main() {{ mut h := Node(1, none, none)\n walk(&mut h, 3)\n 0 }}"
    );
    let o = run(&src);
    assert!(o.all_proven("walk", RtKind::LifetimeCheck), "{:?}", o.verdicts("walk", RtKind::LifetimeCheck));
}

/// `unlinked` of a field asks only about what the field owns (D159), and its fact proves the check of overwriting
/// the field even while a link points into the object containing the field. (The test itself stays: the regions do
/// not tell the box from the node it owns, so the link `r` may point into the node as far as they know.)
#[test]
fn unlinked_of_a_field_ignores_links_into_its_object() {
    let src = format!(
        "{PEER}struct Box(?*mut Node item)\n\
         u8 main() {{ mut bx := new Box(some(new Node(1, none)))\n mut x := new Node(0, none)\n \
         link(&mut *x, &*bx.item?!)\n x.peer = none\n r := &*bx\n assume unlinked(bx.item)\n bx.item = none\n \
         discard r\n 0 }}"
    );
    let o = run(&src);
    let verdicts = o.verdicts("main", RtKind::LifetimeCheck);
    // only the test of the assumption stays: the overwrite of `bx.item` is proven by it
    assert_eq!(residual(&verdicts), 1, "{verdicts:?}");
}

/// Tree nodes whose children may link to each other (stored links keep the lifetime checks of overwrites), with
/// helpers that link two nodes, that store a node into the left child of a node they are given, and that return new
/// nodes (`leaf` always with `none` children, `either` with a given right child on one path, `same` the node it is
/// given).
const TREE: &str = "struct T(i32 v, ?*mut T left, ?*mut T right, ?&T peer)\n\
                    u0 link(&mut T a, &T b) { a.peer = some(b) }\n\
                    u0 fill(&mut T n, *mut T x) { n.left = some(x) }\n\
                    *mut T pass(*mut T n, *mut T x) { fill(&mut *n, x)\n n }\n\
                    *mut T leaf(i32 v) { new T(v, none, none, none) }\n\
                    *mut T same(*mut T n) { n }\n\
                    *mut T either(i32 v, ?*mut T x) { if v > 0 { return new T(v, none, none, none) }\n \
                    new T(v, none, x, none) }\n";

/// `build` constructing `t` with the left child `left` (an expression that may use the parameter `first`, which
/// `main` links to), building two linked children (calls between the construction and the stores), running `before`
/// and storing the children into `t`.
fn tree(left: &str, before: &str) -> String {
    format!(
        "{TREE}*mut T build(i32 d, ?*mut T first) {{ mut t := new T(d, {left}, none, none)\n \
         mut l := new T(0, none, none, none)\n r := new T(1, none, none, none)\n link(&mut *l, &*r)\n \
         {before}\n t.left = some(l)\n t.right = some(r)\n t }}\n\
         u8 main() {{ f := new T(2, none, none, none)\n mut g := new T(3, none, none, none)\n link(&mut *g, &*f)\n \
         t := build(3, some(f))\n 0 }}"
    )
}

/// The number of residual lifetime checks of overwrites in `build` whose description names `field`.
fn overwrite_checks_in_build(src: &str, field: &str) -> usize {
    overwrite_checks(&run(src), "build", field)
}

/// The number of residual lifetime checks of overwrites in the function `f` whose description names `field`.
fn overwrite_checks(o: &Out, f: &str, field: &str) -> usize {
    let f = o.def(f);
    let overwrite = |e: &&crate::datastructures::instrumentation::Classified| {
        e.info.id.item == f
            && e.info.id.kind == RtKind::LifetimeCheck
            && e.info.description.contains(&format!("overwriting `{field}`"))
    };
    o.hbc.table.entries.iter().filter(overwrite).filter(|e| matches!(e.verdict, Verdict::Residual(_))).count()
}

/// The number of residual lifetime checks of the stores into `t` in `build`.
fn overwrites_checked(src: &str) -> usize {
    overwrite_checks_in_build(src, "t.left") + overwrite_checks_in_build(src, "t.right")
}

/// D188 E: the fields of a new object built from `none` are `none`; nothing but `t` reaches the object, so the call
/// linking the children and the store into `t.left` (a write the other field cannot see) keep the fact, and both
/// stores destroy nothing.
#[test]
fn fields_of_a_fresh_object_are_none_across_calls() {
    assert_eq!(overwrites_checked(&tree("none", "")), 0);
    // also through a temporary holding `none`
    let temporary = tree("n0", "").replace("mut t := ", "?*mut T n0 = none\n mut t := ");
    assert_eq!(overwrites_checked(&temporary), 0, "{temporary}");
    // and for a struct value in a local (no `new`)
    let local = tree("none", "")
        .replace("mut t := new T(", "mut t := T(")
        .replace("\n t }", "\n new T(0, none, none, none) }");
    assert_eq!(overwrites_checked(&local), 0, "{local}");
    // a move keeps what is known about the object
    assert_eq!(overwrites_checked(&tree("none", "mut u := t\n t = u")), 0);
}

/// A field that may hold an object keeps its check.
#[test]
fn a_field_constructed_with_a_value_keeps_its_check() {
    assert_eq!(overwrite_checks_in_build(&tree("first", ""), "t.left"), 1);
}

/// D188 E: the fact ends at every action that may write the field: a direct store, a store through a link into
/// the object, a callee given a link into it, a link to the variable itself, the object moved into a callee and back.
#[test]
fn the_fresh_none_fact_ends_at_a_possible_write() {
    // the node stored before is linked to, so destroying it is checked
    let linked = "r2 := new T(2, none, none, none)\n link(&mut *l, &*r2)\n";
    let unchecked: Vec<&str> = [
        "t.left = some(r2)",
        "p := &mut *t\n p.left = some(r2)",
        "fill(&mut *t, r2)",
        "mut &mut *mut T s = &mut t\n fill(&mut **s, r2)",
        "t = pass(t, r2)",
        "discard replace(&mut t.left, some(r2))",
    ]
    .into_iter()
    .filter(|before| overwrite_checks_in_build(&tree("none", &format!("{linked}{before}")), "t.left") != 1)
    .collect();
    assert!(unchecked.is_empty(), "the store into `t.left` is not checked after {unchecked:?}");
}

/// A recursive tree builder whose node `t` comes from `init` (an expression that may use the parameter `first`).
fn recursive_tree(init: &str) -> String {
    format!(
        "{TREE}*mut T build(i32 d, ?*mut T first) {{ mut t := {init}\n if d > 0 {{ mut l := build(d - 1, none)\n \
         r := build(d - 1, none)\n link(&mut *l, &*r)\n t.left = some(l)\n t.right = some(r) }}\n t }}\n\
         u8 main() {{ t := build(3, none)\n 0 }}"
    )
}

/// D188 E: a function that returns a new object with `none` fields on every return (and creates no link into it)
/// tells its callers so; a function where one return may hold a child does not, nor does one returning an object it
/// was given.
#[test]
fn fields_of_an_object_returned_new_are_none() {
    assert_eq!(overwrites_checked(&recursive_tree("leaf(d)")), 0);
    assert_eq!(overwrite_checks_in_build(&recursive_tree("either(d, first)"), "t.right"), 1);
    // an object passed through a parameter is not new to the callee, whatever the caller knew
    assert!(overwrites_checked(&recursive_tree("same(leaf(d))")) > 0);
}

/// A tree with parent links and a box holding one (stored links keep the lifetime checks of overwrites), with
/// callees that write: only `Node.parent` through a link (`adopt`), `Node.left` through a link (`graft`), `Node.left`
/// and `Shelf.head` of objects they own (`grown`, `shelved`), a whole slot through a link (`refill`), a slot holding
/// an owner (`swap_in`), one that calls through a function pointer (`hidden`: `adopt` or `cut`), and a foreign
/// function (`tick`, also called by `via`), `replace` (`replacing`), and one that replaces the owner in a variable
/// (`swap_shelf`).
const SLOTS: &str = "struct Node(i32 v, ?*mut Node left, ?*mut Node right, ?&mut Node parent)\n\
                     extern \"C\" {\n i64 tick()\n}\n\
                     u0 cut(&mut Node n) { n.left = none }\n\
                     u0 via() { discard unsafe tick() }\n\
                     u0 replacing(&mut Node n, *mut Node c) { discard replace(&mut n.left, some(c)) }\n\
                     u0 swap_shelf(&mut *mut Shelf slot, *mut Shelf c) { *slot = c }\n\
                     struct Shelf(?*mut Node head, ?&mut Node last)\n\
                     struct Case(i32 k, Shelf inner)\n\
                     *mut Node leaf(i32 v) { new Node(v, none, none, none) }\n\
                     u0 adopt(&mut Node n) { mut ?&mut Node c = n.left\n if some(cc) = &mut c { cc.parent = some(n) } }\n\
                     u0 graft(&mut Node n, *mut Node c) { n.left = some(c) }\n\
                     *mut Node grown(*mut Node c) { mut m := leaf(0)\n m.left = some(c)\n m }\n\
                     u0 shelved(*mut Node c) { mut s := new Shelf(none, none)\n s.head = some(c) }\n\
                     u0 refill(&mut ?*mut Node slot, *mut Node c) { *slot = some(c) }\n\
                     u0 swap_in(&mut *mut Node slot, *mut Node c) { *slot = c }\n\
                     u0 hidden(&mut Node n, fn u0 (&mut Node) f) { f(n) }\n";

/// `put` returning early unless the `left` child of the node it owns is `none`, running `before`, and storing a
/// new child there; `main` passes a node that `far` links to (a link into the nodes exists, so destroying a child
/// would be checked).
fn owned_slot(before: &str) -> String {
    format!(
        "{SLOTS}*mut Node put(mut *mut Node n, &mut Node far, &mut ?*mut Node slot) {{ \
         if some(_c) = &n.left {{ return n }}\n {before}\n n.left = some(leaf(1))\n n }}\n\
         u8 main() {{ mut far := leaf(7)\n mut ?*mut Node spare = none\n mut root := leaf(2)\n \
         far.parent = some(&mut *root)\n mut hooks := [adopt, cut]\n mut r := put(root, &mut *far, &mut spare)\n \
         hidden(&mut *r, hooks[0])\n far.parent = none\n 0 }}"
    )
}

/// `put` testing that the head of a shelf it is given by link is `none`, running `before`, and storing a node there;
/// `main` may link to the node at the head.
fn linked_slot(before: &str) -> String {
    format!(
        "{SLOTS}u0 put(&mut Shelf s, &mut Shelf t, &mut Node far, &mut ?*mut Node slot, &mut Case case) {{ \
         if some(_h) = &s.head {{ return }}\n {before}\n s.head = some(leaf(1)) }}\n\
         u8 main() {{ mut far := leaf(7)\n mut ?*mut Node spare = none\n mut s := Shelf(none, none)\n \
         mut t := Shelf(none, none)\n mut case := Case(0, Shelf(none, none))\n \
         if unsafe tick() > 0 {{ s.head = some(leaf(5)) }}\n if some(x) = &mut s.head {{ s.last = some(&mut *x) }}\n \
         put(&mut s, &mut t, &mut *far, &mut spare, &mut case)\n s.last = none\n 0 }}"
    )
}

/// The residual checks of the store in `put`, with the type rule and without it. (Both without the object
/// invariants: they execute the small callees as a part of `put` and `main` and prove most of these stores another
/// way — nothing links into the children — which would hide what the rule itself shows.)
fn slot_checks(src: &str, field: &str) -> (usize, usize) {
    let with = super::super::Settings { object_invariants: false, ..HbcMode::Optimized.into() };
    let without = super::super::Settings { empty_slots: false, ..with };
    (overwrite_checks(&run_with(src, with), "put", field), overwrite_checks(&run_with(src, without), "put", field))
}

/// A slot of an object the function owns stays `none` across the writes and calls that cannot reach it by type:
/// writes to other fields and other types, callees that write other fields through links, and callees that write
/// the same field in objects they own themselves (ownership is unique).
#[test]
fn a_none_slot_of_an_owned_object_survives_what_cannot_write_it() {
    for before in [
        "far.parent = none",
        "far.right = none",
        "adopt(&mut *n)",
        "adopt(far)",
        "mut g := grown(leaf(3))\n g.v = 1",
        "shelved(leaf(3))",
        "far.v = 3\n far.right = some(leaf(3))",
    ] {
        assert_eq!(slot_checks(&owned_slot(before), "n.left"), (0, 1), "{before}");
    }
}

/// It does not survive a write that may reach it: the same field through a link (which may point to the object) or
/// a link to a slot of its type, a callee doing so (also as one of the targets of a function pointer), a foreign
/// function, or a callee that can replace the owner in the variable.
#[test]
fn a_none_slot_of_an_owned_object_ends_at_what_may_write_it() {
    for before in [
        "far.left = some(leaf(3))",
        "graft(far, leaf(3))",
        "graft(&mut *n, leaf(3))",
        "replacing(far, leaf(3))",
        "*slot = some(leaf(3))",
        "refill(slot, leaf(3))",
        "hidden(far, adopt)",
        "discard unsafe tick()",
        "via()",
        "swap_in(&mut n, leaf(3))",
        "n = grown(n)",
    ] {
        assert_eq!(slot_checks(&owned_slot(before), "n.left").0, 1, "{before}");
    }
}

/// The object a variable owns is that object only while the variable holds its owner: a callee given a link to the
/// variable can put another owner there. (No field of a `Shelf` can hold an owner of a `Shelf`, so only the frame
/// slot of `sh` tells that the callee's write matters.)
#[test]
fn a_none_slot_of_an_owned_object_ends_when_the_owner_may_be_replaced() {
    let shelf = |before: &str| {
        format!(
            "{SLOTS}*mut Shelf put(mut *mut Shelf sh, *mut Shelf other, &mut Node far) {{ \
             if some(_h) = &sh.head {{ return sh }}\n {before}\n sh.head = some(leaf(1))\n sh }}\n\
             u8 main() {{ mut far := leaf(7)\n mut s := new Shelf(none, none)\n \
             if unsafe tick() > 0 {{ s.head = some(leaf(5)) }}\n if some(x) = &mut s.head {{ s.last = some(&mut *x) }}\n \
             mut r := put(s, new Shelf(some(leaf(4)), none), &mut *far)\n r.last = none\n 0 }}"
        )
    };
    assert_eq!(slot_checks(&shelf("adopt(far)"), "sh.head"), (0, 1));
    assert_eq!(slot_checks(&shelf("swap_shelf(&mut sh, other)"), "sh.head").0, 1);
}

/// A slot found through a link stays `none` across writes to other fields of its object and to other types, and
/// across callees that write neither.
#[test]
fn a_none_slot_behind_a_link_survives_what_cannot_write_it() {
    for before in ["far.parent = none", "s.last = none", "t.last = none", "adopt(far)", "mut g := grown(leaf(3))\n g.v = 1"] {
        assert_eq!(slot_checks(&linked_slot(before), "s.head"), (0, 1), "{before}");
    }
}

/// It ends at a write of the same field through another link, of a value that may contain it, through a link to
/// a slot of its type, and at a callee that writes the field in an object it owns: the link may point into an object
/// that other code owns.
#[test]
fn a_none_slot_behind_a_link_ends_at_what_may_write_it() {
    for before in [
        "t.head = some(leaf(3))",
        "case.inner = Shelf(none, none)",
        "*slot = some(leaf(3))",
        "refill(slot, leaf(3))",
        "shelved(leaf(3))",
        "discard unsafe tick()",
        "via()",
    ] {
        assert_eq!(slot_checks(&linked_slot(before), "s.head").0, 1, "{before}");
    }
}

/// `main` testing `x.f` through the link `p` and, if it is empty, running `write` and storing a new leaf through
/// `p`; the leaf in `x.f` before the store may be linked from the object `h` owns, which `peek` reads afterwards.
fn store_through_link(write: &str) -> String {
    format!(
        "struct Leaf(i64 v)\nstruct S(?*mut Leaf f)\nstruct H(?&Leaf l)\n\
         u8 peek(?*mut H h) {{ if some(k) = &h {{ if some(q) = k.l {{ return q.v as u8 }} }}\n 0 }}\n\
         u8 main() {{ mut x := S(none)\n mut ?*mut H h = none\n p := &mut x\n \
         if some(_q) = &p.f {{ return 1 }}\n {write}\n \
         if some(q) = &x.f {{ h = some(new H(some(&*q))) }}\n p.f = some(new Leaf(2))\n peek(h) }}"
    )
}

/// A write to a variable changes what a link to the variable finds: the test through `p` no longer shows that the
/// store through `p` destroys nothing once `x` (or a part of it) has been written directly (regression: the store
/// was left unchecked, and the program read the destroyed leaf).
#[test]
fn a_write_to_a_linked_variable_ends_the_none_facts_behind_links() {
    assert_eq!(overwrite_checks(&run(&store_through_link("")), "main", "p.f"), 0, "nothing fills `x.f` before the store");
    for write in ["x.f = some(new Leaf(1))", "x = S(some(new Leaf(1)))"] {
        assert_eq!(overwrite_checks(&run(&store_through_link(write)), "main", "p.f"), 1, "{write}");
    }
}

/// Predicates on an optional behind a link: `empty` and `full` say whether it is `none`, `lying` says so without
/// looking, `refilling` fills it after the test, `moving` and `turning` test another optional than the one they
/// were given (`turning` through its own parameter).
const PREDICATES: &str = "u1 empty(&?*mut Node s) { if some(_x) = &*s { false } else { true } }\n\
                          u1 full(&?*mut Node s) { if some(_x) = &*s { return true }\n false }\n\
                          u1 lying(&?*mut Node s) { if some(x) = &*s { x.v > 0 } else { true } }\n\
                          u1 refilling(&mut ?*mut Node s) { if some(_x) = &*s { return false }\n \
                          *s = some(leaf(3))\n true }\n\
                          u1 moving(&?*mut Node s, &?*mut Node other) { mut &?*mut Node t = s\n t = other\n \
                          if some(_x) = &*t { false } else { true } }\n\
                          u1 turning(mut &?*mut Node s, &?*mut Node other) { s = other\n \
                          if some(_x) = &*s { false } else { true } }\n";

/// [`owned_slot`] and [`linked_slot`] with the store guarded by `test` instead of a `some(..)` test.
fn tested_slots(test: &str) -> [String; 2] {
    let guard = |src: String, exit: &str, field: &str| {
        let unguarded = src.replace("if some(_c) = &n.left { return n }\n \n n.left", "n.left");
        let unguarded = unguarded.replace("if some(_h) = &s.head { return }\n \n s.head", "s.head");
        let store = format!("{field} = some(leaf(1))");
        assert!(unguarded.contains(&store) && !unguarded.contains(exit), "{unguarded}");
        format!("{PREDICATES}{}", unguarded.replace(&store, &format!("if {test} {{ {store} }}")))
    };
    [guard(owned_slot(""), "return n }", "n.left"), guard(linked_slot(""), "return }", "s.head")]
}

/// A function that returns a `u1` constant only where an optional behind its link parameter is `none` tells its
/// callers so: the branch on its result knows the optional the argument points to.
#[test]
fn a_predicate_on_a_link_parameter_makes_its_target_none() {
    for (test, field) in [("empty(&n.left)", "n.left"), ("empty(&s.head)", "s.head")] {
        let [owned, linked] = tested_slots(test);
        let src = if field == "n.left" { owned } else { linked };
        assert_eq!(slot_checks(&src, field), (0, 1), "{test}");
    }
    // the result may be the other constant: the `else` branch knows the optional
    let [owned, _] = tested_slots("full(&n.left)");
    let negated = owned.replace("if full(&n.left) { n.left = some(leaf(1)) }", "if full(&n.left) { } else { n.left = some(leaf(1)) }");
    assert_eq!(slot_checks(&negated, "n.left"), (0, 1), "{negated}");
}

/// No such fact from a function that returns the value on a path where the optional may hold something, that
/// writes the optional after testing it, or that tests another optional than its argument's; nor for the wrong
/// branch of the result.
#[test]
fn a_predicate_that_does_not_show_none_proves_nothing() {
    for test in ["lying(&n.left)", "refilling(&mut n.left)", "moving(&n.left, slot)", "turning(&n.left, slot)", "full(&n.left)"] {
        let [owned, _] = tested_slots(test);
        assert_eq!(slot_checks(&owned, "n.left").0, 1, "{test}");
    }
    // a write between the call and the branch ends the fact
    let [owned, _] = tested_slots("empty(&n.left)");
    let written = owned.replace("if empty(&n.left) {", "e := empty(&n.left)\n graft(&mut *n, leaf(3))\n if e {");
    assert_eq!(slot_checks(&written, "n.left").0, 1, "{written}");
}

/// D132 across copies of the index: the element `buckets[slot]` is moved out (leaving `none`) into a new entry,
/// and the slot is written again with an index copied from the same variable, so the write destroys nothing. Writing
/// a slot whose index is a copy of another variable, or after the variable changed, stays checked (`main` keeps a
/// link to an entry in a heap object, so links into entries are counted).
#[test]
fn an_element_moved_out_is_none_for_every_copy_of_its_index() {
    let put = |write: &str| {
        format!(
            "struct Entry(i32 v, ?*mut Entry next)\nstruct Table([?*mut Entry] buckets)\nstruct Keep(?&Entry at)\n\
             u0 put(&mut Table t, usize slot, usize other, i32 v) {{\n mut usize s = slot\n \
             e := new Entry(v, t.buckets[s])\n {write}\n}}\n\
             u8 main() {{\n mut b := new [?*mut Entry]\n b.push(some(new Entry(1, none)))\n b.push(none)\n \
             mut t := Table(b)\n keep := new Keep(t.buckets[0])\n put(&mut t, 1, 1, 2)\n \
             if some(e) = keep.at {{ discard e.v }}\n 0\n}}"
        )
    };
    let o = run(&put("t.buckets[slot] = some(e)"));
    assert!(o.all_proven("put", RtKind::LifetimeCheck), "{:?}", o.verdicts("put", RtKind::LifetimeCheck));
    for write in ["t.buckets[other] = some(e)", "s = other\n t.buckets[s] = some(e)"] {
        let o = run(&put(write));
        assert!(!o.all_proven("put", RtKind::LifetimeCheck), "{write}");
    }
}
