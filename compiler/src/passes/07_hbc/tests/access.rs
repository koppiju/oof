//! Access checks (`A`) and held-view registration (`a`).

use super::*;
use crate::datastructures::ir::mir::{Callee, Lent, RtOp, RtOpKind, StatementKind, TerminatorKind};

#[test]
fn access_checks_and_views_without_conflicts_are_erased() {
    let o = run("@copy struct A(i32 t)\nu8 main() { mut a := new A(0)\n lock *a as mut v { v.t += 1 }\n 0 }");
    assert!(o.verdicts("main", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven));
    assert!(o.all_proven("main", RtKind::ViewRegistration));
}

#[test]
fn access_checks_with_locks_stay() {
    let o = run("@copy struct A(i32 t)\nu0 add(&mut A a) { a.t += 1 }\n\
         u8 main() { mut a := new A(0)\n lock *a as mut v { add(a) }\n 0 }");
    assert!(!o.reasons("add", RtKind::AccessCheck).is_empty());
    assert!(o.verdicts("main", RtKind::ViewRegistration).iter().all(|v| *v != Verdict::Proven));
}

/// Views are attributed to storage roots: the loop counter and the locals of `main` are not checked although an
/// `i64` is locked in the program, and the access after the `lock` block is not checked against it.
#[test]
fn accesses_to_private_roots_are_not_checked_against_views_on_other_roots() {
    let o = run("u0 bump(&mut i64 c) { lock *c as mut v { v += 1 }\n *c += 1 }\n\
         u8 main() { mut i64 n = 0\n mut i64 other = 1\n for i in 0..3 { bump(&mut n)\n other += i as i64 }\n 0 }");
    assert!(o.verdicts("main", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven));
    assert!(o.verdicts("bump", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven));
}

#[test]
fn accesses_to_the_locked_root_stay_checked() {
    // the same frame, through the variable instead of the view
    let o = run("u8 main() { mut i64 n = 0\n h := &mut n\n lock *h as mut v { n += 1\n v += 1 }\n 0 }");
    assert!(!o.reasons("main", RtKind::AccessCheck).is_empty());
    // the same object of a region
    let o = run("@copy struct A(i64 t)\nu8 main() { mut a := new A(0)\n h := &mut *a\n \
                 lock *h as mut v { a.t += 1\n v.t += 1 }\n 0 }");
    assert!(!o.reasons("main", RtKind::AccessCheck).is_empty());
}

#[test]
fn functions_run_under_the_views_of_their_callers() {
    let src = "@copy struct A(i64 t)\nu0 add(&mut A a) { a.t += 1 }\nu0 twice(&mut A a) { add(a)\n add(a) }\n";
    // no caller holds a view
    let o = run(&format!(
        "{src}u8 main() {{ mut a := new A(0)\n lock *a as mut v {{ v.t += 1 }}\n twice(&mut *a)\n 0 }}"
    ));
    assert!(o.verdicts("add", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven));
    // `twice` is called under the view, and so is `add`
    let o = run(&format!("{src}u8 main() {{ mut a := new A(0)\n mut b := new A(1)\n \
                          lock *a as mut v {{ twice(&mut *b) }}\n 0 }}"));
    assert!(o.reasons("add", RtKind::AccessCheck).contains(&ReasonKind::Parameter));
}

/// A task runs under the views held where it is started (and those the starting code runs under), not under every
/// view of the program: the `lock` block on another `A` ends before the start, so `work` and `get` (reading through
/// a copy of the link, which the foreign-free parameter argument does not follow) need no check. Started inside the
/// block, the task runs under its view, and the checks stay.
#[test]
fn tasks_run_under_the_views_held_at_their_start() {
    let src = "@copy struct A(i64 t)\ni64 get(&A a) { b := a\n b.t }\n\
               u0 work(&A a) { b := a\n discard b.t + get(a) }\n";
    let o = run(&format!(
        "{src}u8 main() {{ mut a := new A(0)\n lock *a as mut v {{ v.t += 1 }}\n c := A(2)\n \
         t := thread::spawn work(&c)\n t->join()\n 0 }}"
    ));
    assert!(o.all_proven("get", RtKind::AccessCheck) && o.all_proven("work", RtKind::AccessCheck));
    let o = run(&format!(
        "{src}u8 main() {{ mut a := new A(0)\n c := A(2)\n \
         lock *a as mut v {{ v.t += 1\n t := thread::spawn work(&c)\n t->join() }}\n 0 }}"
    ));
    for f in ["work", "get"] {
        let details = residual_details(&o, f);
        let lock = "a view of a value of type `A` during the access (in a `lock` block)";
        assert!(details.iter().any(|d| d.contains(lock)), "{f}: {details:?}");
    }
}

/// The details of the residual reasons of the access checks of `f`.
fn residual_details(o: &Out, f: &str) -> Vec<String> {
    o.verdicts(f, RtKind::AccessCheck)
        .iter()
        .flat_map(|v| match v {
            Verdict::Residual(r) => r.iter().map(|r| r.detail.clone()).collect(),
            _ => vec![],
        })
        .collect()
}

/// In a monomorphic program the generic stand-ins among the root types (`[T]`, `?T`, ...) are no root's type: the
/// view of the arm in `take` lies on a `Pen`, the access in `total` in the elements of a `[C]`, so it is proven.
/// A `Pen` read through another link while the arm runs stays checked: that root may be the matched one.
#[test]
fn generic_root_types_do_not_make_views_and_accesses_meet() {
    let src = "struct C(i64 fd, ?[i64] extra)\nstruct Pen(?[C] conns, i64 n)\n\
               i64 total(&mut [C] cs) { mut i64 n = 0\n for &c in cs { n += c.fd }\n n }\n\
               i64 peek(&Pen q) { r := q\n r.n }\n\
               i64 take(&mut Pen p, &Pen q) { if some(cs) = &mut p.conns { return total(&mut cs) + peek(q) }\n 0 }\n\
               u8 main() { mut c := C(3, some(new [1i64]))\n if some(e) = &mut c.extra { e.push(2) }\n \
               mut p := Pen(some(new [c]), 1)\n q := Pen(none, 2)\n take(&mut p, &q) as u8 }";
    let o = run(src);
    assert!(o.all_proven("total", RtKind::AccessCheck));
    assert!(!o.reasons("peek", RtKind::AccessCheck).is_empty());
}

#[test]
fn a_local_lent_to_a_running_context_stays_checked() {
    let o = run("u8 main() { mut i64 n = 1\n mut i64 m = 2\n p := thread::spawn { n + 1 }\n \
                 q := thread::spawn { &i64 l = &m\n *l }\n \
                 i64 a = Future::join(q)\n m += 1\n i64 b = Future::join(p)\n 0 }");
    assert!(o.verdicts("main", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven), "`m` after the join");
}

/// The value an arm matched in place is also reached through the storage that holds it: a write to the field or
/// to the element of the array is checked against the view of the arm, and so is a write to the whole struct.
#[test]
fn writes_around_a_value_matched_in_place_are_checked() {
    let items = "struct E(*mut i32 p)\nstruct M(?E slot, [?E] slots, i32 n)\n";
    for write in ["m.slot = none", "m.slots[0] = none", "*m = M(none, new [?E], 0)", "discard m.slots.pop()"] {
        let field = write.contains("slot ") || write.contains("*m");
        let scrutinee = if field { "&m.slot" } else { "&m.slots[0]" };
        let src = format!(
            "{items}i32 f(&mut M m) {{ if m.slots.len == 0 {{ return 0 }}\n if some(e) = {scrutinee} {{ {write}\n \
             return *e.p }}\n 0 }}\nu8 main() {{ mut m := M(some(E(new 1)), new [some(E(new 2))], 0)\n f(&mut m) as u8 }}"
        );
        let o = run(&src);
        let stays = !o.reasons("f", RtKind::AccessCheck).is_empty() || !o.hbc.diags.is_empty();
        assert!(stays, "`{write}` under the arm of `{scrutinee}` is neither checked nor rejected");
    }
}

/// Whether each access check left in the body of `f` is made through a lent link (D193).
fn lent_flags(o: &Out, f: &str) -> Vec<Lent> {
    let body = &o.mir.bodies[&o.def(f)];
    let stmts = body.blocks.iter().flat_map(|b| b.statements.iter());
    stmts
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(RtOp { kind: RtOpKind::CheckAccess { lent, .. }, .. }) => Some(*lent),
            _ => None,
        })
        .collect()
}

/// A tree whose children store the matched type: accesses to them are checked against the views of arms (D121).
const TREE: &str = "enum Tree(Branch([Tree]), Leaf(i64))\n\
     i64 count(&[Tree] kids) { kids.len as i64 }\n\
     u0 grow(&mut [Tree] kids) { kids.push(Tree::Leaf(1)) }\n";

/// D193: a callee given a link derived from an arm's in-place binding accesses the payload on the arm's behalf.
#[test]
fn a_binding_lent_to_a_callee_is_proven() {
    let src = format!(
        "{TREE}u8 main() {{ mut t := Tree::Branch(new [Tree::Leaf(1)])\n \
         if Branch(kids) = &mut t {{ grow(&mut kids)\n return count(&kids) as u8 }}\n 0 }}"
    );
    let o = run(&src);
    assert!(o.all_proven("count", RtKind::AccessCheck));
    assert!(o.all_proven("grow", RtKind::AccessCheck));
    // full instrumentation keeps the checks, as lent checks: they see the views of contexts only
    let o = run_in_mode(&src, HbcMode::Full);
    let flags = lent_flags(&o, "grow");
    assert!(!flags.is_empty() && flags.iter().all(|l| *l == Lent::Yes), "{flags:?}");
}

/// D193: copies of lent links, links to fields of the payload and parameters passed on (recursively) stay lent.
#[test]
fn a_binding_lent_through_a_derived_link_is_proven() {
    let o = run("struct Pair(?*Node next, i64 b)\nenum Node(Link(Pair), Nil)\n\
         i64 depth(&Pair p, i64 n) { if n == 0 { return p.b }\n depth(p, n - 1) }\n\
         u0 bump(&mut i64 b) { *b += 1 }\n\
         u8 main() { mut n := Node::Link(Pair(none, 1))\n \
         if Link(p) = &mut n { l := &p\n bump(&mut p.b)\n return depth(l, 2) as u8 }\n 0 }");
    assert!(o.all_proven("depth", RtKind::AccessCheck));
    assert!(o.verdicts("bump", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven));
}

/// D193: a parameter is always lent only if every call passes a lent link. If only some calls do (here the other
/// passes a link returned by a call, which may point anywhere, while the arm runs), the callee keeps its checks, but
/// takes a lending flag: the checks skip the views of `lock` blocks and match arms when the caller lent the link.
#[test]
fn a_parameter_lent_at_some_calls_takes_a_lending_flag() {
    let o = run(&format!(
        "{TREE}struct Shelf([Tree] kids)\n\
         &mut [Tree] kids_of(&mut Shelf s) {{ &mut s.kids }}\n\
         u8 main() {{ mut t := Tree::Branch(new [Tree::Leaf(1)])\n mut s := Shelf(new [Tree::Leaf(2)])\n \
         l := kids_of(&mut s)\n if Branch(kids) = &mut t {{ grow(&mut kids)\n grow(l) }}\n 0 }}"
    ));
    assert!(!o.reasons("grow", RtKind::AccessCheck).is_empty());
    let body = &o.mir.bodies[&o.def("grow")];
    let [flag] = body.lending_flags.as_slice() else { panic!("one lending flag: {:?}", body.lending_flags) };
    let flags = lent_flags(&o, "grow");
    assert!(!flags.is_empty() && flags.iter().all(|l| *l == Lent::IfLent(*flag)), "{flags:?}");
    // the calls pass the flag: set for the lent link, cleared for the other
    let main = &o.mir.bodies[&o.def("main")];
    let calls: Vec<&Vec<Lent>> = main
        .blocks
        .iter()
        .filter_map(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(f), lent, .. } if *f == o.def("grow") => Some(lent),
            _ => None,
        })
        .collect();
    assert_eq!(calls, [&vec![Lent::Yes], &vec![Lent::No]]);
}

/// D243 lexically free parameters: a callee that one call lends the arm's binding and the other gives a link to a
/// variable no `lock` block or match arm of the caller holds a view on is not checked against the callers' arms.
#[test]
fn a_parameter_lent_or_given_an_unviewed_variable_is_proven() {
    let o = run(&format!(
        "{TREE}struct Shelf([Tree] kids)\n\
         u8 main() {{ mut t := Tree::Branch(new [Tree::Leaf(1)])\n mut s := Shelf(new [Tree::Leaf(2)])\n \
         if Branch(kids) = &mut t {{ grow(&mut kids)\n grow(&mut s.kids) }}\n 0 }}"
    ));
    assert!(o.all_proven("grow", RtKind::AccessCheck));
}

/// D193: a callee given a lent link may reach the matched value through another path; accesses through that path
/// stay checked against the arm's view.
#[test]
fn another_path_to_a_lent_root_stays_checked() {
    let o = run("enum Bag(Items([Bag]), Empty)\nstruct Shelf(Bag bag)\n\
         usize f(&[Bag] items, &mut Shelf s) { n := items.len\n s.bag = Bag::Empty\n n }\n\
         u8 main() { mut s := Shelf(Bag::Items(new [Bag]))\n h := &mut s\n \
         if Items(items) = &h.bag { return f(&items, h) as u8 }\n 0 }");
    let verdicts = o.verdicts("f", RtKind::AccessCheck);
    assert!(verdicts.iter().any(|v| *v != Verdict::Proven), "the write to `s.bag`: {verdicts:?}");
    assert!(verdicts.contains(&Verdict::Proven), "the read through the lent link: {verdicts:?}");
}

/// D193: the binding of a `lock` block is lent to the callees it is passed to.
#[test]
fn a_lock_binding_lent_to_a_callee_is_proven() {
    let o = run("@copy struct A(i32 t)\nu0 add(&mut A a) { a.t += 1 }\n\
         u8 main() { mut a := new A(0)\n lock *a as mut v { add(&mut v)\n l := &mut v\n add(l) }\n 0 }");
    assert!(o.all_proven("add", RtKind::AccessCheck));
}

/// Accesses through a link into `sync` storage hold its lock: the link comes from the binding of a `lock` block and
/// does not outlive it (`lock_links`). A method called on the binding needs no check, whoever else calls it.
#[test]
fn methods_called_on_the_binding_of_a_sync_lock_are_proven() {
    let o = run("struct Cfg(u64 limit)\nimpl Cfg { u64 .limit() { this.limit }\n u0 mut.set(u64 l) { this.limit = l } }\n\
         sync Cfg G = Cfg(5)\nu64 via(&Cfg c) { c.limit() }\n\
         u8 main() { mut c := Cfg(3)\n c.set(4)\n mut u64 n = c.limit()\n \
         lock G as g { n += g.limit()\n n += via(&g) }\n lock G as mut g { g.set(n) }\n 0 }");
    for f in ["limit", "set", "via"] {
        assert!(o.verdicts(f, RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven), "{f}");
    }
}

/// The same method called under a caller's `lock` block on ordinary storage through another link keeps its check,
/// and the check is about that view only.
#[test]
fn accesses_under_a_callers_lock_on_ordinary_storage_stay_checked() {
    let o = run("@copy struct A(i64 t)\nimpl A { i64 .get() { this.t } }\nsync A G = A(1)\n\
         u8 main() { mut a := new A(0)\n b := new A(2)\n mut i64 n = 0\n \
         lock G as g { n += g.get() }\n lock *a as mut v { v.t += 1\n n += b.get() }\n 0 }");
    let details = residual_details(&o, "get");
    assert!(!details.is_empty());
    assert!(details.iter().all(|d| d.contains("in a `lock` block") && !d.contains("sync")), "{details:?}");
}

/// The shared views of match arms on a recursive type (estd json): `at` returns a link into the matched value and
/// `count` reads through its binding, but no write check and no exclusive registration may concern the roots, so
/// the views are erased with their releases although `total` may run inside its own arms.
const SHARED_ARMS: &str = "enum T(Leaf(i64 v), Node([T] kids))
impl T {
    usize .count() { match this { T::Node(kids) => kids.len, _ => 0 } }
    ?&T .at(usize i) { match this { T::Node(kids) => { if i < kids.len { return &kids[i] } none }
        _ => none } }
    usize .total() { match this { T::Node(kids) => { mut n := 0usize
        mut i := 0usize
        while i < kids.len { n += kids[i].total()
            i += 1 }
        n }
        _ => 1 } }
}
";

#[test]
fn shared_views_that_only_other_shared_views_concern_are_erased() {
    let src = format!(
        "{SHARED_ARMS}u8 main() {{ t := T::Node(new [T::Leaf(1), T::Leaf(2)])\n k := t.at(1) else return 1\n \
         (k.count() + t.total()) as u8 }}"
    );
    let o = run(&src);
    for f in ["count", "at", "total"] {
        assert!(o.all_proven(f, RtKind::ViewRegistration), "a shared view of `{f}` stays");
    }
}

/// A write that may run while a shared view is held keeps the view, and so does an exclusive registration that may
/// be entered while it is held (here in a function called from the arm); the release of every kept registration
/// stays with it. Views that no such operation can run under are still erased: those of `total`.
#[test]
fn shared_views_stay_for_writes_and_exclusive_views_while_held() {
    let write = "u0 f(&mut T t) { match &*t { T::Node(kids) => { n := kids.len\n *t = T::Leaf(n as i64) }\n _ => {} } }\n\
                 u8 main() { mut t := T::Node(new [T::Leaf(1)])\n f(&mut t)\n t.total() as u8 }";
    let exclusive = "u0 g(&mut T t) { match t { T::Node(kids) => kids.push(T::Leaf(1)),\n _ => {} } }\n\
                     usize f(&T t, &mut T u) { match t { T::Node(kids) => { g(u)\n kids.len }\n _ => 0 } }\n\
                     u8 main() { a := T::Node(new [T::Leaf(1)])\n mut b := T::Leaf(2)\n \
                     (f(&a, &mut b) + a.total()) as u8 }";
    for program in [write, exclusive] {
        let o = run(&format!("{SHARED_ARMS}{program}"));
        let kept = o.verdicts("f", RtKind::ViewRegistration);
        assert!(kept.len() >= 2 && kept.iter().all(|v| *v != Verdict::Proven), "{program}: {kept:?}");
        assert!(o.all_proven("total", RtKind::ViewRegistration), "{program}");
    }
}
