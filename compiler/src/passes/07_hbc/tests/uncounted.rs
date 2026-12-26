//! Uncounted link holders (`l`).

use super::*;

#[test]
fn links_whose_target_type_is_never_destroyed_are_uncounted() {
    let o = run(&format!(
        "{NODE}i32 sum(&Node n) {{ mut s := 0\n mut ?&Node c = some(n)\n while some(x) = c {{ s += x.v\n c = x.next }}\n s }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n discard sum(&*a)\n a.next = none\n 0 }}"
    ));
    assert!(o.all_proven("sum", RtKind::LinkCount));
    let sum = &o.mir.bodies[&o.def("sum")];
    assert!(sum.uncounted_links.contains(&crate::datastructures::ir::mir::Local(1)), "the parameter is uncounted");
}

#[test]
fn links_into_types_destroyed_during_their_life_stay_counted() {
    // the callee-side rule: `f` destroys a `Node` while `y` is live, so `y` and the callers' arguments stay counted
    let o = run(&format!(
        "{NODE}u0 f(&mut Node x, &Node y) {{ x.next = none\n i32 k = y.v }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n f(&mut *a, &*a.next?!)\n 0 }}"
    ));
    let f = &o.mir.bodies[&o.def("f")];
    assert!(!f.uncounted_links.contains(&crate::datastructures::ir::mir::Local(2)));
    assert!(o.verdicts("main", RtKind::LinkCount).iter().any(|v| *v != Verdict::Proven));
}

/// Another task may destroy a `sync` object while a function uses a link to it, whatever that function destroys itself:
/// the link is counted, also in an optional or in an array of links. A link into the locked value needs no count.
#[test]
fn links_to_sync_storage_are_counted() {
    let o = run("struct C(i64 v)\nu0 pause() { }\n\
         i64 value(&i64 p) { *p }\n\
         i64 read(&sync C c) { pause()\n mut r := 0i64\n lock *c as x { r = value(&x.v) }\n r }\n\
         i64 maybe(?&sync C c) { pause()\n if some(l) = c { read(l) } else { 0 } }\n\
         i64 all(&sync C c) { mut q := new [&sync C]\n q.push(c)\n pause()\n read(q[0]) }\n\
         u8 main() { *sync C o = new C(1)\n discard read(&*o) + maybe(some(&*o)) + all(&*o)\n 0 }");
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    let parameter = |f: &str| o.mir.bodies[&o.def(f)].uncounted_links.contains(&crate::datastructures::ir::mir::Local(1));
    for f in ["read", "maybe", "all"] {
        assert!(!parameter(f), "{f}");
    }
    assert!(!uncounted_local(&o, "all", "q"));
    assert!(parameter("value"));
}

/// Regression: `run` moves the array into a task, whose start checks its isolation, and the task destroys it. The
/// link `l` of the caller must be counted across the call, or the check passes and `l` dangles.
#[test]
fn links_stay_counted_across_calls_that_start_a_task() {
    let o = run("i64 run([i64] y) { f := thread::spawn { z := y\n z[0] }\n Future::join(f) }\n\
         u8 main() { [i64] y = [1, 2]\n l := &y[0]\n r := run(y)\n i64 v = *l + r\n 0 }");
    assert!(o.verdicts("main", RtKind::LinkCount).iter().any(|v| *v != Verdict::Proven));
    assert!(!o.all_proven("run", RtKind::IsolationCheck));
}

#[test]
fn moved_links_are_counted_consistently() {
    // the temporary holding `&*n` is moved into the heap object: it keeps its count although `keep` destroys nothing
    let o = run(&format!(
        "{NODE}@copy struct H(?&Node n)\nu0 keep(&Node n, &mut H h) {{ h.n = some(n) }}\n\
         u8 main() {{ mut h := new H(none)\n mut a := new Node(1, none)\n keep(&*a, &mut *h)\n a = new Node(2, none)\n 0 }}"
    ));
    assert!(o.verdicts("keep", RtKind::LinkCount).iter().any(|v| *v != Verdict::Proven));
}

/// Regression (fuzzer finding 013): `take(n, n)` passes the object as a link and moves it in as an owner. The
/// partially moved owner parameter is destroyed field by field, and those checked destructions inspect the object
/// the link parameter points to: the link stays counted (in the callee and in the caller).
#[test]
fn link_aliasing_a_destroyed_owner_parameter_is_counted() {
    let o = run("@copy struct L(i32 v)\nstruct N(i32 v, ?*L leaf, [i32] items)\n\
         u0 take(&mut N view, *N keep, u1 give) { if give { discard keep.items }\n view.v = 2 }\n\
         u8 main() { mut n := new N(1, some(new L(1)), new [i32])\n take(n, n, false)\n 0 }");
    let take = &o.mir.bodies[&o.def("take")];
    assert!(!take.uncounted_links.contains(&crate::datastructures::ir::mir::Local(1)));
    assert!(o.verdicts("main", RtKind::LinkCount).iter().any(|v| *v != Verdict::Proven));
}

/// A `@noescape` foreign function destroys nothing of the program, so a link held across a call of it can stay
/// uncounted; across a call of another foreign function (which may call back into oof code) it is counted.
#[test]
fn links_held_across_noescape_calls_are_uncounted() {
    let src = |attr: &str| {
        format!(
            "{NODE}extern \"C\" {{\n {attr} i64 tick()\n}}\n\
             i32 f(&Node n) {{ discard unsafe tick()\n n.v }}\n\
             u8 main() {{ a := new Node(1, none)\n discard f(&*a)\n 0 }}"
        )
    };
    let o = run(&src("@noescape"));
    assert!(o.mir.bodies[&o.def("f")].uncounted_links.contains(&crate::datastructures::ir::mir::Local(1)));
    let o = run(&src(""));
    assert!(!o.mir.bodies[&o.def("f")].uncounted_links.contains(&crate::datastructures::ir::mir::Local(1)));
}

/// Whether the local named `name` of the function `f` is an uncounted holder or container.
fn uncounted_local(o: &Out, f: &str, name: &str) -> bool {
    let body = &o.mir.bodies[&o.def(f)];
    let l = body.locals.iter().position(|d| d.name.as_deref() == Some(name)).expect("local");
    body.uncounted_links.contains(&crate::datastructures::ir::mir::Local(l as u32))
}

/// A worklist of links (`visit`): pushed, read by index and popped, never moved or linked, and nothing destroys a
/// `Node` while it holds links.
const WORKLIST: &str = "i32 visit(&Node n) {\n mut q := new [&Node]\n q.push(n)\n mut s := 0\n mut i := 0usize\n \
     while i < q.len {{ x := q[i]\n i += 1\n s += x.v\n if some(m) = &x.next {{ q.push(&*m) }} }}\n \
     while some(y) = q.pop() {{ s += y.v }}\n s }\n";

#[test]
fn a_local_worklist_of_links_is_uncounted() {
    let o = run(&format!(
        "{NODE}{WORKLIST}u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n discard visit(&*a)\n a.next = none\n 0 }}"
    ));
    assert!(uncounted_local(&o, "visit", "q"), "the worklist is an uncounted container");
    assert!(uncounted_local(&o, "visit", "y"), "what `pop` takes out of it is uncounted with it");
    assert!(o.all_proven("visit", RtKind::LinkCount));
}

#[test]
fn a_worklist_held_across_a_destruction_is_counted() {
    // the call of `cut` destroys a `Node` while `q` holds links to nodes
    let o = run(&format!(
        "{NODE}u0 cut(&mut Node n) {{ n.next = none }}\n\
         i32 f(&mut Node n, &Node m) {{ mut q := new [&Node]\n q.push(m)\n cut(n)\n q[0].v }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n b := new Node(3, none)\n discard f(&mut *a, &*b)\n 0 }}"
    ));
    assert!(!uncounted_local(&o, "f", "q"));
}

#[test]
fn a_destruction_before_the_first_push_leaves_the_worklist_uncounted() {
    let o = run(&format!(
        "{NODE}u0 cut(&mut Node n) {{ n.next = none }}\n\
         i32 f(&mut Node n, &Node m) {{ mut q := new [&Node]\n cut(n)\n q.push(m)\n q[0].v }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n b := new Node(3, none)\n discard f(&mut *a, &*b)\n 0 }}"
    ));
    assert!(uncounted_local(&o, "f", "q"));
}

#[test]
fn a_worklist_used_as_a_whole_is_counted() {
    let uses = [
        // moved into a call
        "u0 take([&Node] q) {}\ni32 f(&Node m) { mut q := new [&Node]\n q.push(m)\n take(q)\n 0 }\n",
        // linked
        "u0 look(&[&Node] q) {}\ni32 f(&Node m) { mut q := new [&Node]\n q.push(m)\n look(&q)\n 0 }\n",
        // an element written
        "i32 f(&Node m) { mut q := new [&Node]\n q.push(m)\n q[0] = m\n 0 }\n",
        // sliced
        "i32 f(&Node m) { mut q := new [&Node]\n q.push(m)\n s := q[..]\n s.len as i32 }\n",
    ];
    for f in uses {
        let o = run(&format!("{NODE}{f}u8 main() {{ a := new Node(1, none)\n discard f(&*a)\n 0 }}"));
        assert!(!uncounted_local(&o, "f", "q"), "{f}");
    }
}

/// A vertex with its out-edges, and two vertices of which the first links to the second.
const EDGES: &str = "struct V(i64 id, [&mut V] out)\n";
const TWO_VERTICES: &str = "mut a := new V(1, new [&mut V])\n mut b := new V(2, new [&mut V])\n a.out.push(&mut *b)\n";

#[test]
fn a_slice_held_while_a_work_list_of_its_type_grows_is_uncounted() {
    // `work` is an array of the type of the edges, but nothing links into it: its growth relocates no buffer the
    // slice may point into, so the slice needs no count and the edge arrays no relocation check
    let o = run(&format!(
        "{EDGES}i64 reach(&mut V v) {{ mut work := new [&mut V]\n mut i64 n = 0\n []mut &mut V s = v.out[..]\n \
         for w in s {{ n += w.id\n work.push(w) }}\n n + work.len as i64 }}\n\
         u8 main() {{ {TWO_VERTICES} discard reach(&mut *a)\n 0 }}"
    ));
    assert!(uncounted_local(&o, "reach", "s"));
    assert!(o.all_proven("reach", RtKind::LinkCount));
    assert!(o.all_proven("main", RtKind::RelocationCheck));
}

#[test]
fn a_slice_held_while_the_array_that_took_its_buffer_grows_is_counted() {
    // `work` takes over the buffer the slice points into: a region with foreign storage is not tracked
    let o = run(&format!(
        "{EDGES}i64 steal(&mut V v, &mut V x) {{ s := v.out[..]\n mut work := replace(&mut v.out, new [&mut V])\n \
         work.push(x)\n mut i64 n = 0\n for w in s {{ n += w.id }}\n v.out = work\n n }}\n\
         u8 main() {{ {TWO_VERTICES} discard steal(&mut *a, &mut *b)\n 0 }}"
    ));
    assert!(!uncounted_local(&o, "steal", "s"));
    assert!(!o.all_proven("steal", RtKind::RelocationCheck));
}

#[test]
fn a_slice_held_while_edges_of_another_vertex_grow_is_counted() {
    // the other vertex may be the one whose edges the slice points into
    let o = run(&format!(
        "{EDGES}i64 copy(&mut V v, &mut V to) {{ mut i64 n = 0\n []mut &mut V s = v.out[..]\n \
         for w in s {{ n += w.id\n to.out.push(w) }}\n n }}\n\
         u8 main() {{ {TWO_VERTICES} discard copy(&mut *a, &mut *b)\n 0 }}"
    ));
    assert!(!uncounted_local(&o, "copy", "s"));
    assert!(!o.all_proven("copy", RtKind::RelocationCheck));
}

/// Sorting a worklist by swapping its elements keeps it uncounted: the two links to element slots name the slots for
/// the `swap` only, which exchanges two of its values. A swap with an element of another array moves a value out of
/// it (also after the same slot link was swapped within the worklist), and a slot link used for something else may
/// store anything there: both make it counted.
#[test]
fn a_worklist_sorted_by_swaps_is_uncounted() {
    let sort = "i32 f(&Node m, &Node n) { mut q := new [&Node]\n q.push(m)\n q.push(n)\n \
                if q[1].v < q[0].v { swap(&mut q[0], &mut q[1]) }\n q[0].v }\n";
    let o = run(&format!("{NODE}{sort}u8 main() {{ a := new Node(1, none)\n b := new Node(2, none)\n discard f(&*a, &*b)\n 0 }}"));
    assert!(uncounted_local(&o, "f", "q"), "sorted by swaps");
    let uses = [
        // a swap with an element of another worklist
        "i32 f(&Node m, &Node n) { mut q := new [&Node]\n q.push(m)\n mut p := new [&Node]\n p.push(n)\n \
         swap(&mut q[0], &mut p[0])\n q[0].v }\n",
        // a pair of slot links swapped, then one of them with an element of another worklist
        "i32 f(&Node m, &Node n) { mut q := new [&Node]\n q.push(m)\n q.push(m)\n mut p := new [&Node]\n p.push(n)\n \
         &mut &Node a = &mut q[0]\n &mut &Node b = &mut q[1]\n &mut &Node c = &mut p[0]\n swap(a, b)\n swap(a, c)\n \
         q[0].v }\n",
        // a slot link written through after the swap
        "i32 f(&Node m, &Node n) { mut q := new [&Node]\n q.push(m)\n q.push(n)\n &mut &Node s = &mut q[0]\n \
         swap(s, &mut q[1])\n *s = n\n q[0].v }\n",
    ];
    for f in uses {
        let o = run(&format!("{NODE}{f}u8 main() {{ a := new Node(1, none)\n b := new Node(2, none)\n discard f(&*a, &*b)\n 0 }}"));
        assert!(!uncounted_local(&o, "f", "q"), "{f}");
    }
}
