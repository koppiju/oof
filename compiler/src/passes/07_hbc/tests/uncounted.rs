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
