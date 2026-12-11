//! Links that live for one call (`transient_links`): which locals count as linked only by the arguments of single
//! calls, and what the bounds analysis keeps about them.

use super::*;
use crate::datastructures::ir::mir::{
    Body, InstrId, Local, Operand, Place, RtOp, RtOpKind, Rvalue, Statement, StatementKind,
};
use crate::passes::hbc::transient_links::TransientLinks;

/// Runs `check` on the body of `main` of `src` (before hybrid borrow checking) and a function that finds its
/// transiently linked locals, by the names of the user variables.
fn transient_in_main(src: &str, check: impl FnOnce(&mut Body, &dyn Fn(&Body) -> Vec<String>)) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(diags.errors().next().is_none(), "front end errors");
    let mut mir = mir_build::build(&program, &typed);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let sums = summaries::compute(&rel, &mir.bodies);
    let main = program.defs.iter().find(|(_, d)| d.module == program.root && d.name == "main").expect("main").0;
    let find = |body: &Body| {
        let mut names: Vec<String> = TransientLinks::find(&rel, body, &sums)
            .locals()
            .into_iter()
            .map(|l| body.local(l).name.clone().unwrap_or_default())
            .collect();
        names.sort();
        names
    };
    check(mir.bodies.get_mut(&main).expect("body of main"), &find);
}

/// The temporaries that hold a link to the user variable `name`, with the block and statement assigning each.
fn links_to(body: &Body, name: &str) -> Vec<(usize, usize, Local)> {
    let mut out = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        for (k, st) in bb.statements.iter().enumerate() {
            if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &st.kind
                && body.local(place.local).name.as_deref() == Some(name)
                && let Some(t) = dest.whole_local()
            {
                out.push((b, k, t));
            }
        }
    }
    out
}

const FILL: &str = "u0 fill(&mut [i32] v) { v.push(1) }\ni32 first(&[i32] v) { v[0] }\n";

#[test]
fn transient_links_of_single_calls() {
    let src = format!("{FILL}u8 main() {{ mut [i32] v = new [i32]\n fill(&mut v)\n fill(&mut v)\n \
                       x := first(&v)\n 0 }}");
    transient_in_main(&src, |body, find| assert_eq!(find(body), vec!["v"]));
}

/// A link held by a variable, stored in a value, or taken as a raw address may be used after the call: the local
/// stays addressed.
#[test]
fn transient_links_not_for_lasting_links() {
    let named = format!("{FILL}u8 main() {{ mut [i32] v = new [i32]\n l := &mut v\n fill(l)\n 0 }}");
    transient_in_main(&named, |body, find| assert!(find(body).is_empty()));
    let stored = "struct H(&mut [i32] r)\nu0 put(H h) { h.r.push(1) }\n\
                  u8 main() { mut [i32] v = new [i32]\n put(H(&mut v))\n 0 }";
    transient_in_main(stored, |body, find| assert!(find(body).is_empty()));
    let raw = format!("{FILL}u8 main() {{ mut [i32] v = new [i32]\n p := &mut v as #mut [i32]\n fill(&mut v)\n 0 }}");
    transient_in_main(&raw, |body, find| assert!(find(body).is_empty()));
}

/// A callee that keeps something derived from the link: it stores it in a global, behind another parameter, or
/// returns it.
#[test]
fn transient_links_not_for_callees_that_keep_the_link() {
    let retains = "@tls\nmut ?&mut [i32] G = none\nu0 stash(&mut [i32] v) { G = some(v) }\n\
                   u8 main() { mut [i32] v = new [i32]\n stash(&mut v)\n 0 }";
    transient_in_main(retains, |body, find| assert!(find(body).is_empty()));
    let mixes = "struct H(?&mut [i32] r)\nu0 put(&mut H h, &mut [i32] v) { h.r = some(v) }\n\
                 u8 main() { mut [i32] v = new [i32]\n mut h := H(none)\n put(&mut h, &mut v)\n 0 }";
    transient_in_main(mixes, |body, find| assert_eq!(find(body), vec!["h"]));
    let returns = "&mut [i32] pass(&mut [i32] v) { v }\n\
                   u8 main() { mut [i32] v = new [i32]\n l := pass(&mut v)\n l.push(1)\n 0 }";
    transient_in_main(returns, |body, find| assert!(find(body).is_empty()));
}

/// A slice of an array stored in a local is a link into the local: passed to a single call it is transient, held
/// by a variable it is lasting.
#[test]
fn transient_links_of_slices() {
    let zap = "u0 zap([]mut u64 s) { s[0] = 9 }\n";
    let once = format!("{zap}u8 main() {{ mut a := [0u64, 0]\n zap(a[..])\n zap(a[..])\n 0 }}");
    transient_in_main(&once, |body, find| assert_eq!(find(body), vec!["a"]));
    let held = format!("{zap}u8 main() {{ mut a := [0u64, 0]\n []mut u64 s = a[..]\n zap(s)\n 0 }}");
    transient_in_main(&held, |body, find| assert!(find(body).is_empty()));
    let mixed = format!("{zap}u8 main() {{ mut a := [0u64, 0]\n zap(a[..])\n []mut u64 s = a[..]\n 0 }}");
    transient_in_main(&mixed, |body, find| assert!(find(body).is_empty()));
}

/// The temporary must be read by its call alone (a use visitor over the whole body); updating its own link count
/// does not read the target.
#[test]
fn transient_links_need_a_single_use_of_the_temporary() {
    let src = format!("{FILL}u8 main() {{ mut [i32] v = new [i32]\n mut [i32] w = new [i32]\n fill(&mut v)\n 0 }}");
    transient_in_main(&src, |body, find| {
        let [(b, k, t)] = links_to(body, "v")[..] else { panic!("one link to `v`") };
        let w = (0..body.locals.len() as u32).map(Local).find(|l| body.local(*l).name.as_deref() == Some("w"));
        let origin = body.blocks[b].statements[k].origin;
        let id = InstrId { item: body.owner, kind: RtKind::LinkCount, ordinal: u32::MAX };
        let op = |kind| StatementKind::Rt(RtOp { id, kind, test: None });
        body.blocks[b].statements.push(Statement { kind: op(RtOpKind::Retain { link: Place::local(t) }), origin });
        assert_eq!(find(body), vec!["v"], "a count update of the temporary is no use of the target");
        let copy = Rvalue::Use(Operand::Copy(Place::local(t)));
        let second = StatementKind::Assign(Place::local(w.expect("w")), copy);
        body.blocks[b].statements.push(Statement { kind: second, origin });
        assert!(find(body).is_empty(), "a second use of the temporary keeps `v` addressed");
    });
}

/// After a call given the only link to a local, only the lengths of its growable arrays that the callee's length
/// summary keeps are known. A shared link counts like a `mut` one: unsafe code may write through it.
#[test]
fn bounds_after_a_transient_call() {
    let keeps = "u0 bump(&mut [i32] v) { for i in 0..v.len { v[i] += 1 } }\n\
                 u0 add(&mut [i32] w, i32 x) { w.push(x) }\n\
                 u8 main() { mut [i32] fds = new [i32]\n fds.push(1)\n bump(&mut fds)\n mut [i32] set = new [i32]\n \
                 for fd in fds { add(&mut set, fd) }\n 0 }";
    assert!(run(keeps).all_proven("main", RtKind::BoundsCheck));
    let shrinks = "u0 shrink(&mut [i32] v) { discard v.pop() }\n\
                   u8 main() { mut [i32] v = new [i32]\n v.push(1)\n n := v.len\n shrink(&mut v)\n x := v[n - 1]\n 0 }";
    assert_eq!(run(shrinks).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    let index = "u0 bump(&mut usize p) { *p = 100 }\n\
                 u8 main() { a := [1, 2, 3]\n mut i := 0usize\n if i < a.len { bump(&mut i)\n x := a[i] }\n 0 }";
    assert_eq!(run(index).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
    let shared = "struct C(usize x)\n\
                  u0 poke(&C c) { unsafe { p := &c.x as #usize as #mut usize\n *p = 100 } }\n\
                  u8 main() { a := [1, 2, 3]\n c := C(0)\n if c.x < a.len { poke(&c)\n x := a[c.x] }\n 0 }";
    assert_eq!(run(shared).reasons("main", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}
