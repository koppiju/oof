//! Function summaries (`retains`, `destroys`, `uses_metadata`).

use super::*;

#[test]
fn summaries_detect_retained_parameters() {
    let src = "copy struct P(i32 x)\ncopy struct H(&P p)\nu0 keep(&P p) { h := new H(p) }\ni32 read(&P p) { p.x }\n\
               u0 forward(&P p) { keep(p) }\nu8 main() { 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx { program: &program, typed: &typed };
    let rel = TypeRel::new(&tcx);
    let s = summaries::compute(&rel, &mir.bodies);
    let by_name: HashMap<&str, DefId> =
        program.defs.iter().filter(|(_, d)| d.kind == DefKind::Fn).map(|(id, d)| (d.name.as_str(), id)).collect();
    assert_eq!(s.retains(by_name["keep"], 0), Some(true));
    assert_eq!(s.retains(by_name["read"], 0), Some(false));
    assert_eq!(s.retains(by_name["forward"], 0), Some(true));
}

#[test]
fn summaries_destroys_include_callees_and_destructors() {
    let src = "@affine struct Node(i32 v, ?*mut Node next)\ncopy struct Guard(i32 id)\n\
               @tls\nmut ?*mut Node G = none\n\
               impl Guard { @implicit pub u0 drop(Self self) { G = none } }\n\
               u0 clear(&mut Node n) { n.next = none }\nu0 outer(&mut Node n) { clear(n) }\n\
               u0 guarded() { g := Guard(1) }\ni32 read(&Node n) { n.v }\nu8 main() { 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx { program: &program, typed: &typed };
    let rel = TypeRel::new(&tcx);
    let s = summaries::compute(&rel, &mir.bodies);
    let def = |name: &str| program.defs.iter().find(|(_, d)| d.name == name && d.kind == DefKind::Fn).unwrap().0;
    let node = s.destroys(def("clear"));
    assert!(!node.is_empty() && !node.all);
    assert_eq!(s.destroys(def("outer")), node, "effects of callees are included");
    assert_eq!(s.destroys(def("guarded")), node, "effects of destructors run by destruction glue are included");
    assert!(s.destroys(def("read")).is_empty());
}

/// Summaries of a program's functions, by name.
fn summaries_of(src: &str, check: impl FnOnce(&summaries::Summaries, &dyn Fn(&str) -> DefId)) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx { program: &program, typed: &typed };
    let rel = TypeRel::new(&tcx);
    let mut s = summaries::compute(&rel, &mir.bodies);
    summaries::compute_metadata_uses(&rel, &mir.bodies, &mut s);
    let def = |name: &str| program.defs.iter().find(|(_, d)| d.name == name && d.kind == DefKind::Fn).unwrap().0;
    check(&s, &def);
}

#[test]
fn summaries_detect_metadata_uses_of_link_parameters() {
    let src = "use std.io\ncopy struct P(i32 x)\n\
               u0 locked(&mut P p) { lock *p as mut v { io::println(\"%\", p.x) } }\n\
               u0 forward(&mut P p) { locked(p) }\ncopy struct Q(i32 x)\ni32 read(&Q q) { q.x }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        assert_eq!(s.uses_metadata(def("locked"), 0), Some(true));
        assert_eq!(s.uses_metadata(def("forward"), 0), Some(true), "uses of callees are included");
        assert_eq!(s.uses_metadata(def("read"), 0), Some(false));
    });
}
