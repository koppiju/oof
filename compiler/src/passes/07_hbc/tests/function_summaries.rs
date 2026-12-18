//! Function summaries (`retains`, `leaks`, `mixes`, `stores_into`, `departs`, `destroys`, `uses_metadata`).

use super::*;

#[test]
fn summaries_detect_retained_parameters() {
    // `hold` only puts the link into a local of its own, which ends with the call
    let src = "@copy struct P(i32 x)\n@copy struct H(?&P p)\nu0 keep(&P p, &mut H h) { h.p = some(p) }\n\
               i32 read(&P p) { p.x }\nu0 hold(&P p) { h := new H(some(p)) }\n\
               u0 forward(&P p, &mut H h) { keep(p, h) }\nu0 peek(&H h, &mut H g) { g.p = h.p }\n\
               @tls\nmut ?&P G = none\nu0 stash(&P p) { G = some(p) }\nu0 leak(&H h) { G = h.p }\n\
               u0 fetch(&mut H h) { h.p = G }\n\
               struct B(?*mut B next)\nu0 give(&mut B b, *mut B n) { b.next = some(n) }\nu8 main() { 0 }";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx { program: &program, typed: &typed };
    let rel = TypeRel::new(&tcx);
    let s = summaries::compute(&rel, &mir.bodies);
    let by_name: HashMap<&str, DefId> =
        program.defs.iter().filter(|(_, d)| d.kind == DefKind::Fn).map(|(id, d)| (d.name.as_str(), id)).collect();
    use summaries::Mix;
    let mixes = |f: &str, j: usize| s.mixes(by_name[f], j).into_iter().collect::<Vec<_>>();
    assert_eq!(s.retains(by_name["keep"], 0), Some(false), "the link stays behind `h`, which the caller follows");
    assert_eq!(mixes("keep", 0), vec![Mix { found: false, below: false, behind: 1, reached: false }]);
    assert_eq!(mixes("forward", 0), vec![Mix { found: false, below: false, behind: 1, reached: false }]);
    assert_eq!(s.retains(by_name["read"], 0), Some(false));
    assert_eq!(s.retains(by_name["hold"], 0), Some(false));
    assert_eq!(s.retains(by_name["stash"], 0), Some(true), "a global is nobody's to follow");
    // what `keep` stores behind `h` is its other parameter: the `mixes` summary says so exactly
    assert_eq!(s.stores_into(by_name["keep"], 1), Some(false), "only a parameter's link is stored behind `h`");
    assert_eq!(s.stores_into(by_name["keep"], 0), Some(false));
    assert_eq!(s.stores_into(by_name["forward"], 1), Some(false));
    assert_eq!(s.stores_into(by_name["fetch"], 0), Some(true), "a link of unknown origin is stored behind `h`");
    assert_eq!(mixes("peek", 0), vec![Mix { found: true, below: false, behind: 1, reached: false }], "a link found behind `h`");
    assert_eq!(s.leaks(by_name["peek"], 0), Some(false));
    assert_eq!(s.leaks(by_name["leak"], 0), Some(true), "a link read from what `h` points at is kept");
    assert_eq!(s.retains(by_name["leak"], 0), Some(false), "but not the link to `h` itself");
    assert_eq!(s.departs(by_name["keep"]), Some(false));
    assert_eq!(s.departs(by_name["give"]), Some(false), "the object stays in storage the callers know");
    assert!(s.departs_into(by_name["give"], 0), "the object leaves the locals of `give` for what `b` points to");
    assert!(!s.departs_into(by_name["give"], 1));
}

#[test]
fn summaries_destroys_include_callees_and_destructors() {
    let src = "struct Node(i32 v, ?*mut Node next)\n@copy struct Guard(i32 id)\n\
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
    let src = "use std.io\n@copy struct P(i32 x)\n\
               u0 locked(&mut P p) { lock *p as mut v { io::println(f\"{p.x}\") } }\n\
               u0 forward(&mut P p) { locked(p) }\n@copy struct Q(i32 x)\ni32 read(&Q q) { q.x }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        assert_eq!(s.uses_metadata(def("locked"), 0), Some(true));
        assert_eq!(s.uses_metadata(def("forward"), 0), Some(true), "uses of callees are included");
        assert_eq!(s.uses_metadata(def("read"), 0), Some(false));
    });
}
