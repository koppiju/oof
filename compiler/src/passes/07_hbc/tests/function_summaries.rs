//! Function summaries (`keeps`, `mixes`, `lodges`, `stores_into`, `departs`, `destroys`, `uses_metadata`).

use super::*;

/// Runs `check` on the summaries of the functions of `src`, with the function of the root module of a given name.
fn summaries_of(src: &str, check: impl FnOnce(&summaries::Summaries, &dyn Fn(&str) -> DefId)) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let mut s = summaries::compute(&rel, &mir.bodies);
    summaries::compute_metadata_uses(&rel, &mir.bodies, &mut s);
    let def = |name: &str| {
        let mut fns = program.defs.iter().filter(|(_, d)| d.kind == DefKind::Fn && d.module == program.root);
        fns.find(|(_, d)| d.name == name).expect("a function of that name").0
    };
    check(&s, &def);
}

/// Whether the function `f` may keep a link into the storage root its link parameter `i` points into, or into heap
/// storage that root owns.
fn retains(s: &summaries::Summaries, f: DefId, i: usize) -> Option<bool> {
    s.keeps(f, i).map(|k| k.direct || k.owned)
}

#[test]
fn summaries_detect_retained_parameters() {
    // `hold` only puts the link into a local of its own, which ends with the call
    let src = "@copy struct P(i32 x)\n@copy struct H(?&P p)\nu0 keep(&P p, &mut H h) { h.p = some(p) }\n\
               i32 read(&P p) { p.x }\nu0 hold(&P p) { h := new H(some(p)) }\n\
               u0 forward(&P p, &mut H h) { keep(p, h) }\nu0 peek(&H h, &mut H g) { g.p = h.p }\n\
               @tls\nmut ?&P G = none\nu0 stash(&P p) { G = some(p) }\nu0 leak(&H h) { G = h.p }\n\
               u0 fetch(&mut H h) { h.p = G }\n\
               struct B(?*mut B next)\nu0 give(&mut B b, *mut B n) { b.next = some(n) }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        use summaries::Mix;
        let mixes = |f: &str, j: usize| s.mixes(def(f), j).into_iter().collect::<Vec<_>>();
        assert_eq!(retains(s, def("keep"), 0), Some(false), "the link stays behind `h`, which the caller follows");
        assert_eq!(mixes("keep", 0), vec![Mix { found: false, below: false, behind: 1, reached: false }]);
        assert_eq!(mixes("forward", 0), vec![Mix { found: false, below: false, behind: 1, reached: false }]);
        assert_eq!(retains(s, def("read"), 0), Some(false));
        assert_eq!(retains(s, def("hold"), 0), Some(false));
        assert_eq!(retains(s, def("stash"), 0), Some(true), "a global is nobody's to follow");
        // what `keep` stores behind `h` is its other parameter: the `mixes` summary says so exactly
        assert_eq!(s.stores_into(def("keep"), 1), Some(false), "only a parameter's link is stored behind `h`");
        assert_eq!(s.stores_into(def("keep"), 0), Some(false));
        assert_eq!(s.stores_into(def("forward"), 1), Some(false));
        assert_eq!(s.stores_into(def("fetch"), 0), Some(true), "a link of unknown origin is stored behind `h`");
        let found_behind_h = vec![Mix { found: true, below: false, behind: 1, reached: false }];
        assert_eq!(mixes("peek", 0), found_behind_h, "a link found behind `h`");
        assert_eq!(s.keeps(def("peek"), 0).map(|k| k.found), Some(false));
        assert_eq!(s.keeps(def("leak"), 0).map(|k| k.found), Some(true), "a link read from what `h` points at is kept");
        assert_eq!(retains(s, def("leak"), 0), Some(false), "but not the link to `h` itself");
        assert_eq!(s.departs(def("keep")), Some(false));
        assert_eq!(s.departs(def("give")), Some(false), "the object stays in storage the callers know");
        assert!(s.departs_into(def("give"), 0), "the object leaves the locals of `give` for what `b` points to");
        assert!(!s.departs_into(def("give"), 1));
    });
}

/// A result whose type holds no link (a raw pointer, a number, a struct of them) is nothing the callers follow:
/// the links it was made from are retained, also when the conversion is the returned value itself.
#[test]
fn links_converted_into_a_link_free_result_are_retained() {
    let src = "@copy struct P(i32 x)\n@copy struct Raw(#mut P p)\n@copy struct L(&mut P r)\n\
               #mut P addr(&mut P p) { p as #mut P }\nusize num(&mut P p) { p as #mut P as usize }\n\
               Raw wrap(&mut P p) { Raw(p as #mut P) }\n\
               #mut P field(L l) { l.r as #mut P }\n#mut P via(&mut P p) { addr(p) }\n\
               &mut P back(&mut P p) { p }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        for f in ["addr", "num", "wrap", "via"] {
            assert_eq!(retains(s, def(f), 0), Some(true), "`{f}`");
        }
        assert_eq!(s.keeps(def("field"), 0).map(|k| k.found), Some(true), "the link found in `l`");
        assert_eq!(retains(s, def("back"), 0), Some(false), "a returned link is the callers' to follow");
    });
}

/// A link into heap storage owned by what a parameter points into is kept like a link to the parameter's target:
/// whoever has it reads and writes the links stored there.
#[test]
fn links_into_storage_owned_by_a_parameter_are_kept() {
    let src = "@copy struct P(i32 x)\nstruct N(?&P p)\nstruct X(*mut N n, [N] more)\n\
               @tls\nmut ?&mut N G = none\n@tls\nmut ?[]mut N S = none\n\
               u0 below(&mut X x) { G = some(&mut *x.n) }\nu0 elements(&mut X x) { S = some(x.more[..]) }\n\
               u0 through(&mut X x) { below(x) }\n&mut N lend(&mut X x) { &mut *x.n }\n\
               u0 inner(&mut N n) { G = some(n) }\nu0 outer(&mut X x) { inner(&mut *x.n) }\n\
               i32 read(&X x) { if some(p) = x.n.p { p.x } else { 0 } }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        use summaries::Kept;
        for f in ["below", "elements", "through", "outer"] {
            let kept = s.keeps(def(f), 0).expect("a function with a body");
            assert!(kept.owned && !kept.direct, "`{f}` keeps a link below `x`, not one to `x`: {kept:?}");
            assert_eq!(retains(s, def(f), 0), Some(true), "`{f}`");
            assert!(!s.forgets(def(f), 0), "`{f}`");
        }
        let inner = s.keeps(def("inner"), 0).expect("a function with a body");
        assert!(inner.direct && !inner.owned, "{inner:?}");
        assert_eq!(s.keeps(def("lend"), 0), Some(Kept::default()), "a returned link is the callers' to follow");
        assert!(s.forgets(def("lend"), 0) && s.forgets(def("read"), 0));
    });
}

/// A function that joins a future it is given finds what the context yields behind that parameter.
#[test]
fn links_yielded_by_a_joined_future_parameter_are_found_behind_it() {
    let src = "use std.thread\n@copy struct P(i32 x)\n@copy struct H(?&P p)\n@tls\nmut ?&P G = none\n\
               u0 stash(Future[&P] f) { G = some(f->join()) }\nu0 put(Future[&P] f, &mut H h) { h.p = some(f->join()) }\n\
               &P wait(Future[&P] f) { f->join() }\ni32 read(Future[&P] f) { f->join().x }\n\
               u0 pass(Future[&P] f) { stash(f) }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        assert_eq!(s.keeps(def("stash"), 0).map(|k| k.found), Some(true), "the yielded link is kept in a global");
        assert_eq!(s.keeps(def("pass"), 0).map(|k| k.found), Some(true), "also by a callee that joins the future");
        let mixed: Vec<_> = s.mixes(def("put"), 0).into_iter().collect();
        assert!(!mixed.is_empty() && mixed.iter().all(|m| m.found && m.behind == 1), "{mixed:?}");
        assert!(s.returns(def("wait"), 0).found, "the yielded link is returned");
        assert!(s.forgets(def("wait"), 0) && s.forgets(def("read"), 0));
        assert!(!s.returns(def("read"), 0).found);
    });
}

#[test]
fn summaries_destroys_include_callees_and_destructors() {
    let src = "struct Node(i32 v, ?*mut Node next)\n@copy struct Guard(i32 id)\n\
               @tls\nmut ?*mut Node G = none\n\
               impl Guard { @implicit pub u0 drop(Self self) { G = none } }\n\
               u0 clear(&mut Node n) { n.next = none }\nu0 outer(&mut Node n) { clear(n) }\n\
               u0 guarded() { g := Guard(1) }\ni32 read(&Node n) { n.v }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        let node = s.destroys(def("clear"));
        assert!(!node.is_empty() && !node.all);
        assert_eq!(s.destroys(def("outer")), node, "effects of callees are included");
        assert_eq!(s.destroys(def("guarded")), node, "effects of destructors run by destruction glue are included");
        assert!(s.destroys(def("read")).is_empty());
    });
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

#[test]
fn summaries_lodge_links_to_objects_handed_to_the_callers() {
    // `join` and `adopt` link an object of their own and move it into the ring; `make` returns a ring whose links
    // point into its own storage; `stray` and `shelve` also move an owner where no slot receives it
    let src = "struct N(i32 v)\nstruct R([*mut N] nodes, ?&mut N last)\nstruct Shelf(?&mut R to)\n\
               @tls\nmut ?*mut N G = none\n\
               u0 join(&mut R r, i32 v) { mut p := new N(v)\n r.last = some(&mut *p)\n r.nodes.push(p) }\n\
               u0 adopt(&mut R r, *mut N p) { r.last = some(&mut *p)\n r.nodes.push(p) }\n\
               R make() { mut r := R(new [*mut N], none)\n join(&mut r, 1)\n r }\n\
               u0 stray(&mut R r, i32 v) { mut p := new N(v)\n r.last = some(&mut *p)\n G = some(p) }\n\
               u0 shelve(&mut R r, &mut Shelf s, i32 v) { mut p := new N(v)\n r.last = some(&mut *p)\n\
               if some(o) = s.to { o.nodes.push(p) } }\nu8 main() { 0 }";
    summaries_of(src, |s, def| {
        use summaries::{Lodge, LodgeAt};
        let lodges = |f: &str| s.lodges(def(f)).into_iter().collect::<Vec<_>>();
        let behind_ring = vec![Lodge { at: LodgeAt::Behind(0), reached: false }];
        assert_eq!(lodges("join"), behind_ring, "the link to the new node is stored in the ring it moves into");
        assert_eq!(s.stores_into(def("join"), 0), Some(false), "a lodged link is one the callers can follow");
        assert!(s.departs_into(def("join"), 0), "which is where the node arrives");
        assert_eq!(lodges("adopt"), behind_ring, "an object given by value is the function's own, too");
        assert_eq!(lodges("make"), vec![Lodge { at: LodgeAt::Result, reached: false }], "the result links into itself");
        assert_eq!(s.returns_foreign(def("make")), Some(false));
        assert!(s.settles(def("make")), "passing a link to `join` moves no owner out of sight");
        assert!(!s.settles(def("stray")), "the node may end in a global");
        assert!(lodges("stray").is_empty());
        assert_eq!(s.stores_into(def("stray"), 0), Some(true), "so the link is one the callers cannot follow");
        assert!(!s.settles(def("shelve")), "the node may end in storage found through a stored link");
        assert!(lodges("shelve").is_empty());
    });
}
