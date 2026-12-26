//! Regions: links into heap storage owned by locals (`lifetime::regions`), their summaries and parameter facts.

use super::*;
use crate::passes::hbc::lifetime::regions;

/// A box type and a heap object that stores a link to a `N`: links into `N` objects are counted by type.
const BOX: &str = "@copy struct N(i32 v)\nstruct Box(*mut N p)\n@copy struct Keep(?&N l)\n\
                   u0 stored(&mut Keep k) { n := new N(0)\n k.l = some(&*n)\n k.l = none }\n";

#[test]
fn checks_on_unlinked_regions_are_proven() {
    // `stored` keeps links into `N` objects counted; the region of `x` is closed and no holder links into it
    let o = run(&format!(
        "{BOX}u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n \
         {{ r := &*x.p\n i32 a = r.v }}\n x.p = new N(2)\n 0 }}"
    ));
    assert!(!o.all_proven("stored", RtKind::LifetimeCheck), "the type is counted");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

#[test]
fn a_holder_that_may_link_into_the_region_keeps_the_check() {
    let o = run(&format!(
        "{BOX}u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n mut ?&N r = none\n \
         if x.p.v > 0 {{ r = some(&*x.p) }}\n x.p = new N(2)\n i32 seen = if some(l) = r {{ l.v }} else {{ 0 }}\n 0 }}"
    ));
    let reasons = o.reasons("main", RtKind::LifetimeCheck);
    assert!(reasons.contains(&ReasonKind::PathJoin), "{reasons:?}");
    assert!(!reasons.contains(&ReasonKind::HeapTarget), "the region is tracked: {reasons:?}");
}

/// A link variable that is not used after the check has ended at its last use (D124): the check is proven.
#[test]
fn a_holder_not_used_after_the_check_has_ended() {
    let o =
        run(&format!("{BOX}u8 main() {{ mut x := Box(new N(1))\n &N r = &*x.p\n i32 v = r.v\n x.p = new N(2)\n 0 }}"));
    assert!(o.hbc.diags.is_empty() && o.all_proven("main", RtKind::LifetimeCheck));
}

#[test]
fn relocation_checks_follow_the_array_not_its_type() {
    // a slice of one `[i32]` is stored in a heap object; the other array is never linked
    let o = run("@copy struct View([]i32 s)\n\
         u8 main() { mut a := new [i32]\n a.push(1)\n v := new View(a[..])\n mut b := new [i32]\n b.push(2)\n \
         a.push(3)\n 0 }");
    let v = o.verdicts("main", RtKind::RelocationCheck);
    assert_eq!(v[0], Verdict::Proven, "before the slice exists");
    assert_eq!(v[1], Verdict::Proven, "`b` is never linked");
    assert!(matches!(v[2], Verdict::Residual(_) | Verdict::Refuted(_)), "the stored slice opens the region of `a`");
}

/// A link stored in a heap object that a local owns is followed with that local (a carrier): the analysis does not
/// see that the field was cleared, so the object keeps the check until it is gone.
#[test]
fn a_link_stored_in_an_owned_object_keeps_the_check_while_the_object_lives() {
    let main = |end: &str| {
        format!(
            "{BOX}u8 main() {{ mut x := Box(new N(1))\n x.p = new N(2)\n {{ mut k := new Keep(none)\n \
             k.l = some(&*x.p)\n k.l = none\n {end}\n 0 }}"
        )
    };
    let o = run(&main("x.p = new N(3) }"));
    let v = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| matches!(v, Verdict::Residual(_))), "`k` is alive at the overwrite: {v:?}");
    assert_eq!(o.reasons("main", RtKind::LifetimeCheck), vec![ReasonKind::StoredLink]);
    let o = run(&main("}\n x.p = new N(3)"));
    assert!(o.all_proven("main", RtKind::LifetimeCheck), "`k` is gone at the overwrite");
}

/// A link stored where the function cannot follow it (behind a link parameter) opens the region from there on.
#[test]
fn storing_a_link_opens_the_region_from_there_on() {
    let o = run(&format!(
        "{BOX}u0 f(&mut Keep k) {{ mut x := Box(new N(1))\n x.p = new N(2)\n k.l = some(&*x.p)\n k.l = none\n \
         x.p = new N(3) }}\nu8 main() {{ mut k := new Keep(none)\n f(&mut *k)\n 0 }}"
    ));
    let v = o.verdicts("f", RtKind::LifetimeCheck);
    assert_eq!(v.iter().filter(|v| **v == Verdict::Proven).count(), 1, "only the overwrite before the store: {v:?}");
    assert!(o.reasons("f", RtKind::LifetimeCheck).contains(&ReasonKind::StoredLink));
}

#[test]
fn owners_from_untracked_storage_open_the_region() {
    let src = format!(
        "{BOX}@tls\nmut ?*mut N G = none\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n \
         if some(n) = replace(&mut G, none) {{ x.p = n }}\n x.p = new N(2)\n 0 }}"
    );
    // (with the global followed as a region of `main`, the analysis sees that nothing links into its object)
    let untracked = crate::passes::hbc::Settings { thread_locals: false, ..per_analysis(HbcMode::Optimized) };
    let o = run_with(&src, untracked);
    assert!(!o.all_proven("main", RtKind::LifetimeCheck), "the object from the global may be linked");
    assert!(run(&src).all_proven("main", RtKind::LifetimeCheck));
}

/// The region summaries of the functions of `src`, by name.
fn summaries_of(src: &str, check: impl FnOnce(&dyn Fn(&str) -> regions::RegionSummary)) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let mir = mir_build::build(&program, &typed);
    let tcx = TyCx::new(&program, &typed);
    let rel = TypeRel::new(&tcx);
    let mut s = summaries::compute(&rel, &mir.bodies);
    regions::analyze(&rel, &mir.bodies, &mut s);
    let def = |name: &str| program.defs.iter().find(|(_, d)| d.name == name && d.kind == DefKind::Fn).unwrap().0;
    check(&|name| s.region(def(name)).expect("summary").clone());
}

#[test]
fn region_summaries_describe_merges_openings_and_links() {
    let src = "@copy struct N(i32 v)\nstruct Box(*mut N p)\n@copy struct Keep(?&N l)\n\
               u0 set(&mut Box b, *mut N n) { b.p = n }\n\
               i32 read(&Box b) { b.p.v }\n\
               &N get(&Box b) { &*b.p }\n\
               u0 keep(&Box b, &mut Keep k) { k.l = some(&*b.p) }\n\
               @tls\nmut ?&N G = none\nu0 stash(&Box b) { G = some(&*b.p) }\n\
               *mut N fresh(i32 v) { new N(v) }\n\
               *mut N same(*mut N n) { n }\n\
               u0 forward(&mut Box b, *mut N n) { set(b, n) }\n\
               u8 main() { 0 }";
    summaries_of(src, |s| {
        assert_eq!(s("set").class, vec![0, 0, 2], "the installed object joins the region of the box");
        assert!(s("read").untouched(0));
        assert!(s("get").links[0] && !s("get").open[0], "a returned link is the caller's");
        assert!(!s("keep").open[0] && s("keep").links[0], "a link stored behind a parameter is the caller's");
        assert!(s("stash").open[0], "the link stored in a global opens the region");
        assert!(!s("fresh").open[1], "the result is a new object");
        assert_eq!(s("same").class, vec![0, 0], "the result is the parameter");
        assert_eq!(s("forward").class, vec![0, 0, 2], "effects of callees are included");
    });
}

#[test]
fn region_summaries_list_owners_moved_through_found_links() {
    let src = "struct N(i32 v)\nstruct Slot(?*mut N n, ?&mut N last)\nstruct Shelf(?&mut Slot to)\n\
               u0 stash(&mut Shelf s, &mut Slot from) { if some(d) = s.to { d.n = from.n } }\n\
               u0 put(&mut Shelf s, *mut N x) { if some(d) = s.to { d.n = some(x) } }\n\
               ?*mut N take(&mut Shelf s) { if some(d) = s.to { return d.n }\n none }\n\
               u0 lend(&mut Slot r, &mut Shelf s) { mut p := new N(1)\n r.last = some(&mut *p)\n\
               if some(d) = s.to { d.n = some(p) } }\n\
               u0 forward(&mut Shelf s, &mut Slot from) { stash(s, from) }\n\
               u8 main() { 0 }";
    summaries_of(src, |s| {
        assert_eq!(s("stash").strays, [(1, 0)].into(), "from the slot into what the shelf's link reaches");
        assert_eq!(s("stash").class, vec![0, 1, 2], "which is no region of the function: nothing merges in it");
        assert_eq!(s("put").strays, [(1, 0)].into(), "the same for an owner passed by value");
        assert_eq!(s("take").strays, [(1, 0)].into(), "and for a value taken out of found storage: the result");
        // storage of the callers arrives in the result: links they hold may point into it, so it stays open for
        // them as well (`Step::Arrives`)
        assert!(s("take").open[1], "storage of the callers arrives in the result");
        assert_eq!(s("lend").stray_opens, [1].into(), "a linked object of the function's own arrives there");
        assert!(s("lend").strays.is_empty());
        assert_eq!(s("forward").strays, [(1, 0)].into(), "effects of callees are included");
        assert!(!s("stash").untouched(0) && !s("stash").untouched(1));
    });
}

/// Storage leaves a slot unless every place it may arrive in is known: in the body, in callees, and in destructors.
#[test]
fn region_summaries_say_which_storage_departs() {
    let src = "struct N(i32 v, ?*mut N next)\nstruct Shelf(?*mut N top)\nstruct Ref(&mut Shelf to)\n\
               @tls\nmut Shelf G = Shelf(none)\n\
               struct Bag(?*mut N it)\nimpl Bag { @implicit pub u0 drop(Self self) { G.top = self.it } }\n\
               u0 put(&mut Shelf s, *mut N t) { s.top = some(t) }\n\
               u0 away(*mut N t) { put(&mut G, t) }\n\
               u0 rest(&mut N n) { G.top = replace(&mut n.next, none) }\n\
               u0 end(*mut Bag b) { }\n\
               u0 found(&mut Ref r) { G.top = replace(&mut r.to.top, none) }\n\
               *mut N same(*mut N t) { t }\n\
               u8 main() { 0 }";
    summaries_of(src, |s| {
        assert_eq!(s("put").departs, [false; 3], "the object arrives where the caller's link points");
        assert!(s("away").departs[0], "which is a global here");
        assert!(s("rest").departs[0], "a part of what the link points into");
        assert!(s("end").departs[0], "the destructor moves the object on");
        assert_eq!(s("found").stray_opens, [0].into(), "storage only the callers know");
        assert_eq!(s("same").departs, [false; 2], "the result is a place of the caller");
    });
}

/// The storage behind a parameter whose type has no place for a link (`[]char`) is no destination of the links a
/// callee stores in what it reaches: the nodes keep slices of `src`, and the links to them stay in `reg`. The
/// second look of the region analysis proves the checks of such a body.
#[test]
fn storage_behind_a_parameter_without_link_places_receives_no_links() {
    let desk = "struct Node([]char name, i64 v)\nstruct Reg([&Node] seen)\nstruct Desk(&mut Reg reg)\n\
                u0 note(&mut Desk d, &Node n) { d.reg.seen.push(n) }\n";
    let o = run(&format!(
        "{desk}i64 run([]char src) {{ mut reg := Reg(new [&Node])\n a := new Node(src, 1)\n b := new Node(src, 2)\n \
         mut desk := Desk(&mut reg)\n note(&mut desk, &*a)\n note(&mut desk, &*b)\n desk.reg.seen[0].v }}\n\
         u8 main() {{ i64 v = run(\"abc\")\n 0 }}"
    ));
    assert!(o.all_proven("run", RtKind::LifetimeCheck), "the nodes, the desk and its links die together");
    // a node that dies before the list that links to it keeps its check
    let o = run(&format!(
        "{desk}i64 run([]char src) {{ mut reg := Reg(new [&Node])\n a := new Node(src, 1)\n \
         mut desk := Desk(&mut reg)\n note(&mut desk, &*a)\n {{ b := new Node(src, 2)\n note(&mut desk, &*b) }}\n \
         desk.reg.seen[1].v }}\nu8 main() {{ i64 v = run(\"abc\")\n 0 }}"
    ));
    let v = o.verdicts("run", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| *v != Verdict::Proven), "`reg` links into `b`: {v:?}");
    // a link that is held where a node is destroyed keeps the check as well, and is no error: only what no holder
    // links into is proven by the types of the parameters
    let o = run(&format!(
        "{desk}i64 run([]char src) {{ mut nodes := new [*Node]\n nodes.push(new Node(src, 1))\n \
         nodes.push(new Node(src, 2))\n l := &*nodes[0]\n {{ mut reg := Reg(new [&Node])\n \
         mut desk := Desk(&mut reg)\n note(&mut desk, &*nodes[1])\n note(&mut desk, &*nodes[1]) }}\n {{ _gone := nodes.pop()?! }}\n l.v }}\n\
         u8 main() {{ i64 v = run(\"abc\")\n 0 }}"
    ));
    let v = o.verdicts("run", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| matches!(v, Verdict::Residual(_))), "`l` may link into the popped node: {v:?}");
    assert!(o.hbc.diags.is_empty(), "the program compiled before the second look: {:?}", o.hbc.diags);
}

#[test]
fn parameter_regions_are_closed_if_every_call_passes_a_closed_region() {
    let reset = "u0 reset(&mut Box b) { b.p = new N(9) }\n";
    let o = run(&format!(
        "{BOX}{reset}u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n reset(&mut x)\n \
         mut y := new Box(new N(2))\n reset(&mut *y)\n 0 }}"
    ));
    assert!(o.all_proven("reset", RtKind::LifetimeCheck));
    // one caller holds a link into the region it passes
    let o = run(&format!(
        "use std.io\n{BOX}{reset}u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut x := Box(new N(1))\n \
         reset(&mut x)\n mut y := Box(new N(2))\n r := &*y.p\n reset(&mut y)\n io::println(f\"{{r.v}}\")\n 0 }}"
    ));
    assert!(o.reasons("reset", RtKind::LifetimeCheck).contains(&ReasonKind::StoredLink), "untracked: by type");
}

#[test]
fn the_holder_of_the_passed_link_does_not_open_the_parameter() {
    let o = run(&format!(
        "{BOX}u0 reset(&mut Box b) {{ b.p = new N(9) }}\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n mut y := new Box(new N(2))\n b := &mut *y\n \
         reset(b)\n reset(b)\n 0 }}"
    ));
    assert!(o.all_proven("reset", RtKind::LifetimeCheck));
}

#[test]
fn functions_called_through_reinterpreted_memory_have_open_parameters() {
    // a function pointer read from memory that a cast reinterprets may be `reset`: its callers are not all known
    let o = run(&format!(
        "{BOX}extern \"C\" {{ #mut u8 malloc(usize n) }}\n@copy struct Cb(fn u0 (&mut Box) f)\n\
         u0 reset(&mut Box b) {{ b.p = new N(9) }}\n\
         u0 any(&mut Box b) {{ p := unsafe malloc(8) as #mut Cb\n g := unsafe (*p).f\n g(b) }}\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n f := reset\n mut x := Box(new N(1))\n \
         f(&mut x)\n 0 }}"
    ));
    assert!(!o.all_proven("reset", RtKind::LifetimeCheck));
}

#[test]
fn functions_called_through_resolved_pointers_keep_their_parameter_facts() {
    // the only call of `reset` is through `f`, whose target set is `reset` (D155): it is a known call site
    let o = run(&format!(
        "{BOX}u0 reset(&mut Box b) {{ b.p = new N(9) }}\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n f := reset\n mut x := Box(new N(1))\n \
         f(&mut x)\n 0 }}"
    ));
    assert!(o.all_proven("reset", RtKind::LifetimeCheck));
}

#[test]
fn isolation_of_storage_lent_to_quiet_contexts_is_proven() {
    let sum = "i64 sum(&[i64] v) { mut s := 0i64\n for i in 0..v.len { s += v[i] }\n s }\n";
    let main = "u8 main() { mut data := new [i64]\n data.push(1)\n keep := new View(data[..])\n discard keep\n \
                mut d := new [i64]\n d.push(2)\n p := thread::spawn { CALLEE(&d) }\n q := thread::spawn { CALLEE(&d) }\n \
                i64 r = Future::join(p) + Future::join(q)\n 0 }";
    let o = run(&format!("@copy struct View([]i64 s)\n{sum}{}", main.replace("CALLEE", "sum")));
    assert!(o.all_proven("main", RtKind::IsolationCheck));
    // a context that takes a slice of the array is not quiet: while it runs, the count of the array is not zero; but
    // it is bounded by its join, and the only links into the array are those of contexts that read it, so the second
    // start (whose check does not count the links of running readers) is proven as well
    let first = "i64 first(&[i64] v) { s := v[..]\n s[0] }\n";
    let o = run(&format!("@copy struct View([]i64 s)\n{first}{}", main.replace("CALLEE", "first")));
    let v = o.verdicts("main", RtKind::IsolationCheck);
    assert_eq!(v, vec![Verdict::Proven, Verdict::Proven], "only readers link into the array");
    // a context lent the array for writing keeps the check of a later reader
    let poke = "i64 poke(&mut [i64] v) { v[0] = 1\n 0 }\n";
    let main_w = main.replace("q := thread::spawn { CALLEE(&d) }", "q := thread::spawn { poke(&mut d) }");
    let o = run(&format!("@copy struct View([]i64 s)\n{first}{poke}{}", main_w.replace("CALLEE", "first")));
    assert_eq!(o.verdicts("main", RtKind::IsolationCheck)[0], Verdict::Proven, "no context runs yet");
}

/// A linear handle owning an `N` (with [`BOX`]): its error-path destructor destroys the `N`, a lifetime check on the
/// region of its parameter.
const RES: &str = "@copy enum E(BAD)\n@linear struct Res(*mut N p)\nimpl Res { @implicit(on_error) u0 drop(Self self) {} }\n\
                   u0 fail(u1 b) !E { if b { oof::BAD } }\n";

#[test]
fn explicit_destructors_have_only_known_callers() {
    // called explicitly and at an error exit, each time with a closed region: the check in the destructor is proven
    let o = run(&format!(
        "{BOX}{RES}u0 work(u1 b) !E {{ r := Res(new N(1))\n fail(b)!\n r->drop() }}\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n work(true) catch {{}}\n 0 }}"
    ));
    assert!(o.all_proven("drop", RtKind::LifetimeCheck));
}

#[test]
fn error_exit_calls_of_destructors_are_judged() {
    // the only call is the one the error exit makes, after a link into the region was stored
    let o = run(&format!(
        "{BOX}{RES}u0 work(&mut Keep k) !E {{ r := Res(new N(1))\n k.l = some(&*r.p)\n fail(true)!\n r->drop() }}\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n work(&mut *k) catch {{}}\n 0 }}"
    ));
    assert!(!o.all_proven("drop", RtKind::LifetimeCheck));
}

#[test]
fn destructors_called_through_reinterpreted_memory_have_open_parameters() {
    let o = run(&format!(
        "{BOX}{RES}extern \"C\" {{ #mut u8 malloc(usize n) }}\n@copy struct Cb(fn u0 (Res) f)\n\
         u0 any(Res r) {{ p := unsafe malloc(8) as #mut Cb\n g := unsafe (*p).f\n g(r) }}\n\
         u8 main() {{ mut k := new Keep(none)\n stored(&mut *k)\n f := Res::drop\n f(Res(new N(1)))\n 0 }}"
    ));
    assert!(!o.all_proven("drop", RtKind::LifetimeCheck));
}

/// Two trees `v` (V -> C) and `d` (Y -> X) with a link `lx` to X; `moves` (with the functions `items`) moves X below
/// C through links to C and to Y that the mover only finds in memory; then `v` is replaced, which destroys X, and
/// `lx` is used.
fn moved_through_found_links(items: &str, moves: &str) -> String {
    format!(
        "struct Node(i64 v, ?*mut Node next)\nstruct Holder(&mut Node lv, &mut Node ly)\n{items}\n\
         u8 main() {{\n mut v := new Node(1, some(new Node(2, none)))\n \
         mut d := new Node(10, some(new Node(11, none)))\n lx := &mut *d.next?!\n {moves}\n \
         v = new Node(3, none)\n i64 seen = lx.v\n 0\n}}"
    )
}

/// Whether the program is rejected or keeps a lifetime check in `main` (the replacement of `v`).
fn guarded(o: &Out) -> bool {
    !o.errors().is_empty() || o.verdicts("main", RtKind::LifetimeCheck).iter().any(|v| *v != Verdict::Proven)
}

/// A callee that moves an owning value between two places it reaches only through links found behind a parameter
/// connects the regions those links point into: the caller treats them as one, so the link into the moved object
/// is seen where its new owner is destroyed.
#[test]
fn owners_moved_between_places_found_behind_a_parameter_connect_their_regions() {
    const DIRECT: &str = "mut h := Holder(&mut *v.next?!, &mut *d)\n shuffle(&mut h)";
    let through_a_local = "u0 shuffle(&mut Holder h) { x := replace(&mut h.ly.next, none)\n h.lv.next = x }";
    assert!(guarded(&run(&moved_through_found_links(through_a_local, DIRECT))));
    let swapped = "u0 shuffle(&mut Holder h) { swap(&mut h.ly.next, &mut h.lv.next) }";
    assert!(guarded(&run(&moved_through_found_links(swapped, DIRECT))));
    let by_value = "u0 shuffle(Holder h) { h.lv.next = replace(&mut h.ly.next, none) }";
    assert!(guarded(&run(&moved_through_found_links(by_value, "shuffle(Holder(&mut *v.next?!, &mut *d))"))));
    // the holder of the links is a local of a function in between
    let mix = format!(
        "{through_a_local}\nu0 mix(&mut Node a, &mut Node b) {{ mut h := Holder(a, b)\n shuffle(&mut h) }}"
    );
    assert!(guarded(&run(&moved_through_found_links(&mix, "mix(&mut *v.next?!, &mut *d)"))));
}

/// The same through callees of the callee: the links are passed on as arguments, the holder lies behind a second
/// link, the value travels through a result or through a parameter.
#[test]
fn moves_between_found_places_are_summarized_through_calls() {
    const DIRECT: &str = "mut h := Holder(&mut *v.next?!, &mut *d)\n shuffle(&mut h)";
    let passed_on = "u0 inner(&mut Node a, &mut Node b) { a.next = replace(&mut b.next, none) }\n\
                     u0 shuffle(&mut Holder h) { inner(h.lv, h.ly) }";
    assert!(guarded(&run(&moved_through_found_links(passed_on, DIRECT))));
    let nested = "u0 sw(&mut Holder h) { swap(&mut h.ly.next, &mut h.lv.next) }\nu0 shuffle(&mut Holder h) { sw(h) }\n\
                  struct Outer(&mut Holder inner)\nu0 top(&mut Outer o) { shuffle(o.inner) }";
    let from_outside = "mut h := Holder(&mut *v.next?!, &mut *d)\n mut o := Outer(&mut h)\n top(&mut o)";
    assert!(guarded(&run(&moved_through_found_links(nested, from_outside))));
    let by_result = "?*mut Node take(&mut Holder h) { replace(&mut h.ly.next, none) }\n\
                     u0 put(&mut Holder h, ?*mut Node x) { h.lv.next = x }\n\
                     u0 shuffle(&mut Holder h) { put(h, take(h)) }";
    assert!(guarded(&run(&moved_through_found_links(by_result, DIRECT))));
    let by_parameter = "u0 take(&mut Holder h, &mut ?*mut Node out) { *out = replace(&mut h.ly.next, none) }\n\
                        u0 put(&mut Holder h, &mut ?*mut Node from) { h.lv.next = replace(from, none) }\n\
                        u0 shuffle(&mut Holder h) { mut ?*mut Node t = none\n take(h, &mut t)\n put(h, &mut t) }";
    assert!(guarded(&run(&moved_through_found_links(by_parameter, DIRECT))));
}

/// A destructor and a function called through a pointer may move owning values through the links stored in the
/// value they are given, like any other callee.
#[test]
fn destructors_and_unknown_callees_move_through_found_links_too() {
    let destructor = "impl Holder {\n @implicit pub u0 drop(Self self) {\n \
                      self.lv.next = replace(&mut self.ly.next, none)\n }\n}\n\
                      u0 scope(&mut Node a, &mut Node b) { h := Holder(a, b) }";
    assert!(guarded(&run(&moved_through_found_links(destructor, "scope(&mut *v.next?!, &mut *d)"))));
    let through_a_pointer = "u0 sw(&mut Holder h) { swap(&mut h.ly.next, &mut h.lv.next) }\nu0 nop(&mut Holder h) { }\n\
                             struct Table([fn u0 (&mut Holder)] fs)\n\
                             u0 call(&mut Holder h, &Table t) { for f in t.fs { f(h) } }";
    let called = "mut t := Table(new [fn u0 (&mut Holder)])\n t.fs.push(nop)\n t.fs.push(sw)\n \
                  mut h := Holder(&mut *v.next?!, &mut *d)\n call(&mut h, &t)";
    assert!(guarded(&run(&moved_through_found_links(through_a_pointer, called))));
}

/// A function that only reads through the links it finds, or moves a value out of one found place and back into
/// it, connects nothing that the caller has to give up: the regions stay tracked and apart.
#[test]
fn reads_through_found_links_keep_the_regions_apart() {
    let reads = "i64 shuffle(&mut Holder h) { h.lv.v + h.ly.v }";
    let src = "struct Node(i64 v, ?*mut Node next)\nstruct Holder(&mut Node lv, &mut Node ly)\n".to_string()
        + reads
        + "\nu8 main() {\n mut v := new Node(1, some(new Node(2, none)))\n \
           mut d := new Node(10, some(new Node(11, none)))\n {\n lx := &mut *d.next?!\n \
           mut h := Holder(&mut *v.next?!, &mut *d)\n discard shuffle(&mut h)\n lx.v = 5\n }\n \
           v = new Node(3, none)\n 0\n}";
    let o = run(&src);
    assert!(o.errors().is_empty() && o.all_proven("main", RtKind::LifetimeCheck), "{:?}", o.errors());
}

/// `work` is given an array, takes its elements out one by one and hands each to a callee (`items`, called by
/// `stores`) that stores it into the local array `own`; then it overwrites what the elements of `own` own. The
/// caller of `work` links into an element of the array it passes if `linked`.
fn stored_by_a_callee(items: &str, stores: &str, linked: bool) -> Out {
    let seen = if linked { "u8 seen = *first as u8" } else { "" };
    run(&format!(
        "struct Todo(u64 id, [char] title)\nstruct H(&mut [Todo] into)\nstruct HH(&mut H inner)\n{items}\n\
         u0 work([Todo] y) {{\n mut z := y\n mut own := new [Todo]\n own.push(Todo(0, \"o\".copy()))\n {stores}\n \
         for i in 0..own.len {{ own[i].title = \"x\".copy() }}\n}}\n\
         u8 main() {{\n mut y := new [Todo]\n y.push(Todo(1, \"first\".copy()))\n first := &y[0].title[0]\n \
         work(y)\n {seen}\n 0\n}}"
    ))
}

/// A value taken out of storage the callers may link into stays as closed as that storage when a callee stores it
/// somewhere else: the temporary it travelled in is one class with the destination during the call, and the
/// destination keeps what the temporary had inherited when the temporary ends.
#[test]
fn a_value_stored_by_a_callee_keeps_what_it_inherited() {
    const THROUGH_H: &str = "{ mut h := H(&mut own)\n while some(t) = z.pop() { put(&mut h, t) } }";
    let stores = [
        ("u0 put(&mut [Todo] into, Todo t) { into.push(t) }", "while some(t) = z.pop() { put(&mut own, t) }"),
        ("u0 put(&mut H h, Todo t) { h.into.push(t) }", THROUGH_H),
        ("u0 put(&mut H h, Todo t) { h.into[0] = t }", THROUGH_H),
        ("u0 put(&mut H h, Todo t) { *h.into = new [t] }", THROUGH_H),
        ("u0 push(&mut H h, Todo t) { h.into.push(t) }\nu0 put(&mut H h, Todo t) { push(h, t) }", THROUGH_H),
        (
            "u0 put(&mut HH hh, Todo t) { hh.inner.into.push(t) }",
            "{ mut h := H(&mut own)\n mut hh := HH(&mut h)\n while some(t) = z.pop() { put(&mut hh, t) } }",
        ),
    ];
    let overwrite_kept = |o: &Out| {
        assert!(o.errors().is_empty(), "{:?}", o.errors());
        // the last lifetime check of `work` before the end of its scope: the overwritten title
        let v = o.verdicts("work", RtKind::LifetimeCheck);
        v.iter().filter(|v| **v != Verdict::Proven).count() > 1
    };
    for (items, by) in stores {
        assert!(overwrite_kept(&stored_by_a_callee(items, by, true)), "{items}");
        // no caller links into the array: the fact about the parameter still proves the overwrite
        assert!(!overwrite_kept(&stored_by_a_callee(items, by, false)), "{items}");
    }
}

/// A value whose destructor empties the growable array it owns (a relocation check `R` per `pop`) and destroys it (a
/// lifetime check `L`), and a struct that keeps a slice of a `[u8]`: storing one keeps links into `[u8]` counted.
const HOLDER: &str = "@copy struct View([]u8 bytes)\nstruct Holder(?[u8] buf)\n\
                      impl Holder {\n @implicit pub u0 drop(Self self) {\n if some(b) = self.buf {\n \
                      mut all := b\n while some(x) = all.pop() { discard x }\n }\n }\n}\n\
                      u0 keep(&mut [View] vs, &[u8] b) { vs.push(View(b[..])) }\n\
                      Holder fresh() { mut [u8] b = new [u8]\n b.push(1)\n Holder(some(b)) }\n";

/// The checks of the destructor of [`HOLDER`] in the program with the items `items` and the body of `main`.
fn holder_checks_proven(items: &str, main: &str) -> bool {
    let o = run(&format!("{HOLDER}{items}u8 main() {{ mut [u8] raw = new [u8]\n raw.push(5)\n mut [View] vs = new [View]\n \
                          keep(&mut vs, &raw)\n {main}\n x := vs[0].bytes[0]\n discard vs\n x }}"));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    // (`Holder::drop` comes first among the functions named `drop`)
    o.all_proven("drop", RtKind::RelocationCheck) && o.all_proven("drop", RtKind::LifetimeCheck)
}

/// Every destruction is a call site of the `@implicit` destructors it runs: if each passes a closed region, the
/// destructor's parameter is closed on entry.
#[test]
fn destructions_pass_closed_regions_to_implicit_destructors() {
    assert!(holder_checks_proven("", "{ h := fresh()\n discard h }"));
    assert!(holder_checks_proven("", "mut [Holder] hs = new [Holder]\n hs.push(fresh())\n discard hs.pop()"));
    assert!(holder_checks_proven("u0 eat(Holder h) { }\n", "eat(fresh())"));
}

/// A destruction of a value that a link points into refutes the fact, wherever the destruction happens: at the end
/// of a scope, by an overwrite (also through a link in a callee), in generic code.
#[test]
fn destructions_of_linked_values_refute_the_destructor_fact() {
    const LINKED: &str = "if some(b) = &h.buf { keep(&mut vs, &b) }";
    assert!(!holder_checks_proven("", &format!("{{ h := fresh()\n {LINKED} }}")));
    assert!(!holder_checks_proven("", &format!("mut h := fresh()\n {LINKED}\n h = fresh()")));
    let reset = "u0 reset(&mut Holder h) { *h = fresh() }\n";
    assert!(!holder_checks_proven(reset, &format!("mut h := fresh()\n {LINKED}\n reset(&mut h)")));
    let gone = "u0 gone[T](T x) { discard x }\n";
    assert!(!holder_checks_proven(gone, &format!("h := fresh()\n {LINKED}\n gone(h)")));
    // the other field of the destroyed value holds a link into it
    assert!(!holder_checks_proven("struct Pair(Holder h, ?View v)\n", "mut p := Pair(fresh(), none)\n \
                                   if some(b) = &p.h.buf { p.v = some(View(b[..])) }\n discard p"));
}

/// A destruction runs the destructors of a value and of what it owns one after the other (parents first): a link
/// that the outer destructor stores into a global points into the storage the inner one is given.
#[test]
fn destructors_run_later_by_a_destruction_see_what_earlier_ones_did() {
    let outer = "@tls mut [View] KEPT = new [View]\nstruct Outer(Holder h)\n\
                 impl Outer {\n @implicit pub u0 drop(Self self) {\n if some(b) = &self.h.buf { keep(&mut KEPT, &b) }\n }\n}\n";
    assert!(!holder_checks_proven(outer, "{ o := Outer(fresh())\n discard o }"));
    let quiet = "struct Outer(Holder h)\nimpl Outer {\n @implicit pub u0 drop(Self self) { }\n}\n";
    assert!(holder_checks_proven(quiet, "{ o := Outer(fresh())\n discard o }"));
}

/// One destruction runs the destructors of several values one after the other (the members of a group, the fields
/// of a value, the elements of an array): one whose receiver holds a link may link into a value destroyed after it.
#[test]
fn destructors_that_reach_other_storage_refute_the_whole_destruction() {
    let guard = "struct Guard(&mut Holder h, &mut [View] vs)\nimpl Guard {\n @implicit pub u0 drop(Self self) {\n \
                 if some(b) = &self.h.buf { keep(self.vs, &b) }\n }\n}\n";
    // `g` and `h` end in one group, `g` first
    assert!(!holder_checks_proven(guard, "{ mut h := fresh()\n g := Guard(&mut h, &mut vs) }"));
    let fields = format!("{guard}struct Both(?Guard g, Holder h)\n");
    assert!(!holder_checks_proven(&fields, "{ mut p := Both(none, fresh())\n p.g = some(Guard(&mut p.h, &mut vs)) }"));
    // a destructor whose receiver holds no link cannot reach the other members
    let quiet = "struct Count(i32 n)\nimpl Count {\n @implicit pub u0 drop(Self self) { }\n}\n";
    assert!(holder_checks_proven(quiet, "{ h := fresh()\n c := Count(1) }"));
}

/// The globals are destroyed after `main`: a `sync` global's heap storage is unlinked then (no `lock` block is open
/// and no task runs); that of other globals may be linked from storage that outlives the functions.
#[test]
fn globals_destroyed_at_the_exit_are_call_sites_too() {
    let sync = "sync Holder S = fresh()\n";
    assert!(holder_checks_proven(sync, "lock S as mut s { if some(b) = &mut s.buf { b.push(3) } }"));
    // the only destruction of a `Holder` is that of the global
    assert!(!holder_checks_proven("@tls mut Holder T = fresh()\n", "T.buf = none"));
    assert!(!holder_checks_proven("Holder G = fresh()\n", "u8 n = if some(b) = &G.buf { b[0] } else { 0 }"));
    // a link to a `sync` object the global owns is not tied to a `lock` block
    let objects = "struct Cell(i32 v)\nstruct Both(Holder h, ?*mut sync Cell c)\nsync Both S = Both(fresh(), none)\n";
    assert!(!holder_checks_proven(objects, "lock S as mut s { s.h.buf = none }"));
}
