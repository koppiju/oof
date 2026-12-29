//! Lock regions (`lifetime::lock_regions`): `sync` storage held for writing is a region of its block; the
//! installations that take the fact away again.

use super::*;

/// A list in `sync` storage, and a function that keeps links into `Todo` arrays counted by type.
const TODOS: &str = "struct Todo(u64 id, [u8] title)\nstruct Todos([Todo] items, u64 next)\nstruct Keep(?&Todo l)\n\
     u0 stored(&mut Keep k) { mut xs := new [Todo]\n xs.push(Todo(0, new [u8]))\n k.l = some(&xs[0])\n k.l = none }\n\
     u0 count_links() { mut k := new Keep(none)\n stored(&mut *k) }\n";

fn todos(body: &str) -> Out {
    let o = run(&format!("{TODOS}{body}"));
    assert!(o.hbc.diags.is_empty(), "{:?}", o.errors());
    o
}

fn kept(v: &Verdict) -> bool {
    !matches!(v, Verdict::Proven)
}

#[test]
fn a_push_onto_storage_locked_for_writing_is_proven() {
    // the handler is called through a pointer: nothing is known about what `db` gives access to
    let o = todos(
        "u0 add(&mut sync Todos db) { lock *db as mut d { d.items.push(Todo(d.next, new [u8]))\n d.next += 1 } }\n\
         u8 main() { count_links()\n sync Todos g = Todos(new [Todo], 1)\n fn u0 (&mut sync Todos) h = add\n \
         h(&mut g)\n 0 }",
    );
    assert!(o.all_proven("add", RtKind::RelocationCheck));
    assert!(!o.all_proven("stored", RtKind::RelocationCheck) || !o.all_proven("stored", RtKind::LifetimeCheck));
}

#[test]
fn a_link_of_the_block_that_lives_over_the_push_keeps_the_check() {
    let o = todos(
        "sync Todos G = Todos(new [Todo], 1)\n\
         u8 main() { count_links()\n lock G as mut d { d.items.push(Todo(1, new [u8]))\n l := &d.items[0]\n \
         d.items.push(Todo(2, new [u8]))\n u64 seen = l.id }\n 0 }",
    );
    let v = o.verdicts("main", RtKind::RelocationCheck);
    assert_eq!(v[0], Verdict::Proven, "no link exists yet");
    assert!(kept(&v[1]), "`l` links into the elements");
}

#[test]
fn overwrites_and_values_moved_out_of_the_block_are_proven() {
    let o = todos(
        "sync Todos G = Todos(new [Todo], 1)\n\
         u0 remove(u64 id) { lock G as mut d { mut rest := new [Todo]\n \
         for t in replace(&mut d.items, new [Todo]) { if t.id != id { rest.push(t) } }\n d.items = rest } }\n\
         u0 rename(u64 id) { lock G as mut d { for &mut t in d.items { if t.id == id { t.title = new [u8] } } } }\n\
         u8 main() { count_links()\n remove(1)\n rename(2)\n 0 }",
    );
    for f in ["remove", "rename"] {
        let checked = |k: &RtKind| matches!(k, RtKind::RelocationCheck | RtKind::LifetimeCheck);
        assert!(!o.remaining_ops(f).iter().any(checked), "{f}");
    }
}

#[test]
fn a_callee_given_the_locked_storage_gets_its_parameter_fact() {
    let o = todos(
        "sync Todos G = Todos(new [Todo], 1)\n\
         u0 put(&mut [Todo] xs, Todo t) { xs.push(t) }\n\
         u8 main() { count_links()\n lock G as mut d { put(&mut d.items, Todo(1, new [u8])) }\n 0 }",
    );
    assert!(o.all_proven("put", RtKind::RelocationCheck));
    // a link of the caller over the call refutes the fact
    let o = todos(
        "sync Todos G = Todos(new [Todo], 1)\n\
         u0 put(&mut [Todo] xs, Todo t) { xs.push(t) }\n\
         u8 main() { count_links()\n lock G as mut d { d.items.push(Todo(0, new [u8]))\n l := &d.items[0]\n \
         put(&mut d.items, Todo(1, new [u8]))\n u64 seen = l.id }\n 0 }",
    );
    assert!(!o.all_proven("put", RtKind::RelocationCheck));
}

/// The second block of `main` pushes onto the storage; `first` is what happens to the storage before.
fn later_push(decls: &str, first: &str) -> Vec<Verdict> {
    let o = todos(&format!(
        "{decls}\nu8 main() {{ count_links()\n {first}\n lock G as mut d {{ d.items.push(Todo(9, new [u8])) }}\n \
         u64 seen = l.id\n 0 }}"
    ));
    let v = o.verdicts("main", RtKind::RelocationCheck);
    vec![v.last().expect("the push of the second block").clone()]
}

/// `work` is given an array, does `first` with it and then pushes onto the storage of `G`; its caller links into
/// the array over the call if `linked` (a link `work` cannot see: where the link is in sight, moving the array
/// into `sync` storage is a compile error).
fn push_after(decls: &str, first: &str, linked: bool) -> Verdict {
    let seen = if linked { "u64 seen = l.id" } else { "" };
    let o = todos(&format!(
        "{decls}\nu0 work([Todo] y) {{ {first}\n lock G as mut d {{ d.items.push(Todo(9, new [u8])) }} }}\n\
         u8 main() {{ count_links()\n {LINKED} work(y)\n {seen}\n 0 }}"
    ));
    o.verdicts("work", RtKind::RelocationCheck).last().expect("the push of the last block").clone()
}

const GLOBAL: &str = "sync Todos G = Todos(new [Todo], 1)";
const LINKED: &str = "mut y := new [Todo]\n y.push(Todo(1, new [u8]))\n l := &y[0]\n";

#[test]
fn a_value_that_is_linked_when_it_moves_in_takes_the_fact_away() {
    let set = format!("{GLOBAL}\nu0 set(&mut Todos t, [Todo] y) {{ t.items = y }}");
    let stores = [
        (GLOBAL, "lock G as mut d { d.items = y }"),
        (GLOBAL, "mut z := y\n lock G as mut d { swap(&mut d.items, &mut z) }"),
        (set.as_str(), "lock G as mut d { set(&mut d, y) }"),
    ];
    for (decls, store) in stores {
        // the link would point into the storage of `G` outside of every block
        assert!(kept(&push_after(decls, store, true)), "{store}");
        // without the link the storage stays a region
        assert_eq!(push_after(decls, store, false), Verdict::Proven, "{store}");
    }
}

#[test]
fn a_link_into_storage_moved_out_and_back_in_takes_the_fact_away() {
    let v = later_push(
        GLOBAL,
        "lock G as mut d { d.items.push(Todo(1, new [u8])) }\n mut &Todo l = &Todo(0, new [u8])\n \
         lock G as mut d { x := replace(&mut d.items, new [Todo])\n if x.len > 0 { l = &x[0] }\n d.items = x }",
    );
    assert!(kept(&v[0]), "`l` was not derived from the binding, so nothing ends it with the block");
}

/// `work` creates `sync` storage `g` from the array it is given by `creation` and pushes onto it; its caller
/// links into the array over the call if `linked`.
fn push_after_creation(creation: &str, target: &str, linked: bool) -> Verdict {
    let seen = if linked { "u64 seen = l.id" } else { "" };
    let o = todos(&format!(
        "u0 work([Todo] y) {{ {creation}\n lock {target} as mut d {{ d.items.push(Todo(2, new [u8])) }} }}\n\
         u8 main() {{ count_links()\n {LINKED} work(y)\n {seen}\n 0 }}"
    ));
    o.verdicts("work", RtKind::RelocationCheck).last().expect("the push").clone()
}

#[test]
fn sync_storage_created_from_a_linked_value_is_no_region() {
    let creations = [("sync Todos g = Todos(y, 1)", "g"), ("*mut sync Todos g = new Todos(y, 1)", "*g")];
    for (creation, target) in creations {
        assert!(kept(&push_after_creation(creation, target, true)), "{creation}");
        assert_eq!(push_after_creation(creation, target, false), Verdict::Proven, "{creation}");
    }
    let by_parameter = todos(
        "u0 keep(&mut sync Todos db, [Todo] y) { lock *db as mut d { d.items = y } }\n\
         u0 grow(&mut sync Todos db) { lock *db as mut d { d.items.push(Todo(2, new [u8])) } }\n\
         u8 main() { count_links()\n sync Todos g = Todos(new [Todo], 1)\n mut y := new [Todo]\n \
         y.push(Todo(1, new [u8]))\n l := &y[0]\n keep(&mut g, y)\n grow(&mut g)\n u64 seen = l.id\n 0 }",
    );
    assert!(!by_parameter.all_proven("grow", RtKind::RelocationCheck), "the caller of `keep` links into `y`");
}

#[test]
fn two_bindings_of_one_block_may_lock_the_same_storage() {
    let o = todos(
        "u0 both(&mut sync Todos a, &mut sync Todos b) { lock *a as mut x, *b as mut y {\n \
         x.items.push(Todo(1, new [u8]))\n l := &x.items[0]\n y.items.push(Todo(2, new [u8]))\n u64 seen = l.id } }\n\
         u8 main() { count_links()\n sync Todos g = Todos(new [Todo], 1)\n both(&mut g, &mut g)\n 0 }",
    );
    let v = o.verdicts("both", RtKind::RelocationCheck);
    assert!(kept(&v[1]), "`l` may link into the storage locked as `y`");
}

#[test]
fn storage_that_owns_sync_objects_is_no_region() {
    let o = run("struct C([u64] xs)\nstruct S(*mut sync C child, [u64] own)\nstruct Keep(?&u64 l)\n\
         u0 stored(&mut Keep k) { mut xs := new [u64]\n xs.push(0)\n k.l = some(&xs[0])\n k.l = none }\n\
         u0 grow(&mut sync S s) { lock *s as mut d { d.own.push(1) } }\n\
         u8 main() { mut k := new Keep(none)\n stored(&mut *k)\n sync S g = S(new C(new [u64]), new [u64])\n \
         fn u0 (&mut sync S) h = grow\n h(&mut g)\n 0 }");
    assert!(o.hbc.diags.is_empty(), "{:?}", o.errors());
    assert!(!o.all_proven("grow", RtKind::RelocationCheck), "links to the `sync` object may be held anywhere");
}

#[test]
fn storage_written_through_inner_locks_is_no_region() {
    let o = todos(
        "u0 inner(&mut sync Todos db, [Todo] y) { lock *db as frame r { lock r.items as mut xs { xs = y } } }\n\
         u0 grow(&mut sync Todos db) { lock *db as mut d { d.items.push(Todo(2, new [u8])) } }\n\
         u8 main() { count_links()\n sync Todos g = Todos(new [Todo], 1)\n inner(&mut g, new [Todo])\n \
         fn u0 (&mut sync Todos) h = grow\n h(&mut g)\n 0 }",
    );
    assert!(!o.all_proven("grow", RtKind::RelocationCheck), "what inner locks store is not judged");
}

#[test]
fn a_value_taken_out_of_a_block_is_a_region_of_the_caller() {
    // returned, grown, stored again, and the storage is still a region; an out parameter works the same way
    let o = todos(
        "sync Todos G = Todos(new [Todo], 1)\n\
         [Todo] take() { lock G as mut d { replace(&mut d.items, new [Todo]) } }\n\
         u0 drain(&mut [Todo] out) { lock G as mut d { for t in replace(&mut d.items, new [Todo]) { out.push(t) } } }\n\
         u8 main() { count_links()\n mut x := take()\n x.push(Todo(1, new [u8]))\n lock G as mut d { d.items = x }\n \
         lock G as mut d { d.items.push(Todo(2, new [u8])) }\n mut out := new [Todo]\n drain(&mut out)\n \
         out.push(Todo(3, new [u8]))\n 0 }",
    );
    for f in ["take", "drain", "main"] {
        let checked = |k: &RtKind| matches!(k, RtKind::RelocationCheck | RtKind::LifetimeCheck);
        assert!(!o.remaining_ops(f).iter().any(checked), "{f}");
    }
}

#[test]
fn a_link_into_a_taken_value_is_followed_by_the_caller() {
    let o = todos(
        "sync Todos G = Todos(new [Todo], 1)\n\
         [Todo] take() { lock G as mut d { replace(&mut d.items, new [Todo]) } }\n\
         u8 main() { count_links()\n mut x := take()\n if x.len == 0 { return 1 }\n mut k := new Keep(none)\n \
         k.l = some(&x[0])\n x.push(Todo(1, new [u8]))\n 0 }",
    );
    assert!(!o.all_proven("main", RtKind::RelocationCheck), "`k` holds a link into the elements");
}

#[test]
fn the_callers_still_learn_what_a_function_stores_into_locked_storage() {
    // `put` stores `y` into the object `p` owns; `l` points into it when the object is destroyed
    let o = run(&format!(
        "{TODOS}u0 put(&mut sync Todos db, [Todo] y) {{ lock *db as mut d {{ d.items = y }} }}\n\
         u8 main() {{ count_links()\n mut *mut sync Todos p = new Todos(new [Todo], 1)\n {LINKED} put(&mut *p, y)\n \
         p = new Todos(new [Todo], 2)\n u64 seen = l.id\n 0 }}"
    ));
    assert!(o.errors().iter().any(|e| e.contains("`l` may still link into it")), "{:?}", o.errors());
}

#[test]
fn sync_storage_that_receives_the_result_of_a_call_is_not_judged() {
    // what the callee was given (and what links into it) is not followed into the result, linked or not
    let build = "Todos build([Todo] y) { Todos(y, 1) }\n";
    let results = [
        "sync Todos g = build(y)",
        "h := build\n sync Todos g = h(y)",
        "mut t := Todos(y, 1)\n sync Todos g = replace(&mut t, Todos(new [Todo], 1))",
    ];
    for creation in results {
        let o = todos(&format!(
            "{build}u0 work([Todo] y) {{ {creation}\n lock g as mut d {{ d.items.push(Todo(2, new [u8])) }} }}\n\
             u8 main() {{ count_links()\n {LINKED} work(y)\n u64 seen = l.id\n 0 }}"
        ));
        assert!(!o.all_proven("work", RtKind::RelocationCheck), "{creation}");
    }
    // moved from a local the result went to first, the value is followed
    assert!(kept(&push_after_creation("t := Todos(y, 1)\n sync Todos g = t", "g", true)));
    assert_eq!(push_after_creation("t := Todos(y, 1)\n sync Todos g = t", "g", false), Verdict::Proven);
}

/// `both` locks its two parameters with the `header` in one block (they may be the same storage), links into the
/// first and pushes onto the second.
fn locked_together(before: &str, header: &str) -> Out {
    todos(&format!(
        "u0 both(&mut sync Todos a, &mut sync Todos b) {{ {before}\n lock {header} {{\n \
         if x.items.len == 0 {{ return }}\n first := &x.items[0]\n y.items.push(Todo(2, new [u8]))\n \
         u64 seen = first.id }} }}\n\
         u8 main() {{ count_links()\n sync Todos g = Todos(new [Todo], 1)\n both(&mut g, &mut g)\n 0 }}"
    ))
}

#[test]
fn a_read_binding_shares_the_lock_value_of_a_write_binding_of_its_block() {
    let o = locked_together("", "*a as x, *b as mut y");
    assert!(!o.all_proven("both", RtKind::RelocationCheck), "`first` may link into the storage `y` locks");
    let o = locked_together("", "*b as mut y, *a as x");
    assert!(!o.all_proven("both", RtKind::RelocationCheck));
}

#[test]
fn a_block_is_one_acquisition() {
    // the earlier block on `*a` is another block: the bindings of the second one still share their lock value
    let o = locked_together("lock *a as mut x { x.next += 1 }", "*a as mut x, *b as mut y");
    assert!(!o.all_proven("both", RtKind::RelocationCheck));
    let earlier = "lock *b as mut y { y.next += 1 }\n lock *a as mut x { x.next += 1 }";
    let o = locked_together(earlier, "*a as mut x, *b as mut y");
    assert!(!o.all_proven("both", RtKind::RelocationCheck));
}

/// `main` swaps the lists of `G` and `H` in a block on `H` inside a block on `G`; `grow` pushes onto the storage of
/// `H` afterwards. With `linked`, a link of the outer block into the list of `G` lives over the inner block.
fn grow_after_nested_swap(linked: bool) -> Verdict {
    let (link, seen) = if linked { ("l := &a.items[0]", "u64 seen = l.id") } else { ("", "") };
    let o = todos(&format!(
        "{GLOBAL}\nsync Todos H = Todos(new [Todo], 1)\n\
         u0 grow() {{ lock H as mut b {{ b.items.push(Todo(9, new [u8])) }} }}\n\
         u8 main() {{ count_links()\n lock G as mut a {{ a.items.push(Todo(1, new [u8]))\n {link}\n \
         lock H as mut b {{ swap(&mut a.items, &mut b.items) }}\n grow()\n {seen} }}\n 0 }}"
    ));
    o.verdicts("grow", RtKind::RelocationCheck).last().expect("the push").clone()
}

#[test]
fn a_link_of_an_outer_block_into_storage_of_an_inner_one_takes_the_fact_away() {
    // `l` is labelled with the lock value of the outer block: nothing ends it with the inner one
    assert!(kept(&grow_after_nested_swap(true)));
    assert_eq!(grow_after_nested_swap(false), Verdict::Proven);
}

#[test]
fn storage_that_may_be_destroyed_in_its_block_is_no_region() {
    // `add` could overwrite the owner of the object `db` links to through `h`
    let o = todos(
        "struct Hold(*mut sync Todos p)\n\
         u0 add(&mut sync Todos db, &mut Hold h) { lock *db as mut d { d.items.push(Todo(d.next, new [u8])) } }\n\
         u8 main() { count_links()\n mut h := Hold(new Todos(new [Todo], 1))\n \
         fn u0 (&mut sync Todos, &mut Hold) f = add\n f(&mut *h.p, &mut h)\n 0 }",
    );
    assert!(!o.all_proven("add", RtKind::RelocationCheck));
}

/// The locked storage outlives the block, and so do the links stored in it: the object they point to keeps its lifetime
/// check, however deep in the storage the link lies.
#[test]
fn links_stored_in_locked_storage_outlive_the_block() {
    let decls = "struct K(i64 v)\nstruct A([&sync K] ls)\nstruct B(*mut A a)\nstruct N(&sync K l, ?*mut N next)\n\
                 enum E(L([&sync K] l), M)\nu0 put(&mut [&sync K] xs, &sync K l) { xs.push(l) }\n";
    let stores = [
        ("sync [&sync K] g = new [&sync K]", "v.push(&*z)"),
        ("sync [&sync K] g = new [&sync K]", "v = new [&*z]"),
        ("sync [&sync K] g = new [&sync K]", "discard replace(&mut v, new [&*z])"),
        ("sync [&sync K] g = new [&sync K]", "put(&mut v, &*z)"),
        ("sync A g = A(new [&sync K])", "v.ls.push(&*z)"),
        ("sync B g = B(new A(new [&sync K]))", "v.a.ls.push(&*z)"),
        ("sync ?*mut N g = none", "v = some(new N(&*z, none))"),
        ("sync E g = E::M", "v = E::L([&*z])"),
        ("sync [[&sync K]] g = new [[&sync K]]", "v.push(new [&*z])"),
    ];
    for (global, store) in stores {
        let main = format!("u8 main() {{ *mut sync K z = new K(3)\n lock g as mut v {{ {store} }}\n 0 }}");
        let o = run(&format!("{decls}{global}\n{main}"));
        assert!(o.errors().is_empty(), "{store}: {:?}", o.errors());
        assert!(!o.all_proven("main", RtKind::LifetimeCheck), "{store}");
    }
}
