//! Lifetime checks (`L`): links into locals, linkable heap types, refutation.

use super::*;
use crate::utils::diag::Severity;

#[test]
fn local_link_is_uncounted() {
    let o = run("use std.io\nu8 main() { x := 5\n &i32 r = &x\n io::println(f\"{*r}\")\n 0 }");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    assert!(o.all_proven("main", RtKind::LinkCount));
    let body = &o.mir.bodies[&o.def("main")];
    assert_eq!(body.uncounted_roots.len(), 1);
}

#[test]
fn local_link_passed_to_reader_is_uncounted() {
    let o = run("@copy struct P(i32 x)\ni32 get(&P p) { p.x }\nu8 main() { p := P(1)\n &P r = &p\n y := get(r)\n 0 }");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    assert!(o.all_proven("main", RtKind::LinkCount));
}

#[test]
fn local_link_stored_in_heap_is_counted() {
    let o = run("@copy struct P(i32 x)\n@copy struct H(?&P p)\nu0 keep(&P p, &mut H h) { h.p = some(p) }\n\
         u8 main() { mut h := new H(none)\n { p := P(1)\n keep(&p, &mut *h) }\n 0 }");
    assert_eq!(o.reasons("main", RtKind::LifetimeCheck), vec![ReasonKind::StoredLink], "`h` outlives `p`");
    // the link is put behind a parameter: the caller follows it there, and both die together
    let o = run("@copy struct P(i32 x)\n@copy struct H(?&P p)\nu0 keep(&P p, &mut H h) { h.p = some(p) }\n\
         u8 main() { mut h := new H(none)\n p := P(1)\n keep(&p, &mut *h)\n 0 }");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

/// A link put into a heap object that a local of the same function owns is followed like a link variable: when the
/// object is gone, so is the link.
#[test]
fn local_link_stored_in_an_owned_object_is_followed() {
    let o = run("@copy struct P(i32 x)\n@copy struct H(&P p)\nu0 hold(&P p) { h := new H(p) }\n\
         u8 main() { p := P(1)\n hold(&p)\n 0 }");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    assert!(o.all_proven("hold", RtKind::LinkCount));
}

/// The frame storage of a partially moved local is checked at the end of its scope (`storage(_)` member): with a
/// link stored in a heap object the check stays, with a local link released by the same group it is proven.
#[test]
fn partially_moved_local_keeps_its_storage_check() {
    let o = run("@copy struct N(i32 v)\nstruct S(i32 a, *N b)\n@copy struct H(?&i32 r)\n\
         u0 keep(&mut H h) { s := S(1, new N(2))\n h.r = some(&s.a)\n x := s.b }\n\
         u8 main() { mut h := new H(none)\n keep(h)\n 0 }");
    assert!(o.reasons("keep", RtKind::LifetimeCheck).contains(&ReasonKind::StoredLink));
    assert!(!o.all_proven("keep", RtKind::LinkCount));
}

/// The local link ends before the move out of `s` (whose check, like the storage check, reads the header of `s`):
/// both checks are proven and `s` needs no header.
#[test]
fn partially_moved_local_with_local_link_is_proven() {
    let o = run("use std.io\n@copy struct N(i32 v)\nstruct S(i32 a, *N b)\n\
         u8 main() { s := S(1, new N(2))\n { r := &s.a\n io::println(f\"{*r}\") }\n x := s.b\n 0 }");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

/// The error that a `!!` in the scope handles is a value of the compiler, which a message about the end of the scope
/// does not name.
#[test]
fn handled_errors_are_not_named_as_destroyed() {
    let o = run("struct Failure([char] text)\n\
         impl Fmt for Failure { u0 .fmt(&mut Formatter out) { out.write(this.text[..]) } }\n\
         struct Db([char] path)\nstruct Holder(?&Db db)\n\
         Db open() !Failure { Db(\"a\".copy()) }\n\
         u8 main() {\n mut h := Holder(none)\n if true {\n db := open()!!\n h.db = some(&db)\n }\n\
         if some(db) = h.db { discard db.path.len }\n 0\n }");
    let [error] = o.hbc.diags.as_slice() else { panic!("one error: {:?}", o.hbc.diags) };
    assert!(error.msg.contains("destroying `db` at the end of the scope"), "{}", error.msg);
    let labels: Vec<&str> = error.labels.iter().map(|l| l.msg.as_str()).collect();
    let all = labels.join("\n");
    assert!(!all.contains("<error>") && !all.contains("temporary"), "{all}");
}

/// A link that ends at its last use (D124) holds nothing after it, even in a loop: storing a link to a variable of
/// the loop body is fine while the link is not used in the next iteration, and an error if it is.
#[test]
fn link_outliving_its_target_in_a_loop() {
    let o = run("use std.io\nu8 main() { mut ?&i32 r = none\n for i in 0..3 { x := i\n r = some(&x) }\n 0 }");
    assert!(o.hbc.diags.is_empty() && o.all_proven("main", RtKind::LifetimeCheck));
    let o = run("use std.io\nu8 main() { mut ?&i32 r = none\n for i in 0..3 {\n if some(v) = r { io::println(f\"{*v}\") }\n \
                 x := i\n r = some(&x) }\n 0 }");
    let errors: Vec<&str> = o.hbc.diags.iter().map(|d| d.msg.as_str()).collect();
    assert_eq!(errors, ["destroying `x` at the end of the scope, but `r` may still link into it and is used afterwards"]);
    assert!(o.reasons("main", RtKind::LifetimeCheck).contains(&ReasonKind::Loop));
}

#[test]
fn unlinked_heap_types_need_no_lifetime_check() {
    let o = run(&format!("{NODE}u8 main() {{ mut a := new Node(1, none)\n a = new Node(2, none)\n 0 }}"));
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

#[test]
fn heap_checks_without_counted_links_are_proven() {
    // `&*a` points into a `Node`, but `sum` destroys nothing while it holds the link: the link is uncounted, so no
    // count of a `Node` is ever incremented and destroying `a` (and its successor) needs no check
    let o = run(&format!(
        "{NODE}i32 sum(&Node n) {{ n.v }}\n\
         u8 main() {{ mut a := new Node(1, some(new Node(2, none)))\n discard sum(&*a)\n a.next = none\n 0 }}"
    ));
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

#[test]
fn links_to_buffer_handles_do_not_keep_relocation_checks() {
    // the copies of `out` are counted (`put` relocates the buffer while its parameter lives), but they point to
    // the handle `b`, a local, not into an element buffer; the only link into an element buffer (`&b` as a slice)
    // is uncounted. (Once the check is proven, nothing observes the copies' counts and they are erased too.)
    let o = run("u0 put(&mut [u8] out, u8 c) { out.push(c) }\n\
         u0 gen(&mut [u8] out) { put(out, 1u8)\n put(out, 2u8) }\n\
         usize count([]u8 s) { s.len }\n\
         u8 main() { mut b := new [u8]\n gen(&mut b)\n discard count(&b)\n 0 }");
    assert!(o.all_proven("put", RtKind::RelocationCheck));
}

#[test]
fn stored_links_keep_heap_checks() {
    // (the link is stored only on some paths: a link stored on every path makes the check fail always, D158)
    let o = run("struct N(i32 v, ?*N next, ?&N prev)\n\
         u0 f(u1 c) { mut a := new N(1, none, none)\n mut b := new N(2, none, none)\n if c { b.prev = some(&*a) }\n \
         a = new N(3, none, none) }\nu8 main() { f(true)\n 0 }");
    assert!(o.hbc.diags.is_empty(), "{:?}", o.hbc.diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
    assert!(o.reasons("f", RtKind::LifetimeCheck).contains(&ReasonKind::StoredLink));
}

/// Two objects that link to each other and die in one destruction group need no check: the links of the group are
/// released before its check.
#[test]
fn links_between_objects_of_one_group_need_no_check() {
    let o = run("struct N(i32 v, ?*N next, ?&N prev)\n\
         u8 main() { mut a := new N(1, none, none)\n mut b := new N(2, none, none)\n b.prev = some(&*a)\n 0 }");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

/// A `push` relocates the array only when it is full, which the analysis does not know: its relocation check is
/// never refuted, although a link definitely points into the elements. A link used after it on every path is an error
/// all the same (D236); the check stays in the table.
#[test]
fn relocation_under_a_definite_live_link_is_rejected_but_not_refuted() {
    let o = run("u8 main() { mut b := new [i32]\n b.push(1)\n &i32 r = &b[0]\n b.push(2)\n i32 x = *r\n 0 }");
    assert_eq!(
        o.errors(),
        vec!["`push` onto `b` may relocate its buffer, but `r` still links into its elements and is used afterwards"]
    );
    assert!(matches!(o.verdicts("main", RtKind::RelocationCheck)[1], Verdict::Residual(_)));
}

/// D236 rejects only links used after the `push` on every path: one used on some paths keeps the check, whose reason
/// says that the link is there on every path (no path join).
#[test]
fn relocation_under_a_definite_link_used_on_some_paths_stays() {
    let o = run("u8 main() { mut b := new [i32]\n b.push(1)\n &i32 r = &b[0]\n b.push(2)\n \
                 if b.len > 5 { i32 x = *r }\n 0 }");
    assert!(o.hbc.diags.is_empty(), "{:?}", o.errors());
    assert_eq!(o.reasons("main", RtKind::RelocationCheck), vec![ReasonKind::HeldLink]);
}

/// The link follows the array through the `push` (which returns only if its check passed), so in a loop that pushes
/// and then uses the link, every iteration is a definite violation.
#[test]
fn relocation_in_a_loop_under_a_live_link_is_rejected() {
    let o = run("u8 main() { mut b := new [i32]\n b.push(1)\n &i32 r = &b[0]\n mut i := 0\n \
                 while i < 3 { b.push(i)\n i = i + *r }\n 0 }");
    assert_eq!(o.errors().len(), 1, "{:?}", o.errors());
}

/// The check of a loop that moves the elements out of an array always reads the link count, so a link that is certainly
/// there makes it fail; one whose last use lies before the loop has ended, and the check is proven.
#[test]
fn consuming_loop_under_a_definite_live_link_is_refuted() {
    let program = |body: &str| {
        run(&format!(
            "struct Item(*mut i64 v)\nu8 main() {{ mut items := new [Item(new 1i64)]\n first := &mut items[0]\n {body}\n 0 }}"
        ))
    };
    let o = program("for item in items { first.v = new 7i64 }");
    assert_eq!(o.errors().len(), 1, "{:?}", o.errors());
    assert!(o.errors()[0].contains("the loop moves the elements out of `items`, but `first` still links into it"));
    let ended = program("first.v = new 7i64\n for item in items { discard item }");
    assert!(ended.errors().is_empty(), "{:?}", ended.errors());
    assert!(ended.all_proven("main", RtKind::RelocationCheck));
}

/// A link stored in an object is there until it is cleared, used later or not. The error is located at the array, and
/// its hint is about the loop: the array does not end there.
#[test]
fn consuming_loop_under_a_definite_stored_link_is_refuted() {
    let program = |clear: &str| {
        format!(
            "struct Item(*mut i64 v)\nstruct Holder(?&mut Item at)\n\
             u8 main() {{ mut items := new [Item(new 1i64)]\n h := new Holder(none)\n h.at = some(&mut items[0])\n \
             {clear}\n for item in items {{ discard item }}\n 0 }}"
        )
    };
    let src = program("");
    let o = run(&src);
    assert_eq!(o.errors().len(), 1, "{:?}", o.errors());
    let error = o.hbc.diags.iter().find(|d| d.severity == Severity::Error).unwrap();
    assert!(error.msg.contains("the loop moves the elements out of `items`, but the link stored in `h.at`"), "{}", error.msg);
    assert!(src[error.span.lo..].starts_with("items { discard item }"), "{:?}", error.span);
    let hint = "hint: clear `h.at` before the loop, or loop over `&items` or `&mut items`";
    assert!(error.notes.iter().any(|n| n.starts_with(hint)), "{:?}", error.notes);
    assert!(run(&program("h.at = none")).errors().is_empty());
}

/// D236 through calls: a callee that may `push` onto (or `pop` from) the array it is lent, on some path of its own,
/// relocates it like a `push` in the caller; the callee's check stays in the table.
#[test]
fn call_that_may_relocate_a_lent_array_under_a_live_link_is_rejected() {
    let main = "u8 main() { mut b := new [i32]\n b.push(1)\n &i32 r = &b[0]\n f(&mut b)\n i32 x = *r\n 0 }";
    let pushes = format!("u0 f(&mut [i32] a) {{ if a.len > 3 {{ a.push(2) }} }}\n{main}");
    let o = run(&pushes);
    assert_eq!(
        o.errors(),
        vec!["`f` may push onto `b` and relocate its buffer, but `r` still links into its elements and is used afterwards"]
    );
    assert!(matches!(o.verdicts("f", RtKind::RelocationCheck)[0], Verdict::Residual(_)));
    let pops = format!("u0 f(&mut [i32] a) {{ ?i32 x = a.pop() }}\n{main}");
    assert_eq!(
        run(&pops).errors(),
        vec!["`f` may pop an element from `b`, but `r` still links into its elements and is used afterwards"]
    );
}

/// A callee that only reads the array, or replaces its buffer before it pushes (the `push` grows another buffer than
/// the one the link points into), relocates nothing the caller's link points into.
#[test]
fn call_that_cannot_relocate_the_linked_buffer_is_accepted() {
    let main = "u8 main() { mut b := new [i32]\n b.push(1)\n &i32 r = &b[0]\n f(&mut b)\n i32 x = *r\n 0 }";
    for f in [
        "u0 f(&mut [i32] a) { i32 y = a[0] }",
        "u0 f(&mut [i32] a) { [i32] old = replace(a, new [i32])\n a.push(2) }",
        "u0 g(&mut [i32] a) { [i32] old = replace(a, new [i32]) }\nu0 f(&mut [i32] a) { g(a)\n a.push(2) }",
    ] {
        let o = run(&format!("{f}\n{main}"));
        assert!(o.errors().is_empty(), "{f}: {:?}", o.errors());
    }
}

#[test]
fn definite_violation_is_refuted() {
    let src = "@copy struct P(i32 x)\nu8 main() { mut ?*P p = some(new P(1))\n &P r = &*p?!\n p = none\n r.x as u8 }";
    let o = run(src);
    assert_eq!(o.hbc.diags.len(), 1);
    let d = &o.hbc.diags[0];
    assert!(d.msg.contains("always fails"), "{}", d.msg);
    assert_eq!(
        d.labels_by_line(src),
        vec![
            "4: overwriting `p` destroys the `P` it holds",
            "3: `r` links into `p` here",
            "5: the link in `r` is still used here",
        ]
    );
    assert!(d.hints()[0].starts_with("use the link stored in `r` only before this point"), "{:?}", d.hints());
}

#[test]
fn conditional_violation_is_not_refuted() {
    let o = run("@copy struct P(i32 x)\nu8 main() { mut ?*P p = some(new P(1))\n mut ?&P r = none\n \
         if true { r = some(&*p?!) }\n p = none\n 0 }");
    assert!(o.hbc.diags.is_empty());
}

#[test]
fn links_returned_by_fallible_calls_are_tracked() {
    // the result of a fallible call is a holder: moving its value out on success, and failing, end its links
    let o = run("@copy enum E( NO )\n&i32 pick(&i32 a, u1 ok) !E {\n if !ok { oof::NO }\n a\n}\n\
         u8 main() {\n x := 5\n &i32 r = pick(&x, true) catch { return 1 }\n &i32 s = pick(&x, false)!!\n 0\n}");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    assert!(o.all_proven("main", RtKind::LinkCount));
}

#[test]
fn lifetime_check_on_an_error_path_is_kept() {
    // throwing destroys `n` while the caller's holder links to it: the check of that exit stays
    let o = run("@copy enum E( FAIL )\n@copy struct Node(i32 v)\n@copy struct Holder(?&Node link)\n\
         u0 attach(&mut Holder h, u1 fail) !E {\n n := new Node(7)\n h.link = some(&*n)\n if fail { oof::FAIL }\n h.link = none\n}\n\
         u8 main() { 0 }");
    let v = o.verdicts("attach", RtKind::LifetimeCheck);
    assert_eq!(v.len(), 2, "one check on the normal exit, one on the error path: {v:?}");
    assert!(v.iter().all(|v| *v != Verdict::Proven), "{v:?}");
}

/// Regression (fuzzer finding 006): the callee registers a held view on the root its link parameter points into,
/// so the caller's local behind the link keeps its header, although the caller performs no operation on it. Its
/// count is exact, and no link into it is left when it is destroyed: that check is proven all the same (D160).
#[test]
fn local_linked_to_a_callee_using_its_metadata_keeps_its_header() {
    let o = run("use std.io\n@copy struct I(i32 v)\n@copy struct O(i32 id, I inner)\n\
         u0 touch(&mut I p) { lock *p as mut v { io::println(f\"{p.v}\") } }\n\
         @copy struct Q(i32 v)\ni32 read(&Q q) { q.v }\n\
         u8 main() { mut o := O(1, I(2))\n touch(&mut o.inner)\n q := Q(3)\n k := read(&q)\n 0 }");
    let main = &o.mir.bodies[&o.def("main")];
    let named = |l: &crate::datastructures::ir::mir::Local| main.local(*l).name.clone();
    let header_free: Vec<_> = main.uncounted_roots.iter().filter_map(named).collect();
    assert_eq!(header_free.len(), 1, "only `q` is header-free: {header_free:?}");
    let v = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(v.iter().all(|v| *v == Verdict::Proven), "{v:?}");
}

/// Regression (fuzzer findings 005, 011, 014): a growable array without element storage carries no count, so links
/// that may point into an empty array do not make its destruction fail definitely.
#[test]
fn links_into_possibly_empty_buffers_are_not_refuted() {
    let o = run("u8 main() { mut a := new [i32]\n []i32 s = &a\n discard a\n\
         mut b := new [i32]\n []mut i32 t = b[0..0]\n b = new [i32]\n (s.len + t.len) as u8 }");
    let errors: Vec<&String> = o.hbc.diags.iter().map(|d| &d.msg).collect();
    // the links are used afterwards (an error, D124), but the checks do not fail on every execution
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(errors.iter().all(|e| !e.contains("always fails")), "{errors:?}");
}

#[test]
fn links_proving_buffer_storage_are_refuted() {
    // the element link and the slice with a positive constant bound prove that the storage exists
    for (link, read) in [("&i32 r = &b[0]", "*r"), ("[]i32 r = b[0..1]", "r[0]")] {
        let o = run(&format!("u8 main() {{ mut b := new [i32]\n b.push(1)\n {link}\n discard b\n i32 v = {read}\n 0 }}"));
        assert_eq!(o.hbc.diags.len(), 1, "{link}");
        let d = &o.hbc.diags[0];
        assert!(d.msg.contains("destroying the value moved out of `b`"), "the variable is named: {}", d.msg);
        assert!(d.notes.iter().any(|n| n.contains("before `b` is destroyed")), "{:?}", d.notes);
    }
}

/// The link that a `for` loop holds has no name in the program: errors about it name the loop. The hint offers a copy of
/// the sequence only where its elements can be copied.
#[test]
fn errors_about_the_sequence_of_a_loop_name_the_loop() {
    let error = |src: &str| {
        let o = run(src);
        assert_eq!(o.hbc.diags.len(), 1, "{:?}", o.errors());
        (o.hbc.diags[0].msg.clone(), o.hbc.diags[0].hints()[0].to_string())
    };
    let boxed = "struct Box([i64; 3] numbers)\nu8 main() { mut box := new Box([5, 6, 7])\n mut n := 0i64\n \
                 for x in box.numbers { n = x\n box = new Box([1, 2, 3]) }\n 0 }";
    let (msg, hint) = error(boxed);
    assert!(msg.contains("but the loop over `box.numbers` "), "{msg}");
    assert_eq!(hint, "loop over a copy (`box.numbers.clone()`), or do this after the loop");
    let slice = "u8 main() { mut g := new [new [1i64, 2, 3]]\n mut n := 0i64\n \
                 for x in g[0][1..] { n = x\n g = new [new [9i64]] }\n 0 }";
    let (msg, hint) = error(slice);
    assert!(msg.contains("but the loop over `g[0][1..]` "), "{msg}");
    assert_eq!(hint, "loop over a copy (`g[0][1..].to_array()`), or do this after the loop");
    let owners = "struct Row([*mut i64] c)\nu8 main() { mut row := new Row(new [new 1i64])\n mut n := 0i64\n \
                  for x in &row.c { n = **x\n row = new Row(new [new 2i64]) }\n 0 }";
    let (msg, hint) = error(owners);
    assert!(msg.contains("but the loop over `row.c` "), "{msg}");
    assert_eq!(hint, "do this after the loop, or leave the loop with `break` right after it");
}

/// D124: a link used after the destruction of what it links to is an error that names the destruction, where the
/// link was created and where it is used, and offers `assume unlinked(..)` as the runtime alternative.
#[test]
fn a_link_used_after_its_target_is_destroyed_is_an_error() {
    let src = "@copy struct P(i32 x)\nu8 main() { mut p := new P(1)\n mut q := new P(2)\n mut &P r = &*q\n \
               if p.x > 0 { r = &*p }\n p = new P(3)\n r.x as u8 }";
    let o = run(src);
    assert_eq!(o.hbc.diags.len(), 1);
    let d = &o.hbc.diags[0];
    let expected = "overwriting `p` destroys the `P` it holds, but `r` may still link into it and is used afterwards";
    assert_eq!(d.msg, expected);
    assert_eq!(
        d.labels_by_line(src),
        vec![
            "6: overwriting `p` destroys the `P` it holds",
            "4: `r` gets its link here",
            "5: `r` gets its link here",
            "7: the link in `r` is still used here",
        ]
    );
    assert!(d.hints()[0].contains("`assume unlinked(p)` checks it at run time"), "{:?}", d.hints());
    // the assumption is the escape: the check stays at run time, as the check of the `assume`
    let o = run(&src.replace(" p = new P(3)", " assume unlinked(p)\n p = new P(3)"));
    assert!(o.hbc.diags.is_empty(), "{:?}", o.hbc.diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
}

/// D124: links that are not used after a destruction have ended: the check is proven, as Rust accepts such code.
#[test]
fn a_link_not_used_after_its_target_is_destroyed_has_ended() {
    let o = run("@copy struct P(i32 x)\nu8 main() { mut p := new P(1)\n &P r = &*p\n i32 v = r.x\n p = new P(3)\n 0 }");
    assert!(o.hbc.diags.is_empty() && o.all_proven("main", RtKind::LifetimeCheck));
}

/// D130: `unlinked(*n)` through a link parameter asks about the links other than `n`, which a caller may hold: the
/// test is not proven (it was, by the types of heap objects alone, although the target is a caller's variable).
#[test]
fn a_test_through_a_link_parameter_is_not_proven() {
    let o = run("@copy struct N(i32 v)\nu1 f(&N n) { unlinked(*n) }\n\
                 u8 main() { x := N(1)\n a := &x\n u1 b = f(&x)\n a.v as u8 }");
    assert_eq!(o.reasons("f", RtKind::LifetimeCheck), vec![ReasonKind::Parameter]);
}

/// D151: returning a link into the function's own frame is a compile error in every mode, naming the local, the
/// link creation and the return; a link that comes from a parameter may be returned.
#[test]
fn links_into_the_frame_cannot_be_returned() {
    let src = "struct Point(u32 x, u32 y)\n&Point max() {\n p := Point(23, 45)\n l := &p\n l\n}\n\
               &Point pass(&Point a) { a }\nu8 main() { &Point m = max()\n u32 x = m.x + pass(m).y\n 0 }";
    let o = run(src);
    let [d] = o.hbc.diags.as_slice() else { panic!("one error expected: {:?}", o.hbc.diags) };
    assert_eq!(d.msg, "`max` returns a link to the local variable `p`, which is destroyed when `max` returns");
    assert_eq!(d.labels_by_line(src), vec![
        "3: declared here, in the frame of the function",
        "4: the link to it is created here",
        "5: the link is returned here",
    ]);
    assert!(d.hints()[0].starts_with("return the value itself"), "{:?}", d.hints());
}

/// The list of D158: `push` stores a link to the head node into `this.tail`, but the head node is the value the
/// binding `head` moved out of `this.head`.
const MOVED_HEAD: &str = "struct Node(u32 v, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head, ?&mut Node tail, usize length)
impl List {
    u0 mut.push(u32 v) {
        this.head = some(new Node(v, none, none))
        if some(head) = this.head {
            this.tail = some(&mut *head)
        }
        this.length += 1
    }
    u0 mut.forget() { this.tail = none }
}
u8 main() { 0 }";

/// D158: destroying a value that a link stored in a field definitely points into fails always: an error with the
/// move, the store and the destruction as labels, and the fix that binds by link.
#[test]
fn stored_link_into_a_destroyed_binding_is_refuted() {
    let o = run(MOVED_HEAD);
    assert_eq!(o.hbc.diags.len(), 1, "{:?}", o.hbc.diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
    let d = &o.hbc.diags[0];
    let expected = "always fails: destroying `head` at the end of the scope, but the link stored in `this.tail`";
    assert!(d.msg.contains(expected), "{}", d.msg);
    assert_eq!(
        d.labels_by_line(MOVED_HEAD),
        vec![
            "8: destroying `head` at the end of the scope",
            "6: `head` takes the value out of `this.head` here (a move)",
            "7: `this.tail` links into `head` here",
        ]
    );
    assert_eq!(d.hints(), vec!["bind by link: `if some(head) = &mut this.head`"]);
    let fixed = d.fixed(MOVED_HEAD);
    assert!(fixed.contains("if some(head) = &mut this.head {"), "{fixed}");
    assert!(run(&fixed).hbc.diags.is_empty());
}

/// D158: only a link that is still stored on every path makes the check fail always; storing conditionally or
/// calling a function (which may change the field) keep the runtime check. A field that is cleared again on every
/// path holds no link when the node is destroyed: the object invariants prove that check (the node is new, and
/// the only link ever stored to it is gone) — also where a small function clears it, which they execute as a part
/// of the caller (the facts analysis does not assume the invariants behind that call: its return is no sync point).
#[test]
fn stored_links_that_may_be_gone_are_not_refuted() {
    let variants = [
        ("this.tail = some(&mut *head)\n", "this.tail = some(&mut *head)\n            this.tail = none\n", true),
        ("this.tail = some(&mut *head)\n", "if v > 0 { this.tail = some(&mut *head) }\n", false),
        ("this.tail = some(&mut *head)\n", "this.tail = some(&mut *head)\n            this.forget()\n", true),
    ];
    for (from, to, proven) in variants {
        // (the methods run: a function that is never called takes no part in the inference of the invariants)
        let main = "u8 main() {\n    mut l := List(none, none, 0)\n    l.push(1)\n    l.forget()\n    0\n}";
        let src = MOVED_HEAD.replace(from, to).replace("u8 main() { 0 }", main);
        let o = run(&src);
        assert!(o.hbc.diags.is_empty(), "{src}\n{:?}", o.hbc.diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
        assert_eq!(o.all_proven("push", RtKind::LifetimeCheck), proven, "{src}");
        let without = run_with(&src, super::super::Settings { object_invariants: false, ..super::per_analysis(HbcMode::Optimized) });
        assert!(!without.all_proven("push", RtKind::LifetimeCheck), "{src}");
    }
}

/// D158: a link stored in an object that the destroyed value owns is released with it (one destruction group), so
/// it does not make the check fail.
#[test]
fn stored_link_inside_the_destroyed_group_is_not_refuted() {
    let o = run("struct N(i32 v, ?*mut N next, ?&N prev)\n\
         u8 main() {\n mut a := new N(1, none, none)\n a.next = some(new N(2, none, none))\n\
         &mut N b = &mut *a.next?!\n b.prev = some(&*a)\n 0\n}");
    assert!(o.hbc.diags.is_empty(), "{:?}", o.hbc.diags.iter().map(|d| &d.msg).collect::<Vec<_>>());
}

/// A link converted to a raw pointer that is only compared does not escape (D163): `keep` gives the callers no
/// link to store, so overwriting and destroying `n` needs no check.
#[test]
fn compared_addresses_do_not_escape() {
    let o = run("use std.io\nstruct Node(u32 v)\nstruct Holder(?&Node link)\n\
         u0 keep(&mut Holder h, &Node n) {\n p := &*n as #Node\n if p == &*n as #Node { io::println(\"same\") }\n}\n\
         u8 main() {\n mut h := Holder(none)\n mut n := new Node(7)\n keep(&mut h, &*n)\n n = new Node(8)\n 0\n}");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

/// The other side of D163: a compared raw pointer that is also dereferenced can recreate the link, which `keep`
/// stores in `h`, so the check of the overwrite of `n` stays. (The one at the end of `main` is proven by the types
/// of its frame: `h` dies with `n`.)
#[test]
fn compared_addresses_that_are_dereferenced_escape() {
    let o = run("struct Node(u32 v)\nstruct Holder(?&Node link)\n\
         u0 keep(&mut Holder h, &Node n) {\n p := &*n as #Node\n if p == &*n as #Node { unsafe { h.link = some(&*p) } }\n}\n\
         u8 main() {\n mut h := Holder(none)\n mut n := new Node(7)\n keep(&mut h, &*n)\n n = new Node(8)\n 0\n}");
    let v = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| *v != Verdict::Proven), "{v:?}");
}

/// A link converted to a raw pointer for a `@noescape` foreign function does not escape, also through a second
/// conversion (`(&mut x as #mut i64) as #mut u8`): destroying `x` and `n` needs no check.
#[test]
fn addresses_passed_to_noescape_functions_do_not_escape() {
    let o = run("extern \"C\" {\n @noescape i64 fill(#mut u8 p, usize n)\n}\n\
         u0 read([]mut u8 buf) {\n discard unsafe fill(buf as #mut u8, buf.len)\n}\n\
         u8 main() {\n mut i64 x = 0\n discard unsafe fill((&mut x as #mut i64) as #mut u8, 8)\n\
         mut n := new [0u8; 4]\n read(n[..])\n n = new [0u8; 2]\n 0\n}");
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
}

/// The pointer that a `@noescape` foreign function returns may be made of its argument (`strchr`): the link to `x`
/// escapes if the program uses the result, not if it is dropped or only compared.
#[test]
fn addresses_that_noescape_functions_may_return_escape_with_the_result() {
    let proven = |result: &str| {
        let o = run(&format!(
            "extern \"C\" {{\n @noescape #mut u8 find(#mut u8 p, usize n)\n}}\n\
             u8 main() {{\n mut i64 x = 0\n r := unsafe find((&mut x as #mut i64) as #mut u8, 8)\n {result}\n 0\n}}"
        ));
        o.all_proven("main", RtKind::LifetimeCheck)
    };
    assert!(proven("discard r"));
    assert!(proven("discard r == 0usize as #mut u8"));
    assert!(!proven("mut u8 b = 0\n mut kept := &mut b\n kept = unsafe &mut *r\n discard *kept"));
}

/// A `@noescape` function may leave a pointer where another argument points (`strtol`), or pass it to a function of the
/// program that takes one (`qsort`): the link to `x` escapes. It promises to pass no address on as a number.
#[test]
fn addresses_that_noescape_functions_may_pass_on_escape() {
    let proven = |parameter: &str, argument: &str, callback: &str| {
        let o = run(&format!(
            "extern \"C\" {{\n @noescape u0 find(#mut u8 p, {parameter} out)\n @noescape u0 sort(#mut u8 p, usize f)\n}}\n\
             struct Callback(fn i32 ({callback}) f)\ni32 called({callback} _x) {{ 0 }}\n\
             u0 sorted() {{\n c := Callback(called)\n \
             unsafe sort(0usize as #mut u8, unsafe *(&c as #Callback as #usize))\n}}\n\
             u8 main() {{\n mut i64 x = 0\n mut out := {argument}\n \
             unsafe find((&mut x as #mut i64) as #mut u8, &mut out as {parameter})\n sorted()\n 0\n}}"
        ));
        o.all_proven("main", RtKind::LifetimeCheck)
    };
    assert!(proven("#mut u32", "0u32", "u32"));
    assert!(proven("#mut usize", "0usize", "u32"));
    assert!(!proven("#mut #mut u8", "0usize as #mut u8", "u32"));
    assert!(!proven("#mut u32", "0u32", "#u8"));
    // (it passes a pointer; that the function takes it as an integer is up to the program)
    assert!(!proven("#mut u32", "0u32", "usize"));
}

/// The declaration of a `@noescape` function tells where it may leave a pointer: in a place that its types show as one
/// of a pointer, at any depth, whatever memory it is in. Behind other arguments it promises to leave none, as an
/// opaque handle or a number. The same calls without `@noescape` let the address escape.
#[test]
fn a_noescape_function_may_leave_a_pointer_where_its_declaration_names_a_place() {
    let proven = |code: &str, attribute: &str| {
        let o = run(&format!(
            "extern \"C\" {{\n {attribute} u0 fill(#u8 p, #mut usize n)\n {attribute} u0 leave(#u8 p, #mut u8 at)\n \
             {attribute} u0 leave_typed(#u8 p, #mut #u8 at)\n {attribute} u0 leave_deep(#u8 p, #mut #mut #u8 at)\n \
             {attribute} u0 leave_slot(#u8 p, #Slot at)\n {attribute} u0 leave_out(#u8 p, #Out at)\n \
             {attribute} u0 start(#mut Head h)\n @noescape #mut #u8 slot()\n}}\n\
             struct Slot(#mut #u8 q)\nstruct Out(#mut u8 q)\nstruct Head(#mut Head next, i64 v)\n\
             u8 main() {{\n x := 1u8\n p := &x as #u8\n mut n := 0usize\n {code}\n 0\n}}"
        ));
        o.all_proven("main", RtKind::LifetimeCheck)
    };
    for code in [
        "unsafe fill(p, &mut n as #mut usize)",
        "unsafe fill(p, &mut n as #mut usize)\n discard unsafe *(n as #u8)",
        "unsafe leave(p, slot() as #mut u8)",
        "s := Out(unsafe slot() as #mut u8)\n unsafe leave_out(p, &s as #Out)",
        "unsafe leave_typed(p, 0usize as #mut #u8)",
    ] {
        assert!(proven(code, "@noescape") && !proven(code, ""), "{code}");
    }
    for code in [
        "mut e := 0usize as #u8\n unsafe leave_typed(p, &mut e as #mut #u8)",
        "unsafe leave_typed(p, slot())",
        "mut s := unsafe slot()\n unsafe leave_deep(p, &mut s as #mut #mut #u8)",
        "s := Slot(unsafe slot())\n unsafe leave_slot(p, &s as #Slot)",
        "mut h := Head(0usize as #mut Head, 1)\n unsafe start(&mut h as #mut Head)",
    ] {
        assert!(!proven(code, "@noescape"), "{code}");
    }
}

/// The library's own functions call no function of the program, whatever C code may call (`qsort`).
#[test]
fn library_functions_pass_no_address_to_callbacks() {
    let o = run(
        "use rt.sys\nextern \"C\" {\n u0 qsort(#mut u8 p, usize n, usize size, usize f)\n @noescape usize length(#char s)\n}\n\
         struct Compare(fn i32 (#u8, #u8) f)\ni32 compare(#u8 _a, #u8 _b) { 0 }\n\
         usize own() { x := '\\0'\n unsafe length(&x as #char) }\n\
         f64 library() { x := '\\0'\n unsafe sys::strtod(&x as #char, 0usize as #mut #char) }\n\
         u8 main() {\n c := Compare(compare)\n f := unsafe *(&c as #Compare as #usize)\n \
         unsafe qsort(0usize as #mut u8, 0, 1, f)\n own() as u8 + library() as u8\n}",
    );
    assert!(o.all_proven("library", RtKind::LifetimeCheck) && !o.all_proven("own", RtKind::LifetimeCheck));
}

/// Without `@noescape` the foreign function may keep the pointer, so the link to `x` escapes and its check stays.
#[test]
fn addresses_passed_to_other_foreign_functions_escape() {
    let o = run("extern \"C\" {\n i64 fill(#mut u8 p, usize n)\n}\n\
         u8 main() {\n mut i64 x = 0\n discard unsafe fill((&mut x as #mut i64) as #mut u8, 8)\n 0\n}");
    let v = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(!v.is_empty() && v.iter().all(|v| *v != Verdict::Proven), "{v:?}");
}

/// A program in which links to bytes are stored somewhere (`other`), with a function `same` of the given body that
/// receives slices of the array `n`, which `main` replaces afterwards: the check of that replacement is proven
/// only if `same` lets no link to the bytes escape.
fn compared(items: &str, body: &str) -> String {
    format!(
        "extern \"C\" {{\n @noescape i32 memcmp(#u8 a, #u8 b, usize n)\n}}\n\
         struct Holder(?&u8 link)\nu0 keep(&mut Holder h, &u8 b) {{ h.link = some(b) }}\n\
         u0 other() {{\n mut h := Holder(none)\n x := new [1u8; 2]\n keep(&mut h, &x[0])\n h.link = none\n}}\n{items}\n\
         u1 same([]u8 a, []u8 b) {{\n {body}\n}}\n\
         u8 main() {{\n other()\n mut n := new [0u8; 4]\n m := new [0u8; 4]\n discard same(n[..], m[..])\n \
         n = new [0u8; 2]\n 0\n}}"
    )
}

/// A pointer made from a link stays contained when it is copied into another pointer variable or travels through a
/// tuple of pointers before it reaches the `@noescape` function (`k, d := (a as #u8, b as #u8)`): the links `same`
/// is given do not escape, so replacing `n` needs no check.
#[test]
fn addresses_copied_or_paired_before_noescape_functions_do_not_escape() {
    let proven = |body: &str| run(&compared("", body)).all_proven("main", RtKind::LifetimeCheck);
    assert!(proven("k, d := (a as #u8, b as #u8)\n unsafe memcmp(k, d, a.len) == 0"));
    assert!(proven("k := a as #u8\n d := k\n unsafe memcmp(d, b as #u8, a.len) == 0"));
    assert!(proven("p := (a as #u8, b as #u8, a.len)\n unsafe memcmp(p.0, p.1, p.2) == 0"));
    assert!(proven("p := ((a as #u8, 7usize), b as #u8)\n q := p.0\n unsafe memcmp(q.0, p.1, a.len) == 0"));
}

/// The other side: a pointer of the pair that is also dereferenced, a pair that is linked or written in parts, and
/// a pair that is handed to another function all give access to the target again, so the links escape and the
/// check of `n` stays.
#[test]
fn paired_addresses_that_are_used_otherwise_escape() {
    let stays = |items: &str, body: &str| {
        let v = run(&compared(items, body)).verdicts("main", RtKind::LifetimeCheck);
        v.iter().any(|v| *v != Verdict::Proven)
    };
    assert!(stays("", "k, d := (a as #u8, b as #u8)\n unsafe { *k == *d }"));
    assert!(stays("", "k := a as #u8\n d := k\n discard unsafe memcmp(d, b as #u8, a.len)\n unsafe { *d == 0 }"));
    assert!(stays("", "mut p := (a as #u8, b as #u8)\n q := &mut p\n unsafe memcmp(q.0, q.1, a.len) == 0"));
    assert!(stays("", "mut p := (a as #u8, b as #u8)\n p.1 = a as #u8\n unsafe memcmp(p.0, p.1, a.len) == 0"));
    assert!(stays("#u8 first((#u8, #u8) p) { p.0 }", "p := (a as #u8, b as #u8)\n first(p) == p.1"));
}

/// A link converted to a raw pointer that only reaches integer-only `cix` intrinsics, also through a conversion to
/// another pointer type, does not escape either (D163): the atomic accesses in `bump` give the callers no link.
#[test]
fn addresses_passed_to_atomic_accesses_do_not_escape() {
    let o = run(
        "use cix.atomic\nuse cix.atomic::{Ordering}\nstruct Cell(u32 v)\n\
         u0 bump(&Cell c) {\n unsafe { discard atomic::fetch_add(&c.v as #u32 as #mut u32, 1, Ordering::SeqCst) }\n}\n\
         u8 main() {\n mut c := new Cell(7)\n bump(&*c)\n c = new Cell(8)\n 0\n}",
    );
    assert!(o.all_proven("main", RtKind::LifetimeCheck));
    // a pointer that is also dereferenced can recreate the link, which `bump` stores in `h`: the check of the
    // overwrite stays
    let o = run(
        "use cix.atomic\nuse cix.atomic::{Ordering}\nstruct Cell(u32 v)\nstruct Holder(?&u32 link)\n\
         u0 bump(&mut Holder h, &Cell c) {\n p := &c.v as #u32\n unsafe { discard atomic::load(p, Ordering::SeqCst)\n \
         h.link = some(&*p) }\n}\n\
         u8 main() {\n mut h := Holder(none)\n mut c := new Cell(7)\n bump(&mut h, &*c)\n c = new Cell(8)\n 0\n}",
    );
    let v = o.verdicts("main", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| *v != Verdict::Proven), "{v:?}");
}

#[test]
fn links_in_local_values_count_by_the_types_of_their_links() {
    // `c` holds a slice of characters: its count cannot be the count of an array of items, so the relocation of
    // `Shelf.items` (reached through a stored link, hence not in a tracked region) is not checked
    let o = run("@copy enum Cmd(Take([]char), Look)\nstruct Item(u32 w)\nstruct Shelf([*Item] items)\n\
                 struct Hand(&mut Shelf at)\n\
                 u0 put(&mut Hand h, *Item x) { h.at.items.push(x) }\n\
                 u8 main() {\n mut s := new Shelf(new [*Item])\n mut h := Hand(&mut *s)\n\
                 cmds := [Cmd::Take(\"lamp\"), Cmd::Look]\n\
                 for c in cmds { if Take(n) = c { put(&mut h, new Item(n.len as u32)) } }\n 0 }");
    assert!(o.all_proven("put", RtKind::RelocationCheck));
}

#[test]
fn a_link_passed_into_its_own_structure_keeps_the_region_closed() {
    // `leaf` is given the list and a link into it: the callee does not move owners between its parameters, so the
    // region of `it` stays closed in `walk` and its destruction in `run` needs no check
    let o = run(r#"
struct Env(i64 value, ?&Env parent)
struct Interp([*mut Env] frames)

impl Interp {
    &mut Env mut.frame(i64 value, ?&Env parent) {
        this.frames.push(new Env(value, parent))
        &mut *this.frames[this.frames.len - 1]
    }
    i64 mut.leaf(&Env env) { env.value }
    i64 mut.walk(i64 n, &Env env) {
        f := this.frame(n, some(env))
        this.leaf(f)
    }
}

i64 run(i64 n) {
    mut it := Interp(new [*mut Env])
    global := new Env(7, none)
    it.walk(n, &*global)
}

u8 main() {
    discard run(3)
    0
}
"#);
    assert!(o.all_proven("run", RtKind::LifetimeCheck));
}

/// D187: a lifetime check on an object removed from a structure that stays alive (popped from an array, replaced in
/// an element) that stays only because of stored links states an invariant of the data: it gets the reason
/// `Removal`. An overwrite of an optional that may not be `none` and the end of the whole structure do not. (The
/// popped unit is linked by the first one, the replaced first one by the second, the spare by the first.)
#[test]
fn removals_that_stored_links_may_reach_are_invariants() {
    let o = run("struct Unit(u32 id, ?&Unit target)\nstruct World([*mut Unit] units, ?*mut Unit spare)\n\
         u0 aim(&mut World w, usize i: i < w.units.len, usize j: j < w.units.len) {\n \
         t := &*w.units[j]\n w.units[i].target = some(t) }\n\
         u0 bury(&mut World w) { discard w.units.pop() }\n\
         u0 renew(&mut World w) { if w.units.len > 0 { w.units[0] = new Unit(3, none) } }\n\
         u0 refill(&mut World w) { w.spare = some(new Unit(2, none)) }\n\
         u0 point(&mut World w) { if some(s) = &mut w.spare { if w.units.len > 0 { w.units[0].target = some(&*s) } } }\n\
         u8 main() { mut w := World(new [new Unit(1, none), new Unit(2, none), new Unit(4, none)], none)\n \
         if w.units.len > 2 { aim(&mut w, 0, 2)\n aim(&mut w, 1, 0) }\n bury(&mut w)\n renew(&mut w)\n \
         refill(&mut w)\n point(&mut w)\n refill(&mut w)\n 0 }");
    assert!(o.reasons("bury", RtKind::LifetimeCheck).contains(&ReasonKind::Removal), "the popped unit");
    assert!(o.reasons("renew", RtKind::LifetimeCheck).contains(&ReasonKind::Removal), "the replaced unit");
    let refill = o.reasons("refill", RtKind::LifetimeCheck);
    assert!(refill.contains(&ReasonKind::MaybeSome) && !refill.contains(&ReasonKind::Removal), "{refill:?}");
    assert!(!o.reasons("main", RtKind::LifetimeCheck).contains(&ReasonKind::Removal), "the end of the structure");
}

/// A check that stays although nothing counts the links it reads any more — its analysis does not see that the
/// stored link was cleared, but the store and the clearing were fused away — is proven afterwards.
#[test]
fn checks_of_counts_nothing_takes_are_proven() {
    let src = |stored: &str| {
        format!(
            "struct N(i32 v)\nstruct Box(*mut N p)\nstruct Keep(?&N l)\n\
             u8 main() {{ mut x := Box(new N(1))\n mut k := new Keep(none)\n k.l = some(&*x.p)\n {stored}\n \
             x.p = new N(3)\n 0 }}"
        )
    };
    let all = crate::passes::hbc::Settings::from(HbcMode::Optimized);
    let cleared = src("k.l = none");
    assert!(!run(&cleared).all_proven("main", RtKind::LifetimeCheck), "the region analysis keeps the check");
    assert!(run_with(&cleared, all).all_proven("main", RtKind::LifetimeCheck), "no link count is taken any more");
    // a link that is still stored is counted: the check stays (and fails)
    let kept = src("i32 a = x.p.v");
    assert!(!run_with(&kept, all).all_proven("main", RtKind::LifetimeCheck));
}

/// A link holder tested with `else` holds no link on the failing path (`v := find(..) else return none`): the
/// values destroyed there need no check on its account.
#[test]
fn an_optional_link_that_failed_its_test_holds_no_link() {
    let src = |exit: &str| {
        format!(
            "?[]u8 find([][u8] table, u8 k) {{\n for &r in table {{ if r.len > 0 && r[0] == k {{ return r[..] }} }}\n none\n}}\n\
             [[u8]] rows() {{\n mut v := new [[u8]]\n v.push(new [1u8; 2])\n v\n}}\n\
             ?u8 first(u8 k) {{\n all := rows()\n {exit}\n}}\n\
             u8 main() {{\n discard first(1)\n 0\n}}"
        )
    };
    let o = run(&src("row := find(all[..], k) else return none\n some(row[0])"));
    assert!(o.all_proven("first", RtKind::LifetimeCheck), "{:?}", o.reasons("first", RtKind::LifetimeCheck));
}

/// The other side: on the path where the test succeeds the holder still links into the value, and a second holder
/// that was not tested keeps its link on both paths.
#[test]
fn an_optional_link_keeps_its_link_where_the_test_succeeded() {
    let src = |body: &str| {
        format!(
            "struct Node(u32 v)\n@copy struct Keep(?&Node l)\n\
             ?&Node pick(&Node n, u1 c) {{ if c {{ some(n) }} else {{ none }} }}\n\
             u32 f(u1 c) {{\n mut n := new Node(1)\n {body}\n}}\n\
             u8 main() {{\n discard f(true)\n 0\n}}"
        )
    };
    // the link is alive after `n` is replaced on the path of the successful test
    let held = "r := pick(&*n, c)\n if some(l) = r { n = new Node(2)\n return l.v }\n 0";
    let v = run(&src(held)).verdicts("f", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| *v != Verdict::Proven), "{v:?}");
    // an untested copy of the optional holds the link on the failing path of the test of the other one
    let copied = "r := pick(&*n, c)\n q := pick(&*n, true)\n if some(l) = r { return l.v }\n n = new Node(2)\n \
                  if some(l) = q { l.v } else { 0 }";
    let v = run(&src(copied)).verdicts("f", RtKind::LifetimeCheck);
    assert!(v.iter().any(|v| *v != Verdict::Proven), "{v:?}");
}

/// A link to a local that escapes only later (`keep(&x)` after the early return) cannot exist where the local is
/// destroyed on a path that never reaches the escape.
#[test]
fn an_escape_counts_only_at_the_checks_it_may_precede() {
    let src = |body: &str| {
        format!(
            "@copy struct Cell(u32 v)\nstruct Holder(?&Cell link)\n\
             u0 keep(&mut Holder h, &Cell c) {{ h.link = some(c) }}\n\
             u32 f(&mut Holder h, u1 early) {{\n {body}\n}}\n\
             u8 main() {{\n mut h := Holder(none)\n discard f(&mut h, false)\n h.link = none\n 0\n}}"
        )
    };
    let stays = |body: &str| {
        let o = run(&src(body));
        o.verdicts("f", RtKind::LifetimeCheck).iter().filter(|v| **v != Verdict::Proven).count()
    };
    // the destruction of `x` at the early return is proven, the one after the escape stays
    assert_eq!(stays("x := Cell(1)\n if early { return 0 }\n keep(h, &x)\n x.v"), 1);
    // an escape before the branch reaches both destructions
    assert_eq!(stays("x := Cell(1)\n keep(h, &x)\n if early { return 0 }\n x.v"), 2);
    // an escape in a loop reaches the destruction in a later iteration
    let looped = "x := Cell(1)\n mut i := 0u32\n while i < 2 {\n if early && i == 1 { return 0 }\n keep(h, &x)\n i += 1\n }\n x.v";
    assert_eq!(stays(looped), 2);
}

/// The destructor of `Outer` leaves a link to its slot in the object it owns, whose destructor moves the linked item of
/// the pool into the slot: the check of the destruction stays. If the outer destructor leaves no link, nothing reaches
/// the slot, and the check is proven.
#[test]
fn a_destruction_is_judged_with_what_its_destructors_leave_to_each_other() {
    let proven = |outer: &str, inner: &str| {
        let o = run(&format!(
            "struct Item(i64 id)\nstruct Slot(?*mut Item at)\nstruct Pool(?*mut Item spare, ?&Item shown)\n\
             struct Inner(?&mut Slot to, &mut Pool pool)\n\
             impl Inner {{ @implicit pub u0 drop(Self self) {{ if some(s) = self.to {{ {inner} }} }} }}\n\
             struct Outer(*mut Slot slot, *mut Inner inner)\n\
             impl Outer {{ @implicit pub u0 drop(Self self) {{ {outer} }} }}\n\
             u0 consume(*mut Outer outer) {{ discard outer }}\n\
             u8 main() {{\n pool := new Pool(some(new Item(7)), none)\n\
             if some(item) = &pool.spare {{ pool.shown = some(item) }}\n\
             consume(new Outer(new Slot(none), new Inner(none, &mut *pool)))\n pool.shown = none\n 0\n}}"
        ));
        o.all_proven("consume", RtKind::LifetimeCheck)
    };
    let (lodge, refill) = ("self.inner.to = some(&mut *self.slot)", "s.at = replace(&mut self.pool.spare, none)");
    assert!(!proven(lodge, refill));
    assert!(proven("self.inner.to = none", refill));
}
