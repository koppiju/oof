//! Access checks (`A`) and held-view registration (`a`).

use super::*;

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

#[test]
fn a_local_lent_to_a_running_context_stays_checked() {
    let o = run("u8 main() { mut i64 n = 1\n mut i64 m = 2\n p := context { n + 1 }\n \
                 q := context { &i64 l = &m\n *l }\n \
                 i64 a = Promise::join(q)\n m += 1\n i64 b = Promise::join(p)\n 0 }");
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
