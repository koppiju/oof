//! Access checks (`A`) and held-view registration (`a`).

use super::*;

#[test]
fn access_checks_and_views_without_conflicts_are_erased() {
    let o = run("copy struct A(i32 t)\nu8 main() { mut a := new A(0)\n lock *a as mut v { v.t += 1 }\n 0 }");
    assert!(o.verdicts("main", RtKind::AccessCheck).iter().all(|v| *v == Verdict::Proven));
    assert!(o.all_proven("main", RtKind::ViewRegistration));
}

#[test]
fn access_checks_with_locks_stay() {
    let o = run("copy struct A(i32 t)\nu0 add(&mut A a) { a.t += 1 }\n\
         u8 main() { mut a := new A(0)\n lock *a as mut v { add(a) }\n 0 }");
    assert!(!o.reasons("add", RtKind::AccessCheck).is_empty());
    assert!(o.verdicts("main", RtKind::ViewRegistration).iter().all(|v| *v != Verdict::Proven));
}

#[test]
fn functions_run_under_the_views_of_their_callers() {
    let src = "copy struct A(i64 t)\nu0 add(&mut A a) { a.t += 1 }\nu0 twice(&mut A a) { add(a)\n add(a) }\n";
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
