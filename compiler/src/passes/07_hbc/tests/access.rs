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
