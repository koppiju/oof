//! The targets of a `lock` block are different storage (`concurrency::distinct`): where the access check `A` is
//! inserted and which targets the analysis proves distinct.

use super::*;

const ACCOUNT: &str = "struct Account(i64 balance)\nsync Account bank = Account(100)\n";

/// The descriptions of the access checks of the function `f`.
fn checks(o: &Out, f: &str) -> Vec<String> {
    let d = o.def(f);
    let entries = o.hbc.table.entries.iter().filter(|e| e.info.id.item == d && e.info.id.kind == RtKind::AccessCheck);
    entries.map(|e| e.info.description.trim_start_matches("access check: ").to_string()).collect()
}

#[test]
fn links_of_the_callers_keep_the_check() {
    let o = run(&format!(
        "{ACCOUNT}u0 transfer(&mut sync Account from, &mut sync Account to) {{\n\
         lock *from as mut a, *to as mut b {{ a.balance -= 1\n b.balance += 1 }} }}\n\
         u8 main() {{ sync Account x = Account(1)\n sync Account y = Account(2)\n transfer(&mut x, &mut y)\n 0 }}"
    ));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert_eq!(checks(&o, "transfer"), ["locking `*from` and `*to` in one block"]);
    assert_eq!(o.reasons("transfer", RtKind::AccessCheck), [ReasonKind::Parameter]);
    assert!(o.remaining_ops("transfer").contains(&RtKind::AccessCheck));
}

#[test]
fn targets_known_to_differ_are_proven_or_unchecked() {
    let o = run(&format!(
        "{ACCOUNT}u0 mixed(&mut sync Account p) {{ sync Account mine = Account(0)\n\
         lock *p as mut a, mine as mut b {{ a.balance += b.balance }} }}\n\
         u8 main() {{ sync Account x = Account(1)\n sync Account y = Account(2)\n sync i64 n = 0\n\
         lock x as mut a, y as mut b, n as mut c {{ a.balance += b.balance + c }}\n\
         from := &mut x\n to := &mut y\n\
         lock *from as mut a, *to as mut b, bank as mut c {{ a.balance += b.balance + c.balance }}\n\
         mixed(&mut x)\n 0 }}"
    ));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    // variables named directly and storage of another type are not compared at all
    assert_eq!(
        checks(&o, "main"),
        ["locking `*from` and `*to`, `*from` and `bank`, `*to` and `bank` in one block"]
    );
    assert!(o.all_proven("main", RtKind::AccessCheck));
    // a local variable is no storage of the callers
    assert!(o.all_proven("mixed", RtKind::AccessCheck));
}

#[test]
fn objects_of_two_owners_differ_unless_a_later_target_changes_an_owner() {
    let o = run(&format!(
        "{ACCOUNT}&mut sync Account second(&mut *mut sync Account p, &mut *mut sync Account q) {{ swap(p, q)\n &mut **q }}\n\
         u0 apart(*mut sync Account p, *mut sync Account q) {{ lock *p as mut a, *q as mut b {{ a.balance += b.balance }} }}\n\
         u0 swapped(*mut sync Account p0, *mut sync Account q0) {{ mut p := p0\n mut q := q0\n\
         lock *p as mut a, *second(&mut p, &mut q) as mut b {{ a.balance += b.balance }} }}\n\
         u8 main() {{ apart(new Account(1), new Account(2))\n swapped(new Account(1), new Account(2))\n 0 }}"
    ));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("apart", RtKind::AccessCheck));
    assert!(o.remaining_ops("swapped").contains(&RtKind::AccessCheck));
}

#[test]
fn read_only_targets_may_share_their_storage() {
    let o = run(&format!(
        "{ACCOUNT}i64 both(&sync Account p, &sync Account q) {{ lock *p as a, *q as b {{ a.balance + b.balance }} }}\n\
         u8 main() {{ sync Account x = Account(1)\n i64 s = both(&x, &x)\n 0 }}"
    ));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(checks(&o, "both").is_empty());
}

#[test]
fn objects_of_different_owners_differ_and_links_into_the_heap_may_not() {
    let o = run(&format!(
        "{ACCOUNT}u0 linked(&mut sync Account p, &mut sync Account q) {{ lock *p as mut x, *q as mut y {{ x.balance += y.balance }} }}\n\
         u8 main() {{ *mut sync Account a = new Account(1)\n *mut sync Account b = new Account(2)\n\
         lock *a as mut x, *b as mut y {{ x.balance += y.balance }}\n linked(&mut *a, &mut *b)\n 0 }}"
    ));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    assert!(o.all_proven("main", RtKind::AccessCheck));
    assert!(!o.all_proven("linked", RtKind::AccessCheck));
}
