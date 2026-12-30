//! Check subsumption: access checks (`A`) proven by an earlier access check of the same root.

use super::*;

/// A type whose accesses through a parameter are checked: a caller holds a view of one while it passes another.
const ACC: &str = "@copy struct A(i64 t, i64 u)\n";

/// `main` calling `f` under a view of another object of type `A`, so that the accesses of `f` stay checked.
fn caller(call: &str) -> String {
    format!("u8 main() {{ mut x := new A(0, 0)\n mut y := new A(0, 0)\n lock *x as mut v {{ {call} }}\n 0 }}")
}

impl Out {
    /// The access checks of `f` erased by subsumption, as (check, subsuming check) ordinals.
    fn subsumed(&self, f: &str) -> Vec<(u32, u32)> {
        let d = self.def(f);
        let subsumed = self.hbc.table.subsumed.iter().filter(|(id, _)| id.item == d);
        let mut out: Vec<(u32, u32)> = subsumed.map(|(id, by)| (id.ordinal, by.ordinal)).collect();
        out.sort();
        out
    }
}

#[test]
fn a_write_check_subsumes_the_later_checks_of_its_root() {
    let f = "u0 f(&mut A a) { a.t += 1\n a.u += a.t\n a.t = a.u }\n";
    let o = run(&format!("{ACC}{f}{}", caller("f(&mut *y)")));
    let v = o.verdicts("f", RtKind::AccessCheck);
    // A0001 reads `a.t`, A0002 writes it: the first read is not implied by anything before it, the write not by a read
    assert!(matches!(v[0], Verdict::Residual(_)) && matches!(v[1], Verdict::Residual(_)), "{v:?}");
    assert!(v[2..].iter().all(|v| *v == Verdict::Proven), "{v:?}");
    let subsumed = o.subsumed("f");
    assert_eq!(subsumed.len(), v.len() - 2, "{subsumed:?}");
    // reads are subsumed by the read A0001, writes by the write A0002 (other fields of the same object too)
    for (check, by) in subsumed {
        assert!(by < 2 && check >= 2, "A{check} by A{by}");
    }
}

#[test]
fn a_read_check_does_not_subsume_a_write() {
    let f = "u0 f(&mut A a) { i64 r = a.t\n a.t = r }\n";
    let o = run(&format!("{ACC}{f}{}", caller("f(&mut *y)")));
    assert!(o.verdicts("f", RtKind::AccessCheck).iter().all(|v| matches!(v, Verdict::Residual(_))));
    assert!(o.subsumed("f").is_empty());
}

/// Each instruction between two identical access checks after which the second one is checked again.
#[test]
fn invalidators_end_subsumption() {
    let cases = [
        // a view registration (`a`)
        ("u0 f(&mut A a, &mut A b) { a.t = 1\n lock *b as mut w { w.u = 0 }\n a.t = 2 }\n", "f(&mut *y, &mut *y)"),
        // a call
        ("u0 g() {}\nu0 f(&mut A a, &mut A b) { a.t = 1\n g()\n a.t = 2 }\n", "f(&mut *y, &mut *y)"),
        // a store through a link that may redirect the link the access goes through
        (
            "u0 f(&mut A a, &mut A b) { mut &mut A p = a\n pp := &mut p\n p.t = 1\n *pp = b\n p.t = 2 }\n",
            "f(&mut *y, &mut *y)",
        ),
        // an assignment to the link variable the access goes through
        ("u0 f(&mut A a, &mut A b) { mut &mut A p = a\n p.t = 1\n p = b\n p.t = 2 }\n", "f(&mut *y, &mut *y)"),
    ];
    for (f, call) in cases {
        let o = run(&format!("{ACC}{f}{}", caller(call)));
        let v = o.verdicts("f", RtKind::AccessCheck);
        assert!(v.iter().filter(|v| matches!(v, Verdict::Residual(_))).count() >= 2, "{f}: {v:?}");
        assert!(o.subsumed("f").is_empty(), "{f}: {:?}", o.subsumed("f"));
    }
}

/// A store of a value without links, owners or arrays through a link cannot redirect a link: the access after it
/// is subsumed. (The store has a check of its own: `n` may point to a field of an `A`.)
#[test]
fn a_store_of_plain_data_through_a_link_keeps_subsumption() {
    let f = "u0 f(&mut A a, &mut i64 n) { a.t = 1\n *n = 5\n a.t = 2 }\n";
    let o = run(&format!("{ACC}{f}{}", caller("mut i64 k = 0\n f(&mut *y, &mut k)")));
    assert_eq!(o.subsumed("f"), [(2, 0)]);
}

/// The loop may run zero times: a check in its body does not subsume the check after it, and the check in the body
/// is not subsumed by itself (no hoisting out of the loop).
#[test]
fn checks_in_a_loop_body_do_not_subsume_checks_after_the_loop() {
    let f = "u0 f(&mut A a, i64 n) { for i in 0..n { a.t = i }\n a.t = 7 }\n";
    let o = run(&format!("{ACC}{f}{}", caller("f(&mut *y, 3)")));
    assert!(o.subsumed("f").is_empty(), "{:?}", o.subsumed("f"));
    assert!(o.verdicts("f", RtKind::AccessCheck).iter().all(|v| matches!(v, Verdict::Residual(_))));
}

/// Only a check on every path subsumes: a check in one branch does not prove the check after the branches.
#[test]
fn a_check_on_one_path_does_not_subsume() {
    let f = "u0 f(&mut A a, i64 n) { if n > 0 { a.t = n }\n a.t = 7 }\n";
    let o = run(&format!("{ACC}{f}{}", caller("f(&mut *y, 3)")));
    assert!(o.subsumed("f").is_empty(), "{:?}", o.subsumed("f"));
    // a check before the branch dominates both the branch and the join
    let f = "u0 f(&mut A a, i64 n) { a.t = 0\n if n > 0 { a.t = n }\n a.t = 7 }\n";
    let o = run(&format!("{ACC}{f}{}", caller("f(&mut *y, 3)")));
    assert_eq!(o.subsumed("f"), [(1, 0), (2, 0)]);
}

/// Full instrumentation keeps every check.
#[test]
fn full_instrumentation_subsumes_nothing() {
    let f = "u0 f(&mut A a) { a.t = 1\n a.t = 2 }\n";
    let o = run_in_mode(&format!("{ACC}{f}{}", caller("f(&mut *y)")), HbcMode::Full);
    assert!(o.hbc.table.subsumed.is_empty());
}

/// `a[i] = a[i] + 1` reads the index and the length into new temporaries for each access: the first check
/// subsumes the others (value numbering: copies of one local, lengths of one sequence).
#[test]
fn a_bounds_check_subsumes_checks_of_the_same_index_and_length() {
    let o = run("u0 bump([]mut i64 a, usize i) { a[i] = a[i] + 1\n a[i] += a[i] }\nu8 main() { 0 }");
    let v = o.verdicts("bump", RtKind::BoundsCheck);
    assert_eq!(v.iter().filter(|v| matches!(v, Verdict::Residual(_))).count(), 1, "{v:?}");
    let subsumed = o.subsumed("bump");
    assert_eq!(subsumed.len(), 3, "{subsumed:?}");
    assert!(subsumed.iter().all(|(_, by)| *by == subsumed[0].1));
}

/// Each instruction between two bounds checks of the same index and array after which the second one is checked
/// again: a change of the length, of the index, a call, a new slice in the variable, and a loop that may run zero
/// times.
#[test]
fn bounds_invalidators_end_subsumption() {
    let cases = [
        "u0 f(&mut [i64] v, usize i) { v[i] = 1\n discard v.pop()\n v[i] = 2 }",
        "u0 f([]mut i64 a, usize j) { mut i := j\n a[i] = 1\n i = i + 1\n a[i] = 2 }",
        "u0 g(&mut [i64] v) { discard v.pop() }\nu0 f(&mut [i64] v, usize i) { v[i] = 1\n g(v)\n v[i] = 2 }",
        "u0 f([]mut i64 a, []mut i64 b, usize i) { mut s := a\n s[i] = 1\n s = b\n s[i] = 2 }",
        "u0 f([]mut i64 a, usize i, usize n) { for j in 0..n { a[i] = j as i64 }\n a[i] = 1 }",
    ];
    for f in cases {
        let o = run(&format!("{f}\nu8 main() {{ 0 }}"));
        let v = o.verdicts("f", RtKind::BoundsCheck);
        assert!(v.iter().all(|v| matches!(v, Verdict::Residual(_))), "{f}: {v:?}");
        assert!(o.subsumed("f").is_empty(), "{f}: {:?}", o.subsumed("f"));
    }
}

/// A check before a loop dominates the checks in its body and after it.
#[test]
fn a_bounds_check_before_a_loop_subsumes_the_checks_in_it() {
    let o = run("u0 f([]mut i64 a, usize i, usize n) { a[i] = 0\n for j in 0..n { a[i] = j as i64 }\n a[i] = 1 }\n\
                 u8 main() { 0 }");
    assert_eq!(o.subsumed("f"), [(1, 0), (2, 0)]);
}

/// A move out of a place changes nothing a root resolves to: the check of an optional's value moved out subsumes the
/// check of setting it to `none`. (The write of an assignment whose old value is destroyed without a destructor right
/// before it gets no check of its own in the first place, see `lower/access.rs`, so `f` has nothing to subsume.)
#[test]
fn the_check_of_a_move_out_subsumes_the_write_that_ends_it() {
    let items = "struct C(*mut i64 p)\nu0 f(&mut C c) { c.p = new 2 }\n\
                 u0 g(&mut ?C o) { if some(q) = &*o { { ?C t = *o } } }\n";
    let main = "u8 main() { mut x := new C(new 0)\n mut y := new C(new 1)\n mut ?C a = some(C(new 3))\n \
                lock *x as mut v { f(&mut *y) }\n g(&mut a)\n 0 }";
    let o = run(&format!("{items}{main}"));
    assert!(o.subsumed("f").is_empty(), "{:?}", o.subsumed("f"));
    assert_eq!(o.subsumed("g"), [(2, 1)]);
}
