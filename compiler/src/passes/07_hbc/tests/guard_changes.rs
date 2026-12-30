//! Guards that may change the matched value: the check `N` behind a guard is proven where nothing in the guard can
//! change the value, and stays with its reason where something may.

use super::*;

fn program(f: &str) -> String {
    format!(
        "struct Item(i64 id)\nstruct Holder(?*Item item, i64 count)\n\
         u1 count(&mut Holder h) {{ h.count += 1\n h.count > 1 }}\n\
         u1 empty(&mut Holder h) {{ h.item = none\n true }}\n\
         i64 taken(*Item item) {{ item.id }}\n{f}\nu8 main() {{ 0 }}"
    )
}

/// A call that writes only another field keeps the value: the repeated tests are proven and leave no check.
#[test]
fn a_guard_that_changes_something_else_is_proven() {
    let o = run(&program(
        "i64 f(&mut Holder h) { match h.item { some(i) if count(h) && i.id > 1 => taken(i), some(i) if count(h) => \
         taken(i), _ => 0 } }",
    ));
    let verdicts = o.verdicts("f", RtKind::Unreachable);
    // (before `i.id` is read, and after each of the two guards)
    assert_eq!(verdicts.len(), 3, "{verdicts:?}");
    assert!(o.all_proven("f", RtKind::Unreachable), "{verdicts:?}");
    assert!(!o.remaining_ops("f").contains(&RtKind::Unreachable));
}

/// A call that may write the matched value leaves the checks: after the guard, and where no arm matches.
#[test]
fn a_guard_that_may_change_the_value_is_checked() {
    let o = run(&program(
        "i64 f(&mut Holder h) { match h.item { none => 0, some(i) if empty(h) => taken(i), some(i) => taken(i) } }",
    ));
    let reasons = o.reasons("f", RtKind::Unreachable);
    assert_eq!(reasons, vec![ReasonKind::GuardMayChange; 2]);
}

/// A guard on a value in a variable that no link leads to leaves no check, whatever it calls.
#[test]
fn a_guard_on_an_unlinked_variable_is_proven() {
    let o = run(&program(
        "i64 f(?*Item o, &mut Holder h) { match o { some(i) if empty(h) => taken(i), _ => 0 } }",
    ));
    assert!(o.all_proven("f", RtKind::Unreachable));
    assert!(!o.remaining_ops("f").contains(&RtKind::Unreachable));
}

/// Asserts that no check of the guards of `f` is left at run time. `items`: the types and functions that it uses.
fn assert_no_guard_check(items: &str, f: &str) {
    let o = run(&program(&format!("{items}\n{f}")));
    let reasons = o.reasons("f", RtKind::Unreachable);
    assert!(!o.remaining_ops("f").contains(&RtKind::Unreachable), "{f}: {reasons:?}");
}

/// Writes to other storage than the matched value keep it: another field of the same struct, directly and in a called
/// function, also one of the same type; another list; a number in an object elsewhere; what a destructor does that
/// writes nothing.
#[test]
fn a_write_elsewhere_is_no_change() {
    let two = "struct Two(?*Item item, ?*Item other, [?*Item] list, i64 n)\n\
               u1 clear_other(&mut Two t) { t.other = none\n true }\n\
               u1 note(&mut [i64] log) { log.push(1)\n log.len > 3 }\n\
               struct Loud(i64 id)\nimpl Loud { @implicit pub u0 drop(Self self) { _n := self.id + 1 } }\n\
               u1 positive(i64 x) { x > 0 }";
    let arms = |guard: &str| format!("{{ some(i) if {guard} => taken(i), some(i) => taken(i), none => 0 }}");
    let matched = |value: &str, guard: &str| format!("i64 f(&mut Two t) {{ match t.{value} {} }}", arms(guard));
    for guard in ["{ t.n = 1\n true }", "{ t.other = none\n true }", "clear_other(t)", "Loud(7).id == 7"] {
        assert_no_guard_check(two, &matched("item", guard));
    }
    assert_no_guard_check(two, &matched("list[0]", "{ t.n = 1\n true }"));
    let local = "mut [i64] log = []\n mut [?*Item] v = [some(new Item(1))]";
    assert_no_guard_check(two, &format!("i64 f() {{ {local}\n match v[0] {} }}", arms("note(&mut log)")));
    let through_pointer = format!("i64 f(&mut Two t, fn u1 (i64) test) {{ match t.item {} }}", arms("test(3)"));
    assert_no_guard_check(two, &format!("{through_pointer}\ni64 g(&mut Two t) {{ f(t, positive) }}"));
}

/// Whatever may write the matched value, or a pointer on the way to it, leaves the check: `pop` and `push`,
/// `replace`, a called function that calls itself, a destructor. (An assignment is a compile error.)
#[test]
fn a_write_on_the_way_to_the_value_is_checked() {
    let items = "struct Box([?*Item] list, usize at)\n\
                 u1 again(&mut Box b, i64 n) { if n > 0 { return again(b, n - 1) }\n b.list = []\n true }\n\
                 struct Clear(&mut Box b)\n\
                 impl Clear { @implicit pub u0 drop(Self self) { self.b.list = [] } u1 .yes() { true } }\n\
                 struct Outer(Box b)";
    for guard in [
        "{ _o := b.list.pop()\n b.list.push(none)\n true }",
        "{ b.at = 1\n true }",
        "{ _o := replace(&mut b.list, [])\n true }",
        "again(b, 3)",
        "Clear(b).yes()",
    ] {
        let f = format!("i64 f(&mut Box b) {{ match b.list[b.at] {{ some(i) if {guard} => taken(i), _ => 0 }} }}");
        let o = run(&program(&format!("{items}\n{f}")));
        // (an index is read once, before the first test)
        let checked = !guard.contains("b.at");
        assert_eq!(o.remaining_ops("f").contains(&RtKind::Unreachable), checked, "{guard}");
    }
}

/// The guard of a `_`, which tests nothing, is judged by what the other arms test, also if the matched value is a link
/// in a temporary.
#[test]
fn a_guard_without_a_pattern_is_judged_by_the_other_arms() {
    let items = "enum E(A, B)\nstruct S(E e, i64 n)\n&E pick(&S s) { &s.e }\n\
                 u1 change(&mut S s) { s.e = E::B\n false }\nu1 note(&mut S s) { s.n += 1\n s.n > 3 }";
    let f = |guard: &str| {
        format!("i64 f(&mut S s) {{ match pick(s) {{ E::B => 1, _ if {guard}(s) => 0, E::A => 2 }} }}")
    };
    let changed = run(&program(&format!("{items}\n{}", f("change"))));
    assert_eq!(changed.reasons("f", RtKind::Unreachable), vec![ReasonKind::GuardMayChange]);
    assert_no_guard_check(items, &f("note"));
}
