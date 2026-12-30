//! Emptiness obligations (D100) of growable arrays of linear elements: an array not proven empty at its destruction
//! is a compile error, in both modes.

use super::*;
use crate::datastructures::ir::mir::StatementKind;

const SPAWN: &str = "mut ps := new [Future[i32]]\n for i in 0..3 { ps.push(thread::spawn { 1 }) }\n";

/// The messages of the unmet obligations of `src` (in optimized and in full mode, which must agree).
fn unmet(src: &str) -> Vec<String> {
    let optimized: Vec<String> = run(src).hbc.diags.iter().map(|d| d.msg.clone()).collect();
    let full: Vec<String> = run_in_mode(src, HbcMode::Full).hbc.diags.iter().map(|d| d.msg.clone()).collect();
    assert_eq!(optimized, full, "obligations do not depend on the mode");
    optimized
}

const UNKNOWN: &str = "`ps` holds linear elements and may not be empty when it is destroyed";

#[test]
fn a_new_array_is_empty() {
    assert!(unmet("u8 main() { ps := new [Future[i32]]\n 0 }").is_empty());
}

#[test]
fn an_array_is_empty_after_popping_until_none() {
    assert!(unmet(&format!("u8 main() {{ {SPAWN} while some(p) = ps.pop() {{ i32 r = p->join() }}\n 0 }}")).is_empty());
}

#[test]
fn an_array_is_empty_after_a_consuming_loop() {
    assert!(unmet(&format!("u8 main() {{ {SPAWN} for p in ps {{ i32 r = p->join() }}\n 0 }}")).is_empty());
}

#[test]
fn an_array_is_empty_after_a_loop_while_the_length_is_not_zero() {
    let pop = "if some(p) = ps.pop() { i32 r = p->join() }";
    for cond in ["ps.len > 0", "0 < ps.len", "ps.len != 0"] {
        assert!(unmet(&format!("u8 main() {{ {SPAWN} while {cond} {{ {pop} }}\n 0 }}")).is_empty(), "{cond}");
    }
    let src = format!("u8 main() {{ {SPAWN} if ps.len == 0 {{ return 1 }}\n {pop}\n 0 }}");
    assert_eq!(unmet(&src), vec![UNKNOWN], "the array may hold two more elements after one `pop`");
    let src = format!(
        "u8 main() {{ {SPAWN} if ps.len == 0 {{ return 1 }}\n while some(p) = ps.pop() {{ i32 r = p->join() }}\n 0 }}"
    );
    assert!(unmet(&src).is_empty());
}

#[test]
fn an_array_after_some_pops_is_not_known_to_be_empty() {
    let src = format!("u8 main() {{ {SPAWN} if some(p) = ps.pop() {{ i32 r = p->join() }}\n 0 }}");
    assert_eq!(unmet(&src), vec![UNKNOWN]);
    let d = run(&src).hbc.diags.remove(0);
    assert!(d.notes.iter().any(|n| n.contains("it is not known to have been emptied")), "{d:#?}");
    assert_eq!(d.hints(), vec![
        "consume the elements: `ps->drain((x) => ..)` calls a function for each of them and ends the array, as does the \
         loop `for x in ps { .. }`",
        "or, if no element is left, end the array with `ps->free()`, which checks that when the program runs",
    ]);
}

#[test]
fn a_precondition_makes_a_parameter_empty() {
    let ends = |cond: &str| unmet(&format!("u0 end([Future[i32]] ps{cond}) {{}}\nu8 main() {{ 0 }}"));
    assert!(ends(": ps.len == 0").is_empty());
    assert!(ends(": 0 == ps.len").is_empty());
    assert_eq!(ends(": ps.len <= 1"), vec![UNKNOWN]);
    assert_eq!(ends(""), vec![UNKNOWN]);
    // the condition is about the array that was passed, not about a later one
    let src = "u0 end(mut [Future[i32]] ps: ps.len == 0) { ps.push(thread::spawn { 1 }) }\nu8 main() { 0 }";
    assert_eq!(unmet(src).len(), 1);
}

#[test]
fn a_linked_array_is_empty_until_the_next_call() {
    // the callee may push through the link: the emptiness proven before the call does not survive it
    let more = "u0 more(&mut [Future[i32]] ps) { ps.push(thread::spawn { 2 }) }\n";
    let drain = "while some(p) = ps.pop() { i32 r = p->join() }";
    let src = format!("{more}u8 main() {{ {SPAWN} {drain}\n more(&mut ps)\n 0 }}");
    let d = run(&src).hbc.diags.remove(0);
    assert_eq!(d.msg, UNKNOWN);
    assert!(d.notes.iter().any(|n| n.contains("a link to the variable holding the array is created")), "{d:#?}");
    // emptied after the last call
    assert!(unmet(&format!("{more}u8 main() {{ {SPAWN} more(&mut ps)\n {drain}\n 0 }}")).is_empty());
    // or assumed empty after it
    assert!(unmet(&format!("{more}u8 main() {{ {SPAWN} {drain}\n more(&mut ps)\n assume ps.len == 0\n 0 }}")).is_empty());
}

#[test]
fn an_array_destroyed_right_after_a_push_holds_an_element() {
    let src = "u8 main() { mut ps := new [Future[i32]]\n ps.push(thread::spawn { 1 })\n 0\n}";
    let o = run(src);
    assert_eq!(o.hbc.diags.len(), 1);
    let d = &o.hbc.diags[0];
    assert_eq!(d.msg, "`ps` holds linear elements and is destroyed while it still holds an element");
    assert_eq!(d.labels_by_line(src), vec![
        "1: `ps` is declared here",
        "2: an element is added to `ps` here",
        "4: `ps` is destroyed here, at the end of its scope",
    ]);
}

#[test]
fn obligations_are_removed_once_checked() {
    let o = run(&format!("u8 main() {{ {SPAWN} for p in ps {{ i32 r = p->join() }}\n 0 }}"));
    let statements = o.mir.bodies.values().flat_map(|b| b.blocks.iter()).flat_map(|bb| bb.statements.iter());
    assert!(statements.into_iter().all(|st| !matches!(st.kind, StatementKind::EmptyObligation(_))));
}

/// All destructors of a scope's end run before its values are freed, so one that may add an element to the array
/// breaks the obligation, unless its value is destroyed before the array is emptied. One that only reads does not.
#[test]
fn a_destructor_of_the_same_destruction_may_fill_the_array() {
    let late = "struct Late(&mut [Future[i32]] to)\n\
                impl Late { @implicit pub u0 drop(Self self) { self.to.push(thread::spawn { 1 }) } }\n";
    let quiet = "struct Quiet(&[Future[i32]] of)\n\
                 impl Quiet { @implicit pub u0 drop(Self self) { _len := self.of.len } }\n";
    let drain = "while some(p) = ps.pop() { i32 r = p->join() }\n assume ps.len == 0\n 0";
    let main = |rest: &str| format!("u8 main() {{ mut ps := new [Future[i32]]\n {rest}\n {drain} }}");
    assert_eq!(unmet(&format!("{late}{}", main("_late := Late(&mut ps)"))), [UNKNOWN]);
    assert!(unmet(&format!("{late}{}", main("late := Late(&mut ps)\n discard late"))).is_empty());
    assert!(unmet(&format!("{quiet}{}", main("_quiet := Quiet(&ps)"))).is_empty());
}
