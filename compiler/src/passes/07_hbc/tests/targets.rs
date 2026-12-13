//! Target sets of calls through function pointers and their devirtualization (D155 part B).

use super::*;
use crate::datastructures::ir::mir::{Callee, TerminatorKind};

const HOOKS: &str = "struct Node(i32 v, ?*mut Node next)\n\
                     @copy struct Hooks(fn u0 (&mut Node) safe, fn u0 (&mut Node) cut)\n\
                     u0 bump(&mut Node n) { n.v += 1 }\nu0 twice(&mut Node n) { n.v *= 2 }\n\
                     u0 drop_next(&mut Node n) { n.next = none }\n";

/// The functions `f` calls directly (sorted, by name), and the number of its calls through pointers.
fn calls(o: &Out, f: &str) -> (Vec<String>, usize) {
    let mut direct = Vec::new();
    let mut indirect = 0;
    for bb in &o.mir.bodies[&o.def(f)].blocks {
        match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(g), .. } => direct.push(o.program.defs.get(*g).name.clone()),
            TerminatorKind::Call { callee: Callee::Indirect(_), .. } => indirect += 1,
            _ => {}
        }
    }
    direct.sort();
    direct.dedup();
    (direct, indirect)
}

#[test]
fn a_field_holds_only_the_functions_stored_into_that_field() {
    let o = run(&format!(
        "{HOOKS}u0 walk(&mut Node n, Hooks h) {{ run := h.safe\n run(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n walk(&mut a, Hooks(bump, drop_next))\n \
         walk(&mut a, Hooks(twice, drop_next))\n 0 }}"
    ));
    assert_eq!(calls(&o, "walk"), (vec!["bump".to_string(), "twice".to_string()], 0));
}

#[test]
fn a_parameter_holds_the_functions_of_all_call_sites() {
    let o = run(&format!(
        "{HOOKS}u0 apply(&mut Node n, fn u0 (&mut Node) f) {{ f(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n apply(&mut a, bump)\n apply(&mut a, (m) => m.v -= 1)\n 0 }}"
    ));
    let (direct, indirect) = calls(&o, "apply");
    assert_eq!(indirect, 0);
    assert_eq!(direct.len(), 2, "{direct:?}");
    assert!(direct.contains(&"bump".to_string()));
}

#[test]
fn a_pointer_written_through_a_link_may_be_any_function_of_its_type() {
    // `set` writes through a link: `f` may hold whatever is stored through any link of that type
    let o = run(&format!(
        "{HOOKS}u0 set(&mut fn u0 (&mut Node) slot, fn u0 (&mut Node) g) {{ *slot = g }}\n\
         u8 main() {{ mut a := Node(1, none)\n mut f := bump\n mut g := twice\n set(&mut g, drop_next)\n \
         f(&mut a)\n g(&mut a)\n 0 }}"
    ));
    let (direct, indirect) = calls(&o, "main");
    assert_eq!(indirect, 0);
    assert!(direct.contains(&"drop_next".to_string()), "{direct:?}");
    // `f`'s address is not taken: it holds `bump` only, so `twice` and `drop_next` are called through `g`
    assert!(direct.contains(&"twice".to_string()), "{direct:?}");
}

#[test]
fn pointers_in_reinterpreted_memory_stay_unknown() {
    let o = run(&format!(
        "{HOOKS}extern \"C\" {{ #mut u8 malloc(usize n) }}\n\
         u0 any(&mut Node n) {{ p := unsafe malloc(16) as #mut Hooks\n g := unsafe (*p).safe\n g(n) }}\n\
         u0 apply(&mut Node n, fn u0 (&mut Node) f) {{ f(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n apply(&mut a, bump)\n any(&mut a)\n 0 }}"
    ));
    assert_eq!(calls(&o, "apply").1, 1, "the type of `f` is foreign");
    assert_eq!(calls(&o, "any").1, 1);
}

#[test]
fn full_instrumentation_keeps_calls_through_pointers() {
    let o = run_in_mode(
        &format!("{HOOKS}u0 apply(&mut Node n, fn u0 (&mut Node) f) {{ f(n) }}\n\
                  u8 main() {{ mut a := Node(1, none)\n apply(&mut a, bump)\n 0 }}"),
        HbcMode::Full,
    );
    assert_eq!(calls(&o, "apply").1, 1);
}
