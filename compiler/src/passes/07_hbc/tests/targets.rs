//! Target sets of calls through function pointers and their devirtualization (D155 part B).

use super::super::targets::FnKey;
use super::*;
use crate::datastructures::ir::mir::{Callee, TerminatorKind};
use crate::datastructures::types::ty::TyKind;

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

/// A pointer no function reaches (`apply` is never called, the field `cut` of `Idle` is never built) has an empty
/// target set: the call cannot run, so it becomes a panic, and no function of the type counts as called through a
/// pointer on its account.
#[test]
fn a_pointer_without_targets_is_never_called() {
    let o = run(&format!(
        "{HOOKS}u0 apply(&mut Node n, fn u0 (&mut Node) f) {{ f(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n bump(&mut a)\n 0 }}"
    ));
    assert_eq!(calls(&o, "apply"), (vec![], 0));
    let panics = |f: &str| {
        let blocks = &o.mir.bodies[&o.def(f)].blocks;
        blocks.iter().filter(|b| matches!(b.terminator.kind, TerminatorKind::Panic(_))).count()
    };
    assert_eq!(panics("apply"), 1);
}

/// The other side: a pointer whose targets are not known (read from reinterpreted memory) keeps its call although
/// no function was seen to reach it.
#[test]
fn a_pointer_of_unknown_origin_without_seen_targets_is_still_called() {
    let o = run(&format!(
        "{HOOKS}extern \"C\" {{ #mut u8 malloc(usize n) }}\n\
         u0 any(&mut Node n) {{ p := unsafe malloc(16) as #mut Hooks\n g := unsafe (*p).safe\n g(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n any(&mut a)\n 0 }}"
    ));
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

/// A slot whose address is taken shares the slot of everything a link of its type may write, for the writes that
/// name no place too: an argument bound to a parameter, a field of a struct value under construction and the
/// first value of a global all reach the read of the slot.
#[test]
fn a_slot_whose_address_is_taken_keeps_what_is_written_into_it_directly() {
    let peek = "u0 peek(&fn u0 (&mut Node) p) { }\n";
    let parameter = run(&format!(
        "{HOOKS}{peek}u0 apply(&mut Node n, fn u0 (&mut Node) f) {{ peek(&f)\n f(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n apply(&mut a, bump)\n 0 }}"
    ));
    assert_eq!(calls(&parameter, "apply"), (vec!["bump".to_string(), "peek".to_string()], 0));
    let field = run(&format!(
        "{HOOKS}{peek}u0 walk(&mut Node n, &Hooks h) {{ peek(&h.safe)\n (h.safe)(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n h := Hooks(bump, drop_next)\n walk(&mut a, &h)\n 0 }}"
    ));
    assert_eq!(calls(&field, "walk"), (vec!["bump".to_string(), "peek".to_string()], 0));
    let optional = run(&format!(
        "{HOOKS}struct Route(?fn u0 (&mut Node) after)\n\
         u0 walk(&mut Node n, &Route r) {{ if some(f) = &r.after {{ f(n) }} }}\n\
         u8 main() {{ mut a := Node(1, none)\n r := Route(some(twice))\n walk(&mut a, &r)\n 0 }}"
    ));
    assert_eq!(calls(&optional, "walk"), (vec!["twice".to_string()], 0));
    let global = run(&format!(
        "{HOOKS}{peek}@tls mut fn u0 (&mut Node) hook = bump\n\
         u8 main() {{ mut a := Node(1, none)\n peek(&hook)\n hook(&mut a)\n 0 }}"
    ));
    assert_eq!(calls(&global, "main"), (vec!["bump".to_string(), "peek".to_string()], 0));
}

/// The result of a call and a write through a link meet in the same slot: the read sees both.
#[test]
fn a_linked_slot_joins_direct_writes_and_writes_through_links() {
    let o = run(&format!(
        "{HOOKS}u0 set(&mut fn u0 (&mut Node) slot) {{ *slot = twice }}\n\
         u0 apply(&mut Node n, fn u0 (&mut Node) f) {{ mut g := f\n set(&mut g)\n g(n) }}\n\
         u8 main() {{ mut a := Node(1, none)\n apply(&mut a, bump)\n 0 }}"
    ));
    assert_eq!(calls(&o, "apply"), (vec!["bump".to_string(), "set".to_string(), "twice".to_string()], 0));
}

/// A function type inside a generic struct is foreign with the struct: the field of the instance handed to foreign
/// code keeps its call through the pointer.
#[test]
fn function_types_in_generic_structs_handed_to_foreign_code_stay_unknown() {
    let program = |foreign: &str| {
        format!(
            "struct Slot[T](fn T (T) f)\nextern \"C\" {{ u0 fill({foreign} s) }}\n\
             i32 same(i32 v) {{ v }}\n\
             i32 call(&Slot[i32] s, i32 v) {{ (s.f)(v) }}\n\
             u8 main() {{ s := Slot[i32](same)\n call(&s, 1) as u8 }}"
        )
    };
    let handed_out = run(&program("#mut Slot[i32]"));
    assert_eq!(calls(&handed_out, "call").1, 1);
    let kept = run(&program("#mut i32"));
    assert_eq!(calls(&kept, "call"), (vec!["same".to_string()], 0));
}

/// A call in tail position stores the callee's result straight into the caller's result.
#[test]
fn the_result_of_a_tail_call_reaches_the_callers_of_its_function() {
    let o = run(&format!(
        "{HOOKS}fn u0 (&mut Node) pick(u1 c) {{ if c {{ bump }} else {{ twice }} }}\n\
         fn u0 (&mut Node) wrap(u1 c) {{ pick(c) }}\n\
         fn u0 (&mut Node) through(fn (fn u0 (&mut Node)) (u1) chooser) {{ chooser(true) }}\n\
         u8 main() {{ mut a := Node(1, none)\n f := wrap(true)\n f(&mut a)\n g := through(pick)\n g(&mut a)\n 0 }}"
    ));
    assert_eq!(calls(&o, "through"), (vec!["pick".to_string()], 0));
    let (direct, indirect) = calls(&o, "main");
    assert_eq!(indirect, 0);
    assert!(direct.contains(&"bump".to_string()) && direct.contains(&"twice".to_string()), "{direct:?}");
}

/// The lifted function of a context whose body is one call returns the callee's result in tail position.
#[test]
fn the_result_of_a_call_started_as_a_task_reaches_the_join() {
    let o = run(&format!(
        "use std.thread\n{HOOKS}fn u0 (&mut Node) pick(u1 c) {{ if c {{ bump }} else {{ twice }} }}\n\
         u8 main() {{ mut a := Node(1, none)\n fut := thread::spawn pick(true)\n f := fut->join()\n f(&mut a)\n 0 }}"
    ));
    let (direct, indirect) = calls(&o, "main");
    assert_eq!(indirect, 0);
    assert!(direct.contains(&"bump".to_string()) && direct.contains(&"twice".to_string()), "{direct:?}");
}

/// The function types of a parameter `i64` and a result `i64`, with each choice of capability, condition and errors: the
/// text before the result type, inside the parentheses, and after them.
fn function_types() -> Vec<(&'static str, &'static str, &'static str)> {
    let mut out = Vec::new();
    for caps in ["", "@nopanic "] {
        for param in ["i64 x", "i64 x: x > 0", "i64 x: x > 0 && x < 9"] {
            for errors in ["", " !E", " !F", " !(E | F)", " !U", " !(E | u32)"] {
                out.push((caps, param, errors));
            }
        }
    }
    out
}

/// A pointer may hold every function whose type converts to its own: asks the type checker which types convert, and
/// expects the target sets to know all of them.
#[test]
fn every_conversion_of_the_type_checker_is_followed() {
    let types = function_types();
    let mut items = "@copy\nenum E(Bad)\n@copy\nenum F(Worse)\nenum U = E | F\n".to_string();
    for (i, (caps, param, errors)) in types.iter().enumerate() {
        items += &format!("{caps}i64 f{i}({param}){errors} {{ x }}\n");
    }
    let convert = |i: usize, j: usize| {
        let (caps, param, errors) = types[j];
        format!("u0 c{i}_{j}() {{ {caps}fn i64 ({param}){errors} p = f{i}\n discard p }}\n")
    };
    let pairs: Vec<(usize, usize)> = (0..types.len()).flat_map(|i| (0..types.len()).map(move |j| (i, j))).collect();
    // the conversions that the type checker rejects, by the place of its errors
    let mut src = items.clone();
    let mut starts = Vec::new();
    for (i, j) in &pairs {
        starts.push(src.len());
        src += &convert(*i, *j);
    }
    let mut diags = Diags::default();
    let program = load_source(&format!("{src}u8 main() {{ 0 }}"), &mut diags);
    check_program(&program, &mut diags);
    let mut rejected = std::collections::BTreeSet::new();
    for d in diags.errors() {
        assert!(d.span.lo >= starts[0], "{}", d.msg);
        rejected.insert(starts.partition_point(|s| *s <= d.span.lo) - 1);
    }
    let accepted: Vec<(usize, usize)> =
        pairs.iter().enumerate().filter(|(n, _)| !rejected.contains(n)).map(|(_, pair)| *pair).collect();
    let find = |i: usize, j: usize| accepted.contains(&(i, j));
    let plain = |errors: &str| types.iter().position(|t| *t == ("", "i64 x", errors)).expect("a type");
    assert!(find(plain(" !E"), plain(" !(E | F)")) && !find(plain(" !(E | F)"), plain(" !E")), "{accepted:?}");

    let calls: String = accepted.iter().map(|(i, j)| format!(" c{i}_{j}()\n")).collect();
    let functions: String = accepted.iter().map(|(i, j)| convert(*i, *j)).collect();
    let o = run(&format!("{items}{functions}u8 main() {{\n{calls} 0 }}"));
    let tcx = TyCx::new(&o.program, &o.typed);
    let rel = TypeRel::new(&tcx);
    let function = |i: usize| FnKey::of(&o.typed.fns[&o.def(&format!("f{i}"))].fn_ty());
    for (i, j) in accepted {
        let locals = &o.mir.bodies[&o.def(&format!("c{i}_{j}"))].locals;
        let pointer = locals.iter().find(|l| l.name.as_deref() == Some("p")).expect("the pointer");
        let TyKind::Fn(pointer) = o.typed.types.kind(pointer.ty) else { panic!("not a function type") };
        assert!(function(i).may_become(&rel, &FnKey::of(pointer)), "{:?} converts to {:?}", types[i], types[j]);
    }
    // a function never loses errors
    for (from, to) in [(" !(E | F)", " !E"), (" !E", " !F"), ("", " !E"), (" !E", "")] {
        assert!(!function(plain(from)).may_become(&rel, &function(plain(to))), "{from} to {to}");
    }
}
