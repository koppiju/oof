//! Stack obligations: the cycles of the call graph, the recursions with a proven depth and the stack checks.

use super::*;

/// The names of the functions of `o` that check the stack, with the names of the functions of their cycles.
fn checks(o: &Out) -> Vec<(String, Vec<String>)> {
    let name = |f: &DefId| o.program.defs.get(*f).name.clone();
    o.hbc.stack.checks.iter().map(|c| (name(&c.func), c.cycle.iter().map(name).collect())).collect()
}

/// The functions of `o` with a proven depth: name, parameter, depth.
fn bounded(o: &Out) -> Vec<(String, String, u64)> {
    let bounded = o.hbc.stack.bounded.iter();
    bounded.map(|b| (o.program.defs.get(b.func).name.clone(), b.param.clone(), b.depth)).collect()
}

#[test]
fn a_program_without_recursion_has_no_stack_check() {
    let o = run("u32 leaf(u32 x) { x + 1 }\nu32 mid(u32 x) { leaf(x) + leaf(x + 1) }\nu8 main() { mid(1) as u8 }");
    assert_eq!(o.hbc.stack, Default::default());
}

#[test]
fn a_function_that_calls_itself_checks_the_stack() {
    let o = run("u64 down(u64 n) { if n == 0 { 0 } else { 1 + down(n - 1) } }\nu8 main() { down(3) as u8 }");
    assert_eq!(checks(&o), vec![("down".to_string(), vec!["down".to_string()])]);
    assert!(bounded(&o).is_empty(), "a `u64` has no usable bound");
}

#[test]
fn a_precondition_bounds_the_depth() {
    let o = run(
        "u32 down(u32 fuel: fuel <= 64) { if fuel == 0 { 0 } else { 1 + down(fuel - 1) } }\n\
         u8 main() { down(64) as u8 }",
    );
    assert!(checks(&o).is_empty());
    assert_eq!(bounded(&o), vec![("down".to_string(), "fuel".to_string(), 65)]);
}

#[test]
fn a_strict_precondition_bounds_the_depth_one_lower() {
    let o = run(
        "u32 down(u32 fuel: fuel < 10) { if fuel == 0 { 0 } else { 1 + down(fuel - 1) } }\nu8 main() { down(9) as u8 }",
    );
    assert_eq!(bounded(&o), vec![("down".to_string(), "fuel".to_string(), 10)]);
}

#[test]
fn a_small_parameter_type_bounds_the_depth() {
    let o = run("u32 down(u8 n) { if n == 0 { 0 } else { 1 + down(n - 2) } }\nu8 main() { down(9) as u8 }");
    assert!(checks(&o).is_empty());
    assert_eq!(bounded(&o), vec![("down".to_string(), "n".to_string(), 256)]);
}

#[test]
fn every_recursive_call_must_pass_a_smaller_value() {
    // the second call passes the parameter unchanged
    let o = run(
        "u32 walk(u8 n, u1 again) { if n == 0 { 0 } else { if again { walk(n, false) } else { walk(n - 1, true) } } }\n\
         u8 main() { walk(3, true) as u8 }",
    );
    assert_eq!(checks(&o).len(), 1);
    assert!(bounded(&o).is_empty());
}

#[test]
fn a_parameter_the_function_writes_bounds_nothing() {
    let o = run(
        "u32 down(mut u8 n) { if n == 0 { return 0 }\n n = 200\n down(n - 1) }\nu8 main() { down(3) as u8 }",
    );
    assert_eq!(checks(&o).len(), 1);
}

#[test]
fn a_shared_link_to_the_parameter_keeps_the_bound() {
    // a shared link cannot change `n`, so the lookup it is passed to keeps `n` the measure
    let o = run(
        "u1 seen(&u32 p) { *p == 7 }\n\
         u32 down(u32 n: n <= 64) { if n == 0 { 0 } else if seen(&n) { 7 } else { 1 + down(n - 1) } }\n\
         u8 main() { down(64) as u8 }",
    );
    assert!(checks(&o).is_empty());
    assert_eq!(bounded(&o), vec![("down".to_string(), "n".to_string(), 65)]);
}

#[test]
fn a_memo_map_looked_up_by_a_link_to_the_parameter_keeps_the_bound() {
    let memo = "use std.collections::Map\n@tls\nmut Map[usize, usize] m = Map()\n";
    let main = "u8 main() { fib(200) as u8 }";
    let fib = |lookup: &str| {
        format!(
            "{memo}usize fib(usize n: n <= 300) {{\n if n <= 2 {{ 1 }}\n {lookup}\n \
             else {{ fib(n - 1) + fib(n - 2) }}\n}}\n{main}"
        )
    };
    for lookup in ["else if m.contains(&n) { *m.get(&n)?! }", "else if some(v) = m.get(&n) { *v }"] {
        let o = run(&fib(lookup));
        assert!(checks(&o).is_empty(), "{lookup}");
        assert_eq!(bounded(&o), vec![("fib".to_string(), "n".to_string(), 301)], "{lookup}");
    }
}

#[test]
fn a_mut_link_to_the_parameter_drops_the_bound() {
    // `bump` may write any value through the link, so `n` is no longer smaller in the recursive call
    let o = run(
        "u0 bump(&mut u8 p) { *p = 255 }\n\
         u32 down(mut u8 n) { if n == 0 { return 0 }\n bump(&mut n)\n down(n - 1) }\n\
         u8 main() { down(3) as u8 }",
    );
    assert_eq!(checks(&o).len(), 1);
    assert!(bounded(&o).is_empty());
}

#[test]
fn a_shared_link_does_not_make_an_unchanged_argument_smaller() {
    let o = run(
        "u1 seen(&u8 p) { *p == 7 }\n\
         u32 walk(u8 n, u1 again) { if n == 0 || seen(&n) { 0 } else if again { walk(n, false) } else { walk(n - 1, true) } }\n\
         u8 main() { walk(3, true) as u8 }",
    );
    assert_eq!(checks(&o).len(), 1);
    assert!(bounded(&o).is_empty());
}

#[test]
fn mutual_recursion_is_checked_once_at_its_head() {
    let o = run(
        "u1 even(u32 n) { if n == 0 { true } else { odd(n - 1) } }\n\
         u1 odd(u32 n) { if n == 0 { false } else { even(n - 1) } }\n\
         u8 main() { if even(10) { 0 } else { 1 } }",
    );
    assert_eq!(checks(&o), vec![("even".to_string(), vec!["even".to_string(), "odd".to_string()])]);
    // the calls of the cycle, each in its caller: `odd(n - 1)` in `even`, `even(n - 1)` in `odd`
    let source = o.program.modules[0].source.clone();
    let check = &o.hbc.stack.checks[0];
    let calls: Vec<&str> = check.calls.iter().map(|c| &source[c.span.lo..c.span.hi]).collect();
    assert_eq!(calls, vec!["odd(n - 1)", "even(n - 1)"]);
    assert_eq!(check.calls.iter().map(|c| c.caller).collect::<Vec<_>>(), check.cycle);
}

#[test]
fn a_resolved_function_pointer_adds_only_its_targets() {
    let o = run(
        "u32 one(u32 x) { x + 1 }\nu32 two(u32 x) { x + 2 }\nu32 apply(fn u32 (u32) f, u32 x) { f(x) }\n\
         u8 main() { (apply(one, 1) + apply(two, 2)) as u8 }",
    );
    assert!(checks(&o).is_empty());
}

#[test]
fn an_unresolved_function_pointer_may_reach_every_function_whose_address_is_taken() {
    // full instrumentation keeps the call through the pointer: `visit` may then reach itself
    let o = run_in_mode(
        "u32 leaf(u32 x) { x }\nu32 visit(fn u32 (u32) f, u32 x) { f(x) }\n\
         u32 again(u32 x) { visit(leaf, x) }\nu8 main() { visit(again, 1) as u8 }",
        HbcMode::Full,
    );
    let found = &o.hbc.stack.checks;
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].through_pointer);
}

#[test]
fn contexts_are_entry_points_not_calls() {
    let o = run(
        "u64 work(u64 n) { n * 2 }\n\
         u8 main() { p := thread::spawn { work(4) }\n p->join() as u8 }",
    );
    assert_eq!(o.hbc.stack.contexts.len(), 1);
    assert!(checks(&o).is_empty());
}

#[test]
fn a_destructor_that_destroys_a_value_of_its_own_type_checks_the_stack() {
    // destroying `spare` runs `Node::drop` again: a cycle no call of the program shows
    let o = run(
        "struct Node(i32 id, ?*Node next)\n\
         impl Node { @implicit pub u0 drop(Self self) { if self.id > 0 { spare := new Node(self.id - 1, none) } } }\n\
         u8 main() { n := new Node(3, none)\n 0 }",
    );
    assert_eq!(checks(&o), vec![("drop".to_string(), vec!["drop".to_string()])]);
    let call = &o.hbc.stack.checks[0].calls[0];
    let node = o.program.defs.get(call.destroys.expect("a destruction, not a call")).name.clone();
    assert_eq!(node, "Node");
}

#[test]
fn destroying_a_value_runs_the_destructors_of_its_parts() {
    // `Inner::drop` destroys an `Outer`, whose owner of an `Inner` runs `Inner::drop` again
    let o = run(
        "struct Inner(i32 id)\nstruct Outer(?*Inner inner)\n\
         impl Inner { @implicit pub u0 drop(Self self) { if self.id > 0 { o := Outer(some(new Inner(self.id - 1))) } } }\n\
         u8 main() { i := new Inner(2)\n 0 }",
    );
    assert_eq!(checks(&o), vec![("drop".to_string(), vec!["drop".to_string()])]);
    let call = &o.hbc.stack.checks[0].calls[0];
    let destroyed = o.program.defs.get(call.destroys.expect("a destruction, not a call")).name.clone();
    assert_eq!(destroyed, "Inner", "the type whose destructor runs");
}

#[test]
fn a_destructor_that_destroys_other_values_needs_no_check() {
    let o = run(
        "struct Leaf(i32 id)\nstruct Node(i32 id)\n\
         impl Leaf { @implicit pub u0 drop(Self self) { } }\n\
         impl Node { @implicit pub u0 drop(Self self) { l := new Leaf(self.id) } }\n\
         u8 main() { n := new Node(1)\n 0 }",
    );
    assert!(checks(&o).is_empty());
}
