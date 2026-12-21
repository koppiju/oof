//! Stack obligations: the cycles of the call graph, the recursions with a proven depth and the stack checks.

use super::*;
use crate::datastructures::stack::MeasuredRecursion;

/// The names of the functions of `o` that check the stack, with the names of the functions of their cycles.
fn checks(o: &Out) -> Vec<(String, Vec<String>)> {
    let name = |f: &DefId| o.program.defs.get(*f).name.clone();
    o.hbc.stack.checks.iter().map(|c| (name(&c.func), c.cycle.iter().map(name).collect())).collect()
}

/// The recursions of `o` with a proven depth: the names of their functions (joined by `+`), measure, depth.
fn bounded(o: &Out) -> Vec<(String, String, u64)> {
    let name = |f: &DefId| o.program.defs.get(*f).name.clone();
    let names = |fs: &[DefId]| fs.iter().map(name).collect::<Vec<_>>().join("+");
    o.hbc.stack.bounded.iter().map(|b| (names(&b.funcs), b.measure.clone(), b.depth)).collect()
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

/// A token stream with a cursor, as recursive descent parsers use it.
const STREAM: &str = "@copy\nenum Tok(Num(u32), Plus, Open, Close)\nstruct Stream(usize at, [Tok] toks)\n";

/// `STREAM` with the functions `funcs` and a `main` that runs `items` on a stream of three tokens (of at most 100).
fn stream_program(funcs: &str) -> String {
    format!(
        "{STREAM}{funcs}\nu8 main() {{\n mut s := Stream(0, new [Tok::Num(1), Tok::Plus, Tok::Num(2)])\n \
         if s.toks.len > 100 {{ return 1 }}\n items(&mut s) as u8\n}}"
    )
}

/// `items`, which sums the numbers of the stream: it calls itself after consuming a token, `step` says how. The
/// precondition bounds the length of the stream.
fn items(step: &str) -> String {
    stream_program(&format!(
        "u32 items(&mut Stream s: s.toks.len <= 100) {{\n\
         if s.at >= s.toks.len {{ return 0 }}\n\
         if Tok::Num(n) = s.toks[s.at] {{ s.at += 1\n return n + items(s) }}\n\
         {step}\n items(s)\n}}"
    ))
}

/// Asserts that `o` compiled without errors and needs no stack check.
fn assert_unchecked(o: &Out) {
    let errors: Vec<&str> = o.hbc.diags.iter().map(|d| d.msg.as_str()).collect();
    assert!(errors.is_empty(), "{errors:?}");
    assert!(checks(o).is_empty(), "{:?}", checks(o));
}

/// Asserts that the recursion of `o` keeps its stack check: no cursor bounds it.
fn assert_checked(o: &Out, why: &str) {
    assert_eq!(checks(o).len(), 1, "{why}");
    assert!(bounded(o).is_empty(), "{why}");
}

#[test]
fn a_cursor_with_a_bounded_sequence_bounds_the_depth() {
    let o = run(&items("s.at += 1"));
    assert_unchecked(&o);
    assert_eq!(bounded(&o), vec![("items".to_string(), "s.toks.len - s.at".to_string(), 101)]);
}

#[test]
fn a_helper_that_consumes_keeps_the_bound() {
    // `skip` grows the position only after a test, so `at <= toks.len` holds when it returns
    let skip = "u0 skip(&mut Stream s) { if s.at < s.toks.len { s.at += 1 } }\n";
    let o = run(&format!("{skip}{}", items("skip(s)\n if s.at > s.toks.len { return 0 }")));
    // `skip` may not consume: the call after it is not a consuming one
    assert_checked(&o, "skip may leave the position unchanged");
    let advance = "u0 advance(&mut Stream s) { s.at += 1 }\n";
    let o = run(&format!("{advance}{}", items("advance(s)\n if s.at > s.toks.len { return 0 }")));
    assert_unchecked(&o);
}

#[test]
fn mutual_recursion_through_a_cursor_is_bounded_by_its_consuming_calls() {
    // expr -> term -> atom -> (after `(`) expr: only the last call consumes, and every cycle passes it
    let funcs = "u32 expr(&mut Stream s: s.toks.len <= 50) { t := term(s)\n if s.at >= s.toks.len { return t }\n \
                 if Tok::Plus = s.toks[s.at] { s.at += 1\n return t + expr(s) }\n t }\n\
                 u32 term(&mut Stream s: s.toks.len <= 50) { atom(s) }\n\
                 u32 atom(&mut Stream s: s.toks.len <= 50) {\n if s.at >= s.toks.len { return 0 }\n\
                 if Tok::Num(n) = s.toks[s.at] { s.at += 1\n return n }\n\
                 if Tok::Open = s.toks[s.at] { s.at += 1\n return expr(s) }\n 0 }\n\
                 u32 items(&mut Stream s: s.toks.len <= 50) { expr(s) }\n";
    let o = run(&stream_program(funcs).replace("> 100", "> 50"));
    assert_unchecked(&o);
    let names = "expr+term+atom";
    assert_eq!(bounded(&o), vec![(names.to_string(), "s.toks.len - s.at".to_string(), 51)]);
}

#[test]
fn a_recursive_call_that_consumes_nothing_keeps_the_check() {
    let o = run(&items("if s.at == 0 { return 0 }"));
    assert_checked(&o, "the last call is made without consuming");
}

#[test]
fn a_position_that_may_shrink_keeps_the_check() {
    for step in ["s.at = 0", "s.at -= 1\n s.at += 2", "s.at +%= 1"] {
        assert_checked(&run(&items(step)), step);
    }
}

#[test]
fn a_consuming_call_needs_the_position_within_the_sequence() {
    // after `+ 2` (or `+ 1` without a test) the position may be past the end: the measure may be negative
    assert_checked(&run(&items("s.at += 2")), "+ 2");
    let o = run(&stream_program(
        "u32 items(&mut Stream s: s.toks.len <= 100) { if s.at > 1000 { return 0 }\n s.at += 1\n items(s) }",
    ));
    assert_checked(&o, "no test against the length");
}

#[test]
fn growing_the_sequence_keeps_the_check() {
    let push = "u0 grow(&mut [Tok] t) { t.push(Tok::Plus) }\n";
    assert_checked(&run(&items("s.toks.push(Tok::Plus)\n s.at += 1")), "push through the link");
    let o = run(&format!("{push}{}", items("grow(&mut s.toks)\n s.at += 1")));
    assert_checked(&o, "push by a callee given the sequence");
}

#[test]
fn writes_through_another_link_to_the_struct_keep_the_check() {
    // `other` may be the same stream as `s`
    let o = run(&stream_program(
        "u0 rewind(&mut Stream t) { t.at = 0 }\n\
         u32 items(&mut Stream s: s.toks.len <= 100) {\n if s.at >= s.toks.len { return 0 }\n\
         if Tok::Num(n) = s.toks[s.at] { s.at += 1\n rewind(s)\n return n + items(s) }\n s.at += 1\n items(s)\n}",
    ));
    assert_checked(&o, "a callee that writes the position");
}

#[test]
fn a_recursive_call_with_another_stream_keeps_the_check() {
    let o = run(&stream_program(
        "u32 items(&mut Stream s: s.toks.len <= 100) {\n if s.at >= s.toks.len { return 0 }\n\
         s.at += 1\n mut fresh := Stream(0, new [Tok::Plus, Tok::Plus])\n items(&mut fresh)\n}",
    ));
    assert_checked(&o, "the call does not pass the measured link");
}

/// The checks before the calls that enter a recursion: caller and id.
type Entries = Vec<(String, String)>;

/// The recursions of `o` bounded by the input: the names of their functions (joined by `+`), the measure, and the
/// callers of the checks before the calls that enter them, with the ids of the checks.
fn measured(o: &Out) -> Vec<(String, String, Entries)> {
    let name = |f: &DefId| o.program.defs.get(*f).name.clone();
    let names = |fs: &[DefId]| fs.iter().map(name).collect::<Vec<_>>().join("+");
    let entries = |m: &MeasuredRecursion| m.entries.iter().map(|e| (name(&e.caller), e.id.clone())).collect();
    o.hbc.stack.measured.iter().map(|m| (names(&m.funcs), m.measure.clone(), entries(m))).collect()
}

#[test]
fn a_cursor_without_a_bounded_sequence_is_checked_once_before_the_recursion() {
    let o = run(&items("s.at += 1").replace(": s.toks.len <= 100", ""));
    assert!(checks(&o).is_empty() && bounded(&o).is_empty(), "{:?}", checks(&o));
    let entries = vec![("main".to_string(), "P0001".to_string())];
    assert_eq!(measured(&o), vec![("items".to_string(), "s.toks.len - s.at".to_string(), entries)]);
}

#[test]
fn recursions_bounded_by_one_cursor_are_checked_together() {
    // `sums` calls `nums` (both recurse on their own): one check before `main` calls `sums` covers both
    let o = run(&stream_program(
        "u32 nums(&mut Stream s) {\n if s.at >= s.toks.len { return 0 }\n\
         if Tok::Num(n) = s.toks[s.at] { s.at += 1\n return n + nums(s) }\n 0 }\n\
         u32 sums(&mut Stream s) { t := nums(s)\n if s.at >= s.toks.len { return t }\n\
         if Tok::Plus = s.toks[s.at] { s.at += 1\n return t + sums(s) }\n t }\n\
         u32 items(&mut Stream s) { sums(s) + sums(s) }\n",
    ));
    assert!(checks(&o).is_empty(), "{:?}", checks(&o));
    let entries = vec![("items".to_string(), "P0001".to_string()), ("items".to_string(), "P0002".to_string())];
    assert_eq!(measured(&o), vec![("nums+sums".to_string(), "s.toks.len - s.at".to_string(), entries)]);
}

#[test]
fn a_recursion_entered_through_a_function_pointer_keeps_its_check() {
    // the call through `f` cannot be preceded by a check that knows the stream
    let o = run_in_mode(
        &items("s.at += 1")
            .replace(": s.toks.len <= 100", "")
            .replace("u8 main() {", "u32 call(fn u32 (&mut Stream) f, &mut Stream s) { f(s) }\nu8 main() {")
            .replace("items(&mut s) as u8", "call(items, &mut s) as u8"),
        HbcMode::Full,
    );
    assert!(o.hbc.stack.measured.is_empty(), "{:?}", measured(&o));
    assert_eq!(checks(&o).len(), 1, "{:?}", checks(&o));
}

#[test]
fn a_bound_over_the_proven_depth_is_kept_for_the_report() {
    // the precondition allows 100000 tokens: more than a proven depth, so the recursion is checked by the input
    let o = run(&items("s.at += 1").replace("<= 100)", "<= 100000)"));
    assert!(bounded(&o).is_empty(), "{:?}", bounded(&o));
    assert_eq!(o.hbc.stack.measured.iter().map(|m| m.bound).collect::<Vec<_>>(), vec![Some(100001)]);
}

/// The checks of `o`'s stack plan without frame sizes: the name of each function and the measure that bounds it.
fn checks_without_frames(o: &Out) -> Vec<(String, Option<String>)> {
    let mut plan = o.hbc.stack.clone();
    plan.forget_depths();
    assert!(plan.bounded.is_empty() && plan.measured.is_empty());
    let name = |f: &DefId| o.program.defs.get(*f).name.clone();
    plan.checks.iter().map(|c| (name(&c.func), c.depth_without_frames.clone())).collect()
}

#[test]
fn without_frame_sizes_every_recursion_checks_the_stack() {
    let measure = |m: &str| Some(m.to_string());
    let by_input = run(&items("s.at += 1").replace(": s.toks.len <= 100", ""));
    assert_eq!(checks_without_frames(&by_input), vec![("items".to_string(), measure("s.toks.len - s.at"))]);
    let by_cursor = run(&items("s.at += 1"));
    assert_eq!(checks_without_frames(&by_cursor), vec![("items".to_string(), measure("s.toks.len - s.at"))]);
    let by_parameter =
        run("u32 down(u32 fuel: fuel <= 64) { if fuel == 0 { 0 } else { 1 + down(fuel - 1) } }\nu8 main() { down(64) as u8 }");
    assert_eq!(checks_without_frames(&by_parameter), vec![("down".to_string(), measure("fuel"))]);
    let unbounded = run("u64 down(u64 n) { if n == 0 { 0 } else { 1 + down(n - 1) } }\nu8 main() { down(3) as u8 }");
    assert_eq!(checks_without_frames(&unbounded), vec![("down".to_string(), None)]);
}
