//! The termination inference (D-2026-12-13b): what it proves and, as important, what it must not prove; the
//! declarations `@halts` and `@diverges`, the advice and the errors, and the setting `--halts`.

mod common;

use std::process::Output;

/// Runs `oofc check tests/termination/<program>` with the plain diagnostics and `flags`.
fn check(program: &str, flags: &[&str]) -> Output {
    common::command(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", &format!("tests/termination/{program}"), "--color=never", "--diagnostics=plain"])
        .args(flags)
        .output()
        .expect("failed to run the compiler")
}

/// The standard output of an accepted program checked with `--report=termination`: the listing of every site and
/// the counts.
fn report(program: &str) -> String {
    let out = check(program, &["--report=termination"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The diagnostics of a rejected program.
fn errors(program: &str, flags: &[&str]) -> String {
    let out = check(program, flags);
    assert!(!out.status.success(), "`{program}` is accepted");
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// The advice on a program, as the terminal shows it with `--report=termination`.
fn advice(program: &str, flags: &[&str]) -> String {
    let out = common::command(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", &format!("tests/termination/{program}"), "--color=never", "--report=termination"])
        .args(flags)
        .output()
        .expect("failed to run the compiler");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The functions of `unproven.oof`: none of them halts for all inputs.
const ADVERSARIAL: [&str; 11] = [
    "a1_push_while_iterating",
    "a2_ring",
    "a3_cursor_installs",
    "a4_two_calls_and_install",
    "a5_bound_moves",
    "a6_stale",
    "a7_same_node",
    "a8_step_on_one_path",
    "a9_counter_through_link",
    "a10_recursion_through_stored_link",
    "a11_wrapping",
];

/// Counting loops, loops over collections, a drained worklist, walks and recursions along owners are proven, each by
/// its own measure.
#[test]
fn loops_and_recursions_with_a_measure_are_proven() {
    let text = report("proven.oof");
    assert!(text.contains("16 of 16 functions proven to halt"), "{text}");
    assert!(text.contains("loops: 8 of 8 proven (6 counting, 1 descending, 1 draining)"), "{text}");
    let recursions = "recursions: 4 of 4 proven (0 by a bounded measure, 0 by a cursor measure, 1 by a decreasing \
                      parameter, 3 by descent along owners)";
    assert!(text.contains(recursions), "{text}");
}

/// The depths the stack analysis proves end recursions: a cursor measure over fields, bounded by a precondition or
/// by the input, in a cycle of two parser functions and in one function, and a parameter decreasing to a bound.
#[test]
fn recursions_with_a_proven_depth_are_proven() {
    let text = report("measures.oof");
    assert!(text.contains("program: 7 of 7 proven"), "{text}");
    let recursions = "recursions: 4 of 4 proven (2 by a bounded measure, 2 by a cursor measure, 0 by a decreasing \
                      parameter, 0 by descent along owners); 2 of them through several functions";
    assert!(text.contains(recursions), "{text}");
}

/// Loops and recursions with a declared measure (`decreases`) are proven, also `@halts`: the measure is checked in
/// every iteration (recursive call), at run time where the compiler cannot prove it, and static mode rejects that.
#[test]
fn declared_measures_prove_loops_and_recursions() {
    let text = report("declared_measures.oof");
    assert!(text.contains("program: 7 of 7 proven"), "{text}");
    assert!(text.contains("loops: 3 of 3 proven (3 declared)"), "{text}");
    assert!(text.contains("0 by descent along owners, 2 by a declared measure)"), "{text}");
    // the facts prove the measures of the search and of Euclid's algorithm; the halving by a call stays a check
    let text = errors("declared_measures.oof", &["--static=contract"]);
    assert!(text.contains("error: static mode forbids the unproven measure M0001 in `halvings`"), "{text}");
    assert_eq!(text.matches("error: ").count(), 1, "{text}");
}

/// A call of the function itself through a function pointer checks no measure (only calls by name do): the
/// declared measure proves nothing then, also where the optimizations resolve the pointer to the function itself.
#[test]
fn a_call_through_a_pointer_bypasses_the_measure() {
    for flags in [&[][..], &["--static"]] {
        let text = errors("measure_bypassed.oof", flags);
        assert!(text.contains("`f` is declared `@halts`, but it is not proven to halt"), "{text}");
        assert!(text.contains("a call through a function pointer bypasses its measure"), "{text}");
    }
    // (without the optimizations the call stays a call through a pointer, which may close a cycle)
    let text = errors("measure_bypassed.oof", &["--hbc=full"]);
    assert!(text.contains("this call through a function pointer may come back to this function"), "{text}");
}

/// Cycles of several functions without a measure (the cursor does not advance before the call that closes the
/// cycle, or moves back; an integer is passed around unchanged) run forever: each call of the cycle is reported.
#[test]
fn cycles_of_functions_without_a_measure_are_reported() {
    let text = report("measures_unproven.oof");
    for (caller, callee) in
        [("m1_ping", "m1_pong"), ("m1_pong", "m1_ping"), ("m2_ping", "m2_pong"), ("m2_pong", "m2_ping"), ("m3_even", "m3_odd"), ("m3_odd", "m3_even")]
    {
        let site = format!("in `{caller}`: this call of `{callee}` is part of a cycle of several functions");
        assert!(text.contains(&site), "`{caller}` is not reported:\n{text}");
    }
    assert!(text.contains("recursions: 0 of 3 proven"), "{text}");
}

/// No function of `unproven.oof` halts for all inputs: every one must be reported, with why and how to prove it.
#[test]
fn loops_and_recursions_that_may_run_forever_are_reported() {
    let text = report("unproven.oof");
    for function in ADVERSARIAL {
        let site = format!("in `{function}`: this ");
        assert!(text.contains(&site), "`{function}` is not reported:\n{text}");
    }
    assert!(text.contains("loops: 0 of 9 proven"), "{text}");
    assert!(text.contains("recursions: 0 of 2 proven"), "{text}");
    assert!(text.contains("  Why: ") && text.contains("  How to prove it: "), "{text}");
    assert!(text.contains("in `main`: calls `a1_push_while_iterating`, which is not proven to halt"), "{text}");
}

/// With `--halts=all` each of them is an error of its own; `main`, which only calls them, is not one more.
#[test]
fn every_adversarial_function_is_an_error_where_all_must_halt() {
    let text = errors("unproven.oof", &["--halts=all"]);
    for function in ADVERSARIAL {
        let error = format!("error: `{function}` must halt (`halts = \"all\"`), but it is not proven to halt");
        assert!(text.contains(&error), "`{function}` is not an error:\n{text}");
    }
    assert_eq!(text.matches("error: ").count(), ADVERSARIAL.len(), "{text}");
}

/// Proven `@halts` functions, a `never` function that exits, a `@halts` function pointer, foreign functions and
/// `@diverges` functions are accepted; the report counts what is declared.
#[test]
fn declarations_that_hold_are_accepted() {
    let text = report("declared.oof");
    assert!(text.contains("1 of type `never`, 2 declared `@diverges`"), "{text}");
    // the `never` function that exits is proven like any other
    assert!(!text.contains("in `stop`"), "{text}");
    // no advice in a function that says it may run forever
    let shown = advice("declared.oof", &[]);
    assert!(!shown.contains("Advice"), "{shown}");
}

/// The functions of `never` in the traits of a program are called with no value, since there is none: they never run, and
/// are no endless loops.
#[test]
fn functions_that_no_value_exists_for_are_proven() {
    let shown = advice("../programs/traits_of_never.oof", &["--halts=all"]);
    assert!(!shown.contains("never::"), "{shown}");
}

/// A `@halts` function with a loop that is not proven, or that calls a function that is not proven, declared
/// `@diverges` or endless, is an error that names the site, the declaration and the chain of calls.
#[test]
fn halts_functions_that_are_not_proven_are_errors() {
    let text = errors("halts_broken.oof", &[]);
    assert_eq!(text.matches("is declared `@halts`, but it is not proven to halt").count(), 5, "{text}");
    for part in [
        "note: `@halts` is declared here",
        "note: this loop is not proven to end: its condition compares values that do not count",
        "note: `bound` changes here",
        "note: `calls_unproven` calls `through` here, which is not proven to halt",
        "note: `through` calls `search` here, which is not proven to halt",
        "note: in `search`: this loop is not proven to end",
        "note: this calls `spin`, which may run forever",
        "note: `spin` is declared `@diverges` here",
        "note: `calls_endless` calls `serve` here, which never returns",
        "note: this calls `pause`, which may run forever",
        "note: hint: ",
    ] {
        assert!(text.contains(part), "missing `{part}`:\n{text}");
    }
}

#[test]
fn halts_and_diverges_exclude_each_other() {
    let text = errors("halts_and_diverges.oof", &[]);
    assert!(text.contains("error: a function cannot be declared both `@halts` and `@diverges`"), "{text}");
}

#[test]
fn a_halts_function_calls_only_through_halts_pointers() {
    let text = errors("halts_pointer.oof", &[]);
    assert!(text.contains("error: this function is declared `@halts`, but the function pointer it calls is not"), "{text}");
    assert!(text.contains("hint: declare the pointer's type as `@halts fn u32 (u32)`"), "{text}");
}

/// A pointer of a `@halts` type may hold a function that calls back: the cycle through the pointer is found
/// whether or not the call is resolved (here it has too many targets, and `--hbc=full` resolves none).
#[test]
fn a_cycle_through_a_halts_pointer_is_an_error() {
    for flags in [&[][..], &["--hbc=full"]] {
        let text = errors("halts_pointer_cycle.oof", flags);
        assert!(text.contains("error: `run` is declared `@halts`, but it is not proven to halt"), "{text}");
        assert!(text.contains("this call through a function pointer may come back to this function"), "{text}");
    }
}

/// A task counts for the function that starts it; a function that joins a future it was given waits for a task
/// that nothing it calls started.
#[test]
fn joining_a_future_from_outside_is_an_error_under_halts() {
    let text = errors("halts_foreign_join.oof", &[]);
    assert!(text.contains("error: `wait` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this waits for a task that this function did not start"), "{text}");
}

/// The default: a note per site of a function that declares nothing, at the call of a function that runs forever
/// on purpose, and at a `@diverges` that is not needed; each explains why and how. `--halts=off` is silent.
#[test]
fn the_default_is_advice() {
    let text = advice("advice.oof", &[]);
    for part in [
        "Advice: this loop is not proven to end: its condition compares values that do not count",
        "`i` changes here",
        "Advice: this calls `spin`, which may run forever",
        "`spin` is declared `@diverges` here",
        "Advice: `careful` is declared `@diverges`, but it is proven to halt",
        "Help: ",
        "every function is expected to halt: declare `search` `@diverges` if it may run forever",
    ] {
        assert!(text.contains(part), "missing `{part}`:\n{text}");
    }
    // no advice inside the function that says it may run forever
    assert!(!text.contains("this loop has no exit"), "{text}");
    assert!(!advice("advice.oof", &["--halts=off"]).contains("Advice"));
}

/// `--halts=all`: the sites of the program's functions are errors, and its foreign functions must say whether
/// they return.
#[test]
fn all_makes_the_advice_errors_and_foreign_functions_strict() {
    let text = errors("advice.oof", &["--halts=all"]);
    assert!(text.contains("error: the foreign function `getchar` says neither `@halts` nor `@diverges`"), "{text}");
    assert!(text.contains("error: `search` must halt (`halts = \"all\"`), but it is not proven to halt"), "{text}");
    assert!(text.contains("error: `waits` must halt"), "{text}");
    assert!(text.contains("error: `main` must halt"), "{text}");
    assert!(!text.contains("error: `spin`") && !text.contains("error: `careful`"), "{text}");
    let unknown = check("advice.oof", &["--halts=strict"]);
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("unknown mode in `--halts=strict`"));
}

/// Steps of unknown positive size, saturating steps towards a strict bound, halving, doubling, `!=` between
/// ordered values, a counter plus a constant, a counting conjunct in any place, two sides that approach each other and
/// a wrapping step that cannot wrap are measures. Doubling by a saturating addition
/// from 8 (`index_slots`) is one too: the range analysis clamps `slots +| slots` to the type, so `slots` stays at
/// least 8 and every step adds at least 8 until it saturates at the maximum, which ends `slots < members`.
#[test]
fn measures_from_the_range_analysis_are_proven() {
    let text = report("ranges.oof");
    assert!(text.contains("program: 20 of 20 proven"), "{text}");
    assert!(text.contains("loops: 18 of 18 proven (18 counting)"), "{text}");
    assert!(!text.contains("in `index_slots`"), "{text}");
}

/// A step that may be 0, a saturating step under an inclusive bound, halving above a negative bound, a divisor
/// that may be 1, `!=` without an order, a disjunct, a moving bound, doubling from 0 and draining to an inclusive bound are
/// none; neither are sides of a comparison that do not stay ahead of the counter: a wrapping square, a multiple by a factor
/// that may be 0 or negative, a sum or difference of signed numbers, and a quotient of a growing number. Two sides that
/// move are a measure only if they approach each other in every round, and a part of the condition only if the loop
/// cannot go on without it.
#[test]
fn steps_that_may_stall_are_not_measures() {
    let text = report("ranges_unproven.oof");
    for function in [
        "b1_saturates_at_inclusive_bound",
        "b2_step_may_be_zero",
        "b3_halving_above_negative_bound",
        "b4_divisor_may_be_one",
        "b5_unordered_ne",
        "b6_disjunct",
        "b7_bound_moves",
        "b8_saturates_at_zero",
        "b9_doubling_zero",
        "b10_drains_to_inclusive_bound",
        "b11_wrapping_square",
        "b12_factor_may_be_zero",
        "b13_signed_sum",
        "b14_signed_multiple",
        "b15_square_stalls",
        "b16_dividend_moves",
        "b17_signed_difference",
        "b18_chase",
        "b19_no_step_on_one_path",
        "b20_side_resets",
        "b21_both_stall",
        "b22_or_inside_and",
        "b23_wraps_at_inclusive_bound",
        "b24_stale_condition",
    ] {
        let site = format!("in `{function}`: this loop is not proven to end");
        assert!(text.contains(&site), "`{function}` is not reported:\n{text}");
    }
    assert!(text.contains("loops: 0 of 24 proven"), "{text}");
}

/// A thread's end runs the destructors of its `@tls` globals, and the end of the program those of all globals: the
/// task start and `main` wait for them.
#[test]
fn destructors_at_a_threads_end_are_calls() {
    let text = errors("tls_destructor.oof", &[]);
    assert!(text.contains("error: `run` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("`run` calls `Spin::drop` here, which is not proven to halt"), "{text}");
    let text = errors("exit_destructor.oof", &[]);
    assert!(text.contains("error: `main` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("`main` calls `Spin::drop` here"), "{text}");
}

/// A wait for a lock ends only once its holders leave their critical sections: every function that may hold the
/// storage must be proven to halt.
#[test]
fn a_lock_whose_holder_may_not_halt_is_an_error_under_halts() {
    let text = errors("lock_holder.oof", &[]);
    assert!(text.contains("error: `get` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this waits for a lock that `hold` may hold, which is not proven to halt"), "{text}");
    let out = check("lock_holder_halts.oof", &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// Without the ownership checks a structure may be a cycle: a walk along links is no longer proven.
#[test]
fn walks_are_not_proven_without_cycle_checks() {
    assert!(report("walk_without_cycle_checks.oof").contains("loops: 1 of 1 proven"));
    let out = check("walk_without_cycle_checks.oof", &["--report=termination", "--no-cycle-checks"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("in `length`: this loop is not proven to end: it follows a structure"), "{text}");
    assert!(text.contains("loops: 0 of 1 proven"), "{text}");
}

/// A function that waits for input halts only once the input arrives: `@halts` rejects it and points to
/// `@halts(input)`, which accepts it, as does `halts = "all"`; another argument is an error.
#[test]
fn waits_for_input_need_halts_input() {
    let text = errors("halts_input.oof", &[]);
    assert!(text.contains("error: `one_read` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this calls `sys::oofrt_console_read`, which waits for input"), "{text}");
    assert!(text.contains("hint: if `one_read` may wait for input, declare it `@halts(input)`"), "{text}");
    assert!(!text.contains("`two_reads` is declared"), "{text}");
    assert!(!text.contains("`one_read_once_input_arrives` is declared"), "{text}");
    let text = errors("halts_input_argument.oof", &[]);
    assert!(text.contains("error: `@halts` takes no arguments other than `input`"), "{text}");
}

/// A loop that ends by what a read returns waits for input, also through functions that only wait (`read_line`):
/// `@halts(input)` and `halts = "all"` accept it, `@halts` rejects it with what the loop waits for.
#[test]
fn loops_that_input_ends_wait_for_input() {
    let text = errors("input_loops.oof", &[]);
    assert!(text.contains("error: `lines_now` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this loop ends by what `io::Reader::read_line` returns, which waits for input"), "{text}");
    assert!(text.contains("hint: declare this function `@halts(input)` instead of `@halts`"), "{text}");
    for accepted in ["count_lines", "count_reads"] {
        assert!(!text.contains(&format!("`{accepted}` is declared")), "{text}");
    }
    let text = errors("input_loops.oof", &["--halts=all"]);
    assert!(!text.contains("`count_lines`") && !text.contains("`count_reads`") && !text.contains("`main`"), "{text}");
}

/// The error of a `@halts` function that waits for input points to `@halts(input)`: the calls of functions that only
/// wait say so, and the hint to prove them is left out, since nothing in them can be proven.
#[test]
fn a_halts_error_on_a_wait_points_to_halts_input() {
    let text = errors("input_loops.oof", &[]);
    assert!(text.contains("`lines_now` calls `io::Reader::read_line` here, which waits for input"), "{text}");
    assert!(!text.contains("prove the functions it calls"), "{text}");
    let text = errors("halts_input.oof", &[]);
    assert!(text.contains("`one_read` calls `io::Reader::read` here, which waits for input"), "{text}");
    assert!(text.contains("hint: if `one_read` may wait for input, declare it `@halts(input)`"), "{text}");
    assert!(!text.contains("prove the functions it calls"), "{text}");
}

/// `@halts(input)` is checked without any `@halts` in the program: a loop that no input ends is an error.
#[test]
fn halts_input_alone_is_checked() {
    let text = errors("halts_input_unproven.oof", &[]);
    assert!(text.contains("error: `collatz` is declared `@halts(input)`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this loop is not proven to end"), "{text}");
}

/// A function used as a value may be called by any foreign call once the program hands raw pointers to foreign code:
/// a cycle through it is found even when the address travels as an integer, from another function.
#[test]
fn a_callback_from_foreign_code_closes_a_cycle() {
    let text = errors("foreign_callback.oof", &[]);
    assert!(text.contains("error: `sorter` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this calls the foreign function `qsort`, which may call back into this function"), "{text}");
    // the address is taken in another function than the one that hands it over
    let text = errors("foreign_callback_elsewhere.oof", &[]);
    assert!(text.contains("this calls the foreign function `qsort`, which may call back into this function"), "{text}");
    // the program writes the function into a variable of the C library
    let text = errors("foreign_callback_written.oof", &[]);
    assert!(text.contains("this calls the foreign function `fire`, which may call back into this function"), "{text}");
}

/// The globals are initialized around the threads: the shared ones before `main`, the `@tls` ones in every thread.
#[test]
fn initializers_of_globals_are_calls() {
    let text = errors("global_initializer.oof", &[]);
    assert!(text.contains("error: `main` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("`main` initializes `G` here, which is not proven to halt"), "{text}");
    let text = errors("tls_initializer.oof", &[]);
    assert!(text.contains("`run` initializes `T` here, which is not proven to halt"), "{text}");
    // also further down a chain of calls
    let text = errors("initializer_chain.oof", &[]);
    assert!(text.contains("`main` initializes `G` here, which is not proven to halt"), "{text}");
    assert!(text.contains("`h` initializes `T` here, which is not proven to halt"), "{text}");
}

/// Waiting for a child process or polling without a timeout waits for another process.
#[test]
fn waits_for_other_processes_need_halts_input() {
    let text = errors("waits_for_processes.oof", &[]);
    assert!(text.contains("error: `run_child` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this calls `sys::oofsal_wait`, which waits for input or for another process"), "{text}");
    assert!(text.contains("error: `poll_forever` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this calls `sys::oofsal_net_poll`, which waits for input or for another process"), "{text}");
    let text = errors("unix_connect.oof", &[]);
    assert!(text.contains("error: `flood` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("this calls `sys::oofsal_net_connect_unix`, which waits for input"), "{text}");
}

/// `@halts` on a trait member: every implementation must be proven (the error names the member), a generic `@halts`
/// function relies on the member at its calls through the bound, and without `@halts` on the member each instance is
/// checked through the body it calls.
#[test]
fn halts_trait_members_bind_their_implementations() {
    let text = errors("trait_halts.oof", &[]);
    assert!(text.contains("error: `A::size` implements `Size::size`, which is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("note: `Size::size` is declared `@halts` here"), "{text}");
    assert!(!text.contains("`total[A]` is declared `@halts`"), "{text}");
    assert!(!text.contains("`B::size`"), "{text}");
    assert!(text.contains("error: `W[u8]::size` implements `Size::size`, which is declared `@halts`"), "{text}");
    assert!(text.contains("error: `plain_total[A]` is declared `@halts`, but it is not proven to halt"), "{text}");
    assert!(text.contains("note: `plain_total[A]` calls `A::plain` here, which is not proven to halt"), "{text}");
    let text = errors("trait_halts_diverges.oof", &[]);
    assert!(text.contains("error: `S::step` cannot be declared `@diverges`: it implements `Step::step`, which is declared `@halts`"), "{text}");
    let text = errors("trait_halts_input.oof", &[]);
    assert!(text.contains("error: `A::rd` cannot be declared `@halts(input)`: it implements `Rd::rd`, which is declared `@halts`"), "{text}");
    assert!(text.contains("note: `Rd::rd` is declared `@halts` here"), "{text}");
    assert!(!text.contains("but it is not proven to halt"), "{text}");
    let text = report("trait_halts_proven.oof");
    assert!(text.contains("program: 5 of 5 proven"), "{text}");
}

/// `--report=termination-json`: the functions with their status and declaration, every site with a stable `kind`,
/// the calls that pass a missing proof on, and the counts, as in the text report.
#[test]
fn the_termination_report_as_json() {
    let out = check("unproven.oof", &["--report=termination-json"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("the report is JSON");
    let functions = report["functions"].as_array().unwrap();
    let wrapping = functions.iter().find(|f| f["item"] == "a11_wrapping").expect("a11_wrapping is listed");
    assert_eq!((&wrapping["group"], &wrapping["status"]), (&"program".into(), &"not_proven".into()), "{wrapping}");
    let sites = report["sites"].as_array().unwrap();
    for function in ADVERSARIAL {
        assert!(sites.iter().any(|s| s["item"] == function), "`{function}` has no site: {report:#}");
    }
    let site = sites.iter().find(|s| s["item"] == "a1_push_while_iterating").unwrap();
    for key in ["location", "kind", "what", "why", "how"] {
        assert!(site[key].is_string(), "`{key}` of {site}");
    }
    assert!(sites.iter().all(|s| s["kind"].as_str().is_some_and(|k| k.chars().all(|c| c.is_ascii_lowercase() || c == '_'))));
    let calls = report["calls"].as_array().unwrap();
    assert!(calls.iter().any(|c| c["item"] == "main" && c["callee"] == "a1_push_while_iterating" && c["callee_status"] == "not_proven"), "{report:#}");
    let summary = &report["summary"];
    assert_eq!(summary["loops"], 9, "{summary}");
    assert_eq!(summary["loops_proven"], serde_json::json!({}), "{summary}");
    assert_eq!(summary["recursions"]["total"], 2, "{summary}");
    assert_eq!(summary["groups"]["program"]["proven"], 0, "{summary}");
    // a declaration, also one by a trait member
    let out = check("trait_halts_proven.oof", &["--report=termination-json"]);
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("the report is JSON");
    let size = report["functions"].as_array().unwrap().iter().find(|f| f["item"] == "A::size").unwrap().clone();
    assert_eq!((&size["declared"], &size["trait_member"], &size["status"]), (&"halts".into(), &"Size::size".into(), &"proven".into()), "{size}");
}
