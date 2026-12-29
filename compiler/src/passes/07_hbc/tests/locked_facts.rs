//! Facts about shared storage under hierarchical locks (D142): what a `lock` block reads under its lock stays known
//! until the block ends, also across the inner locks it takes, but never across the end of the block or the
//! acquisition of another root lock (analysis notes `locked-facts.md`).

use super::run;
use crate::datastructures::instrumentation::Verdict;
use crate::datastructures::ir::mir::RtKind;

/// The structs and the shared world of the tests; `main` spawns `reward` (the function under test).
const WORLD: &str = "struct Stats(u64 score)\nstruct Player([char] name, Stats stats)\nstruct World([Player] players)\n\
    sync World world = World([Player(\"ada\", Stats(0)), Player(\"bob\", Stats(0))])\n";
const MAIN: &str = "u8 main() {\n tasks := for i in 0..3usize { thread::spawn reward(i) }\n for t in tasks { t->join() }\n 0\n}\n";

/// The bounds verdicts of `reward` in the program with the body `body`.
fn reward(body: &str) -> Vec<Verdict> {
    let o = run(&format!("{WORLD}u0 reward(usize i) {{\n{body}\n}}\n{MAIN}"));
    assert!(o.errors().is_empty(), "{:?}", o.errors());
    o.verdicts("reward", RtKind::BoundsCheck)
}

fn residual(v: &[Verdict]) -> usize {
    v.iter().filter(|v| matches!(v, Verdict::Residual(_))).count()
}

/// The owner's form of the tour: the guard inside the inner read lock holds at the inner write lock on one player,
/// since no other task can resize the array the read lock holds; also for a loop over the length, and for several
/// inner blocks under one guard (the end of an inner block gives up only its own places).
#[test]
fn a_guard_inside_the_lock_block_proves_the_index() {
    let guarded = "lock world as frame w {\n lock w.players as frame ps {\n  if i < ps.len {\n   lock ps[i].stats as mut s { s.score += 10 }\n  }\n }\n}";
    let looped = "lock world as frame w {\n lock w.players as frame ps {\n  for j in 0..ps.len {\n   lock ps[j].stats as mut s { s.score += i as u64 }\n  }\n }\n}";
    let twice = "lock world as frame w {\n lock w.players as frame ps {\n  if i < ps.len {\n   lock ps[i].stats as mut s { s.score += 10 }\n   \
                 lock ps[i].stats as mut s { s.score += 1 }\n  }\n }\n}";
    for body in [guarded, looped, twice] {
        let v = reward(body);
        assert!(!v.is_empty() && residual(&v) == 0, "{body}: {v:?}");
    }
}

/// What may change between two lock blocks keeps its checks: a guard in one inner block and the index in a later one
/// (another task may pop meanwhile), the length read in an earlier root lock block, and a pop of the task itself
/// through an inner write lock in between.
#[test]
fn facts_do_not_cross_the_end_of_a_lock_block() {
    let later_inner = "lock world as frame w {\n mut ok := false\n lock w.players as ps { ok = i < ps.len }\n if ok {\n  \
                       lock w.players as frame ps { lock ps[i].stats as mut s { s.score += 10 } }\n }\n}";
    let later_root = "mut n := 0usize\nlock world as w { lock w.players as ps { n = ps.len } }\nif i < n {\n \
                      lock world as frame w { lock w.players as frame ps { lock ps[i].stats as mut s { s.score += 10 } } }\n}";
    let popped = "lock world as frame w {\n mut ok := false\n lock w.players as ps { ok = i < ps.len }\n \
                  lock w.players as mut ps { discard ps.pop() }\n if ok {\n  \
                  lock w.players as frame ps { lock ps[i].stats as mut s { s.score += 10 } }\n }\n}";
    let unguarded = "lock world as frame w {\n lock w.players as frame ps {\n  lock ps[i].stats as mut s { s.score += 10 }\n }\n}";
    for body in [later_inner, later_root, popped, unguarded] {
        assert_eq!(residual(&reward(body)), 1, "{body}");
    }
}
