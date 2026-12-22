//! Text form of the report (`--report --diagnostics=plain`), grouped by check (D133).
//!
//! ```text
//! Node::append (append.oof:21)
//!   L0001  check           lifetime        append.oof:27:9
//!          overwriting `curr.next` destroys the `Node` it holds, and the compiler cannot prove that no link ..
//!          What is checked: before the value is destroyed, the program checks at run time that no link ..
//!          Why it can't be proven: the field `Node.prev` can hold links into a `Node`, and ..
//!          Why the old value may not be `none`: the compiler knows that `curr.next` is `none` only after ..
//!          How to remove it: clear the links into the object before it is destroyed, ..
//!          Needs: l0001  append.oof:22:30 counts the link stored in `curr` so that the check in line 27 can see it
//!
//! 1 check (with 1 bookkeeping operation), 0 unsafe in 1 function
//! ```
//!
//! The checks erased because an earlier check subsumes them are listed before the summary, with that check:
//!
//! ```text
//! erased by subsumption
//!   A0004  erased          add             a.oof:4:5: subsumed by the check A0002 at a.oof:3:5
//! ```
//!
//! The conditions that only the solver proved (D216) follow, one line each with the function that must satisfy them:
//!
//! ```text
//! proven by the solver (z3)
//!   area            a.oof:7:12: the precondition `w * h <= 10000` of `fill`
//! ```
//!
//! The checks of `assume` statements are written by the program (D157), so they are listed only with `--report=all`,
//! as checks of kind `check (assumed)`; the summary then counts them among the checks (`3 checks (1 assumed, with ..)`):
//!
//! ```text
//! main (a.oof:3)
//!   S0001  check (assumed) condition       a.oof:4:5
//!          the program assumes `n > 0`, and checks it at run time
//! ```
//!
//! The further arithmetic checks of a function follow its first one, one line each (`--report=all` lists each with
//! its explanation):
//!
//! ```text
//! checksum (a.oof:10)
//!   V0001  check           arithmetic      a.oof:12:25
//!          `h * 31` may overflow, and the compiler cannot prove that the result fits in `u32`
//!          ..
//!          Also: V0002  a.oof:12:25     `h * 31 + id` may overflow, and the compiler cannot prove that ..
//!          Details of the further arithmetic checks: --report=all
//! ```
//!
//! Checks that state an invariant of a data structure rather than a gap of the analysis (D187: a removal of an object
//! that links stored in other objects may point to) are of kind `check (invariant)`, counted the same way
//! (`3 checks (1 invariant, with ..)`).

use std::fmt::Write as _;

use super::{ARITHMETIC_DETAILS, entry_ref, groups, wording};
use crate::datastructures::instrumentation::{Report, ReportEntry, ReportSolverProof, ReportSummary, SubsumedCheck};

/// The text form of `report`: the groups (D133) by item — each check with its headline sentence, what it checks,
/// why it is not proven, hints, and the bookkeeping it needs — followed by the [`summary`].
pub fn render(report: &Report) -> String {
    let mut s = String::new();
    let groups = groups::groups(report);
    for item in &report.items {
        let mut in_item = groups.iter().filter(|g| g.item == item.item).peekable();
        if in_item.peek().is_none() {
            continue;
        }
        let _ = writeln!(s, "{} ({})", item.item, item.location);
        for g in in_item {
            entry(&mut s, g.head);
            for (item, b) in &g.bookkeeping {
                let id = entry_ref(item, g.item, b);
                let _ = writeln!(s, "         Needs: {id:<6} {:<15} {}", b.location, wording::purpose(b, g.head));
            }
            for a in &g.arithmetic {
                let _ = writeln!(s, "         Also: {:<6} {:<15} {}", a.id, a.location, a.message);
            }
            if !g.arithmetic.is_empty() {
                let _ = writeln!(s, "         {ARITHMETIC_DETAILS}");
            }
        }
        s.push('\n');
    }
    subsumed(&mut s, &report.subsumed);
    solver_proven(&mut s, &report.solver_proven);
    s.push_str(&summary(&report.summary));
    s
}

/// The checks erased by subsumption, one line each with the check that subsumes it (nothing if there are none).
fn subsumed(s: &mut String, checks: &[SubsumedCheck]) {
    if checks.is_empty() {
        return;
    }
    s.push_str("erased by subsumption\n");
    for c in checks {
        let _ = writeln!(
            s,
            "  {:<6} erased          {:<15} {}: subsumed by the check {} at {}",
            c.id, c.item, c.location, c.by, c.by_location
        );
    }
    s.push('\n');
}

/// The conditions proven by the solver, one line each (nothing if there are none): they are no runtime operations,
/// but their proofs rely on the solver (D216).
pub(super) fn solver_proven(s: &mut String, proofs: &[ReportSolverProof]) {
    if proofs.is_empty() {
        return;
    }
    s.push_str("proven by the solver (z3)\n");
    for p in proofs {
        let _ = writeln!(s, "  {:<15} {}: {}", p.item, p.location, p.condition);
    }
    s.push('\n');
}

/// The lines of one entry: its headline sentence, the explanation and the hints.
fn entry(s: &mut String, e: &ReportEntry) {
    let _ = writeln!(s, "  {:<6} {:<15} {:<15} {}", e.id, e.kind.name(), e.category, e.location);
    let _ = writeln!(s, "         {}", e.message);
    for n in &e.explanation {
        let _ = writeln!(s, "         {n}");
    }
    for h in &e.hints {
        let _ = writeln!(s, "         {}", wording::how_to_remove(h));
    }
    if let Some(l) = &e.inside {
        let _ = writeln!(s, "         Inside: `{}` at {}", l.item, l.location);
    }
    for c in &e.called_at {
        let _ = writeln!(s, "         Called at: {} `{}`", c.location, c.code);
    }
    for c in &e.links_from {
        let _ = writeln!(s, "         Link from: {} `{}`: {}", c.location, c.code, c.what);
    }
}

/// The summary of the report, ending with a newline: the remaining operations by kind (the checks by category), the
/// functions they are listed in, and how many of all runtime operations the analysis eliminated (one sentence for
/// every kind, so the numbers add up: the operations that remain are the listed checks, bookkeeping operations,
/// tests and blocking operations):
/// `2 checks (1 relocation, 1 stack), 0 bookkeeping operations, 0 unsafe contexts, in 1 function; 44 of 46 runtime
/// operations eliminated statically`.
pub fn summary(sum: &ReportSummary) -> String {
    let optional = |n: usize, one: &str, many: &str| if n == 0 { String::new() } else { format!(", {}", plural(n, one, many)) };
    let mode = if sum.mode == "full" { " [full instrumentation]" } else { "" };
    format!(
        "{}{}, {}, {}{}{}, in {}; {} of {} runtime operations eliminated statically{mode}{}\n",
        plural(sum.checks, "check", "checks"),
        breakdown(sum),
        plural(sum.bookkeeping, "bookkeeping operation", "bookkeeping operations") + &explicit_note(sum),
        plural(sum.unsafe_contexts, "unsafe context", "unsafe contexts"),
        optional(sum.blocking, "blocking operation", "blocking operations"),
        optional(sum.tests, "test", "tests"),
        plural(sum.functions, "function", "functions"),
        sum.eliminated,
        sum.instrumented,
        disabled_note(sum) + &locks_note(sum) + &solver_note(sum) + &frames_note(sum),
    )
}

/// `; 1 stack check left out by the depth of its recursion, assuming ..` if a report of `oofc check` relies on frame
/// sizes, else empty.
fn frames_note(sum: &ReportSummary) -> String {
    match sum.stack_checks_assuming_frames {
        0 => String::new(),
        n => format!(
            "; {} left out by the depth of {}, assuming a C compiler that reports frame sizes (GCC 10 or later; a \
             build with another, e.g. clang, keeps {})",
            plural(n, "stack check", "stack checks"),
            if n == 1 { "its recursion" } else { "their recursions" },
            if n == 1 { "it" } else { "them" },
        ),
    }
}

/// `; 2 conditions and 1 check proven by the solver` if the solver proved any, else empty.
fn solver_note(sum: &ReportSummary) -> String {
    let conditions = sum.solver_proven - sum.solver_proven_checks;
    let checks = sum.solver_proven_checks;
    let proven = match (conditions, checks) {
        (0, 0) => return String::new(),
        (n, 0) => plural(n, "condition", "conditions"),
        (0, k) => plural(k, "check", "checks"),
        (n, k) => format!("{} and {}", plural(n, "condition", "conditions"), plural(k, "check", "checks")),
    };
    format!("; {proven} proven by the solver")
}

/// ` (+5 for explicit operations, see --report=all)`: the bookkeeping of the operations the program writes itself
/// that remains although the report does not list it; empty if there is none.
fn explicit_note(sum: &ReportSummary) -> String {
    match sum.explicit_bookkeeping {
        0 => String::new(),
        n => format!(" (+{n} for explicit operations, see --report=all)"),
    }
}

/// `1 check`, `2 checks`.
fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

/// ` (2 lifetime, 1 stack; 1 assumed, 1 invariant)`: the checks by category, then how many are checks of `assume`
/// statements and checks that state an invariant of a data structure (D187); empty without checks.
fn breakdown(sum: &ReportSummary) -> String {
    let categories: Vec<String> = sum.by_category.iter().map(|(c, n)| format!("{n} {c}")).collect();
    let mut kinds = Vec::new();
    if sum.assumed > 0 {
        kinds.push(format!("{} assumed", sum.assumed));
    }
    if sum.invariant > 0 {
        kinds.push(plural(sum.invariant, "invariant", "invariants"));
    }
    let parts: Vec<String> = [categories.join(", "), kinds.join(", ")].into_iter().filter(|p| !p.is_empty()).collect();
    if parts.is_empty() { String::new() } else { format!(" ({})", parts.join("; ")) }
}

/// `; locks: 3 `lock` blocks: 2 never contended (no lock), 1 atomic, 0 acquire a lock` if the report covers the
/// operations the program writes itself and the program has `lock` blocks on shared-mutable storage, else empty.
pub fn locks_note(sum: &ReportSummary) -> String {
    match sum.locks {
        None => String::new(),
        Some(l) => format!(
            "; locks: {} `lock` {}: {} never contended (no lock), {} atomic, {} acquire a lock",
            l.blocks,
            if l.blocks == 1 { "block" } else { "blocks" },
            l.erased,
            l.atomic,
            l.kept
        ),
    }
}

/// `; N ownership cycle checks disabled ...` if `--no-cycle-checks` removed checks, else empty: appended to the
/// summary, because the removed checks are neither proven nor reported as entries.
pub fn disabled_note(sum: &ReportSummary) -> String {
    match sum.disabled_cycle_checks {
        0 => String::new(),
        d => format!(
            "; {d} ownership cycle {} disabled by --no-cycle-checks (ownership cycles are not detected and leak)",
            if d == 1 { "check" } else { "checks" }
        ),
    }
}
