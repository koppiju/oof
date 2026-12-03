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
//! The checks of `assume` statements are written by the program (D157), so they are listed only with `--report=all`,
//! as checks of kind `check (assumed)`; the summary then counts them among the checks (`3 checks (1 assumed, with ..)`):
//!
//! ```text
//! main (a.oof:3)
//!   S0001  check (assumed) condition       a.oof:4:5
//!          the program assumes `n > 0`, and checks it at run time
//! ```
//!
//! Checks that state an invariant of a data structure rather than a gap of the analysis (D187: a removal of an object
//! that links stored in other objects may point to) are of kind `check (invariant)`, counted the same way
//! (`3 checks (1 invariant, with ..)`).

use std::fmt::Write as _;

use super::{entry_ref, groups, wording};
use crate::datastructures::instrumentation::{Report, ReportEntry, ReportSummary, SubsumedCheck};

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
        }
        s.push('\n');
    }
    subsumed(&mut s, &report.subsumed);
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
}

/// `1 check (with 3 bookkeeping operations), 0 unsafe in 1 function`, ending with a newline.
pub fn summary(sum: &ReportSummary) -> String {
    let plural = |n: usize, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
    let assumed = kinds_of_checks(sum);
    let optional = |n: usize, one: &str, many: &str| if n == 0 { String::new() } else { format!(", {}", plural(n, one, many)) };
    format!(
        "{} ({assumed}with {}), {} unsafe{}{} in {}{}\n",
        plural(sum.checks, "check", "checks"),
        plural(sum.bookkeeping, "bookkeeping operation", "bookkeeping operations"),
        sum.unsafe_contexts,
        optional(sum.blocking, "blocking", "blocking"),
        optional(sum.tests, "test", "tests"),
        plural(sum.functions, "function", "functions"),
        disabled_note(sum) + &locks_note(sum),
    )
}

/// `1 assumed, 2 invariants, ` (the checks of `assume` statements and those that state an invariant of a data
/// structure, D187), or empty: the start of the parenthesis after the number of checks in both summaries.
pub fn kinds_of_checks(sum: &ReportSummary) -> String {
    let mut out = String::new();
    if sum.assumed > 0 {
        let _ = write!(out, "{} assumed, ", sum.assumed);
    }
    match sum.invariant {
        0 => {}
        1 => out.push_str("1 invariant, "),
        n => {
            let _ = write!(out, "{n} invariants, ");
        }
    }
    out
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

/// `; N ownership cycle checks disabled ...` if `--no-cycle-checks` removed checks, else empty: appended to both
/// summaries, because the removed checks are neither proven nor reported as entries.
pub fn disabled_note(sum: &ReportSummary) -> String {
    match sum.disabled_cycle_checks {
        0 => String::new(),
        d => format!(
            "; {d} ownership cycle {} disabled by --no-cycle-checks (ownership cycles are not detected and leak)",
            if d == 1 { "check" } else { "checks" }
        ),
    }
}
