//! Text form of the report (`--report --diagnostics=plain`), grouped by check (D133).
//!
//! ```text
//! Node::append (append.oof:21)
//!   L0001  check           lifetime        append.oof:27:9
//!          overwriting `curr.next` destroys its old value
//!          checks:  that no link still points into the value when it is destroyed
//!          reason:  links stored in `Node.prev` fields may point into a `Node`
//!          unproven: the compiler cannot show that `curr.next` is `none` here (..)
//!          hint:    clear the links into the object before destroying it, ...
//!          needs:   l0001  append.oof:22:30 counts the link stored in `curr` so that the check in line 27 can see it
//!
//! 1 check (with 1 bookkeeping operation), 0 unsafe in 1 function
//! ```
//!
//! The checks of `assume` statements are written by the program (D157), so they are listed only with `--report=all`,
//! as checks of kind `check (assumed)`; the summary then counts them among the checks (`3 checks (1 assumed, with ..)`):
//!
//! ```text
//! main (a.oof:3)
//!   S0001  check (assumed) condition       a.oof:4:5
//!          assumption: `n > 0`
//! ```

use std::fmt::Write as _;

use super::{entry_ref, groups, wording};
use crate::datastructures::instrumentation::{Report, ReportEntry, ReportSummary};

/// The text form of `report`: the groups (D133) by item — each check with what it checks, why it is needed, why it
/// is not proven, hints, and the bookkeeping it needs — followed by the [`summary`].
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
                let _ = writeln!(s, "         needs:   {id:<6} {:<15} {}", b.location, wording::purpose(b, g.head));
            }
        }
        s.push('\n');
    }
    s.push_str(&summary(&report.summary));
    s
}

/// The lines of one entry.
fn entry(s: &mut String, e: &ReportEntry) {
    let _ = writeln!(s, "  {:<6} {:<15} {:<15} {}", e.id, e.kind.name(), e.category, e.location);
    let _ = writeln!(s, "         {}", e.operation);
    if let Some(what) = &e.checks {
        let _ = writeln!(s, "         checks:  {what}");
    }
    for r in &e.reasons {
        let _ = writeln!(s, "         reason:  {r}");
    }
    for u in &e.unproven {
        let _ = writeln!(s, "         unproven: {u}");
    }
    for h in &e.hints {
        let _ = writeln!(s, "         hint:    {h}");
    }
}

/// `1 check (with 3 bookkeeping operations), 0 unsafe in 1 function`, ending with a newline.
pub fn summary(sum: &ReportSummary) -> String {
    let plural = |n: usize, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
    let assumed = match sum.assumed {
        0 => String::new(),
        a => format!("{a} assumed, "),
    };
    let optional = |n: usize, one: &str, many: &str| if n == 0 { String::new() } else { format!(", {}", plural(n, one, many)) };
    format!(
        "{} ({assumed}with {}), {} unsafe{}{} in {}{}\n",
        plural(sum.checks, "check", "checks"),
        plural(sum.bookkeeping, "bookkeeping operation", "bookkeeping operations"),
        sum.unsafe_contexts,
        optional(sum.blocking, "blocking", "blocking"),
        optional(sum.tests, "test", "tests"),
        plural(sum.functions, "function", "functions"),
        disabled_note(sum),
    )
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
