//! Text form of the report (`--report`).
//!
//! ```text
//! List::remove (list.oof:40)
//!   L0001  check        lifetime        list.oof:52:5
//!          destroying `node` at the end of the scope
//!          reason:  stored link — 'Node.prev' links may point into 'Node'
//!          hint:    clear the stored links into the object before destroying it, ...
//!
//! 1 entry (1 check, 0 bookkeeping, 0 assumptions) in 1 function
//! ```

use std::fmt::Write as _;

use crate::datastructures::instrumentation::{Report, ReportSummary};

/// The text form of `report`: the entries grouped by item, followed by the [`summary`].
pub fn render(report: &Report) -> String {
    let mut s = String::new();
    for item in &report.items {
        let _ = writeln!(s, "{} ({})", item.item, item.location);
        for e in &item.entries {
            let _ = writeln!(s, "  {:<6} {:<12} {:<15} {}", e.id, e.kind.name(), e.category, e.location);
            let _ = writeln!(s, "         {}", e.operation);
            for r in &e.reasons {
                let _ = writeln!(s, "         reason:  {r}");
            }
            for h in &e.hints {
                let _ = writeln!(s, "         hint:    {h}");
            }
        }
        s.push('\n');
    }
    s.push_str(&summary(&report.summary));
    s
}

/// `1 entry (1 check, 0 bookkeeping, 0 assumptions) in 1 function`, ending with a newline.
pub fn summary(sum: &ReportSummary) -> String {
    let n = sum.checks + sum.bookkeeping + sum.assumptions + sum.blocking;
    let blocking = match sum.blocking {
        0 => String::new(),
        b => format!(", {b} blocking"),
    };
    let disabled = disabled_note(sum);
    format!(
        "{n} {} ({} {}, {} bookkeeping, {} {}{blocking}) in {} {}{disabled}\n",
        if n == 1 { "entry" } else { "entries" },
        sum.checks,
        if sum.checks == 1 { "check" } else { "checks" },
        sum.bookkeeping,
        sum.assumptions,
        if sum.assumptions == 1 { "assumption" } else { "assumptions" },
        sum.functions,
        if sum.functions == 1 { "function" } else { "functions" },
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
