//! The report as source excerpts (`--report`, unless `--diagnostics=plain`): an advice per check at its site, with
//! the bookkeeping it needs as labelled locations in excerpts below the check's own (D133), and its explanation as
//! notes (what is checked, why it can't be proven, how to remove it); entries without a check (unsafe contexts,
//! blocking operations) get an advice of their own. The [summary](super::text::summary) follows.
//!
//! ```text
//! Advice: runtime check L0001 in `Node::append`: overwriting `curr.next` destroys the `Node` it holds, and the
//!         compiler cannot prove that no link still points into it
//!     ╭─[ append.oof:27:9 ]
//!     │
//!  27 │         curr.next = new Node(value, none, curr)
//!     │         ───────────────────┬───────────────────
//!     │                            ╰───────────────────── lifetime check
//!     │
//!     ├─[ append.oof:22:30 ]
//!     │
//!  22 │         mut &mut Node curr = this
//!     │                              ──┬─
//!     │                                ╰─── counts the link stored in `curr` so that the check in line 27 can see it (l0001)
//!     │
//!     │ Note 1: What is checked: before the value is destroyed, the program checks at run time that no link ..
//!     │ Note 2: Why it can't be proven: the field `Node.prev` can hold links into a `Node`, and ..
//!     │ Note 3: Why the old value may not be `none`: the compiler knows that `curr.next` is `none` only after ..
//!     │ Note 4: How to remove it: clear the links into the object before it is destroyed ..
//! ────╯
//!
//! 1 check (with 1 bookkeeping operation), 0 unsafe in 1 function
//! ```

use super::{group_note, groups, site_label, text};
use crate::datastructures::instrumentation::Report;
use crate::utils::diag::pretty::Renderer;

/// The report with an excerpt per group (a check with the bookkeeping it needs, or an entry on its own), rendered by
/// `renderer` (a renderer of the program the report is about).
pub fn render(report: &Report, renderer: &mut Renderer) -> String {
    entries(report, renderer) + &text::summary(&report.summary)
}

/// [`render`] without the summary.
pub fn entries(report: &Report, renderer: &mut Renderer) -> String {
    let mut s = String::new();
    for g in groups::groups(report) {
        let (module, span) = g.head.site;
        // the short label under the excerpt; the message names the operation in full
        let note = group_note(&g).label(module, span, site_label(g.head));
        s.push_str(&renderer.render(&note));
        s.push('\n');
    }
    text::solver_proven(&mut s, &report.solver_proven);
    s
}
