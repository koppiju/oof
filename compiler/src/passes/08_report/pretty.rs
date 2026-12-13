//! The report as source excerpts (`--report`, unless `--diagnostics=plain`): an advice per check at its site, with
//! the bookkeeping it needs as labelled locations in excerpts below the check's own (D133), what it checks, why it
//! is needed, why it is not proven and the hints as notes and help; entries without a check (unsafe contexts,
//! blocking operations) get an advice of their own. The [summary](super::text::summary) follows.
//!
//! ```text
//! Advice: runtime lifetime check L0001 remains in `Node::append`: overwriting `curr.next` destroys its old value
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
//!     │ Note 1: checks: that no link still points into the value when it is destroyed
//!     │ Note 2: needed because: links stored in `Node.prev` fields may point into a `Node`
//!     │ Note 3: not proven: the compiler cannot show that `curr.next` is `none` here (..)
//! ────╯
//!
//! 1 check (with 1 bookkeeping operation), 0 unsafe in 1 function
//! ```

use super::{group_note, groups, text, what_entry};
use crate::datastructures::instrumentation::Report;
use crate::utils::diag::pretty::Renderer;

/// The report with an excerpt per group (a check with the bookkeeping it needs, or an entry on its own), rendered by
/// `renderer` (a renderer of the program the report is about).
pub fn render(report: &Report, renderer: &mut Renderer) -> String {
    let mut s = String::new();
    for g in groups::groups(report) {
        let (module, span) = g.head.site;
        // the short label under the excerpt; the message names the operation in full
        let note = group_note(&g).label(module, span, what_entry(g.head));
        s.push_str(&renderer.render(&note));
        s.push('\n');
    }
    s.push_str(&text::summary(&report.summary));
    s
}
