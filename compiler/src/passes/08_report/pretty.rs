//! The report as source excerpts (`--report`, unless `--diagnostics=plain`): an advice per entry at the site of its
//! operation, with the reasons as notes and the hints as help, followed by the [summary](super::text::summary).
//!
//! ```text
//! Advice: runtime bounds check B0001 remains in `at`: index into `values`
//!     ╭─[ at.oof:17:33 ]
//!     │
//!  17 │ u32 at([]u32 values, usize i) { values[i] }
//!     │                                 ────┬────
//!     │                                     ╰────── bounds check
//!     │
//!     │ Help: iterate with `for x in a` or `for i in 0..a.len`, or index with constants
//!     │
//!     │ Note: reason: dynamic index — the index is computed at run time and not known to be smaller than the length
//! ────╯
//!
//! 1 entry (1 check, 0 bookkeeping, 0 assumptions) in 1 function
//! ```

use super::{entry_note, text};
use crate::datastructures::instrumentation::Report;
use crate::utils::diag::pretty::Renderer;

/// The report with an excerpt per entry, rendered by `renderer` (a renderer of the program the report is about).
pub fn render(report: &Report, renderer: &mut Renderer) -> String {
    let mut s = String::new();
    for item in &report.items {
        for e in &item.entries {
            let (module, span) = e.site;
            // the short label under the excerpt; the message names the operation in full
            let note = entry_note(&item.item, e).label(module, span, format!("{} {}", e.category, e.kind.name()));
            s.push_str(&renderer.render(&note));
            s.push('\n');
        }
    }
    s.push_str(&text::summary(&report.summary));
    s
}
