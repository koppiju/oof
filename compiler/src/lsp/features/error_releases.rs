//! The values given up by error-path destructors (`@implicit(on_error)`, book: `errors.md`, "Error-path
//! destructors") where error exits leave their functions: an inlay hint after each exit that gives something up, and
//! a hover section at the exit. They are hidden calls (a close, possibly a wait), so the editor shows them although
//! they are no runtime checks. They come from the back end (drop elaboration), like the remaining runtime operations.

use lsp_types::{InlayHint, InlayHintKind, InlayHintLabel, InlayHintTooltip, Range};

use crate::datastructures::ir::mir::ErrorRelease;
use crate::datastructures::span::Span;

use super::FileView;

impl FileView<'_> {
    /// The inlay hints of the error exits of this file that lie in `range`: the calls the exit makes after it,
    /// `on error: c->drop(), tx->abort()`, with the methods as the tooltip.
    pub(super) fn error_release_hints(&self, range: Range) -> Vec<InlayHint> {
        self.exits()
            .into_iter()
            .filter_map(|(span, releases)| {
                let at = self.range(span)?.end;
                (range.start <= at && at <= range.end).then(|| InlayHint {
                    position: at,
                    label: InlayHintLabel::String(format!("on error: {}", calls(&releases))),
                    kind: None::<InlayHintKind>,
                    text_edits: None,
                    tooltip: Some(InlayHintTooltip::String(explanation(&releases))),
                    padding_left: Some(true),
                    padding_right: None,
                    data: None,
                })
            })
            .collect()
    }

    /// The hover section of the error exit at `offset`, if it gives values up, with the span of the exit.
    pub(super) fn error_release_at(&self, offset: usize) -> Option<(String, Span)> {
        let (span, releases) = self.exits().into_iter().find(|(s, _)| s.lo <= offset && offset <= s.hi)?;
        Some((explanation(&releases), span))
    }

    /// The error exits of this file that give values up, in source order, with what each one gives up.
    fn exits(&self) -> Vec<(Span, Vec<&ErrorRelease>)> {
        let mut exits: Vec<(Span, Vec<&ErrorRelease>)> = Vec::new();
        for r in self.analysis.error_releases.iter().filter(|r| r.module == self.module) {
            match exits.iter_mut().find(|(s, _)| *s == r.span) {
                Some((_, rs)) => rs.push(r),
                None => exits.push((r.span, vec![r])),
            }
        }
        exits.sort_by_key(|(s, _)| (s.lo, s.hi));
        exits
    }
}

/// `c->drop(), tx->abort()`: the calls that give the values up.
fn calls(releases: &[&ErrorRelease]) -> String {
    releases.iter().map(|r| r.call()).collect::<Vec<_>>().join(", ")
}

/// What the exit does if it is taken, one line per value.
fn explanation(releases: &[&ErrorRelease]) -> String {
    let lines: Vec<String> =
        releases.iter().map(|r| format!("- {} by `{}` (`{}`)", r.value, r.call(), r.destructor)).collect();
    format!(
        "**error exit**: if the function fails here, the error-path destructors (`@implicit(on_error)`) give up\n{}",
        lines.join("\n")
    )
}
