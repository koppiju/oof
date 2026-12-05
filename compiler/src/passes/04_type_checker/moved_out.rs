//! Values that a pattern moved out of a place (D173, `docs/language-reference/src/expr/match.md#bindings`).
//!
//! `if some(e) = this.slots[i] { e.count += 1 }` moves the payload out of `this.slots[i]` into `e`, so a change of
//! `e` does not change the slot. When such a binding is changed, the place is what the program meant to change:
//!
//! - assigning to an immutable binding of this kind is an error whose hint matches a mutable link instead
//!   (`if some(e) = &mut this.slots[i]`), never `mut e`, which would only make the lost change compile;
//! - a `mut` binding of this kind that is only assigned to (its value or parts, never read, moved or linked) is
//!   destroyed with the change: a warning with the same hint (`lints::locals`, from [`Typed::moved_out`]).
//!
//! [`Typed::moved_out`]: crate::datastructures::types::sigs::Typed::moved_out

use super::Checker;
use crate::datastructures::ir::hir::LocalId;
use crate::datastructures::span::Span;
use crate::utils::diag::Label;

impl<'p> Checker<'p> {
    /// The place the binding `l` holds a value moved out of, if a pattern bound it that way.
    fn moved_out_of(&self, l: LocalId) -> Option<Span> {
        self.b.moved_out_bindings.iter().find(|(b, _)| *b == l).map(|(_, place)| *place)
    }

    /// The source text of `span` in the current module.
    pub(super) fn source_text(&self, span: Span) -> String {
        let source = &self.program.module(self.module).source;
        source.get(span.lo..span.hi).unwrap_or_default().to_string()
    }

    /// Labels and hint for a change of the immutable binding `l` that holds a value moved out of a place: change
    /// the place through a mutable link instead; `None` for other variables.
    pub(super) fn moved_out_immutability(&self, l: LocalId) -> Option<(Vec<Label>, String)> {
        let place = self.moved_out_of(l)?;
        let decl = self.b.local(l);
        let text = self.source_text(place);
        let labels = vec![
            self.here(decl.span, format!("`{}` holds the value moved out of `{text}`", decl.name)),
            self.here(place, "the pattern moves the matched value out of this place"),
        ];
        Some((labels, moved_out_hint(&text)))
    }
}

/// The hint for changing the place a pattern moved a value out of.
fn moved_out_hint(place: &str) -> String {
    format!("match a mutable link to change the value in place: `&mut {place}`")
}
