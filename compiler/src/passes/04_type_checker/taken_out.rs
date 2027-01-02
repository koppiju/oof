//! Values that a pattern took out of a place, by moving or copying them (D173,
//! `docs/language-reference/src/expr/match.md#bindings`).
//!
//! `if some(e) = this.slots[i] { e.count += 1 }` moves the payload out of `this.slots[i]` into `e`, or copies it if it has a
//! copy type, so a change of `e` does not change the slot. When such a binding is changed, the place is what the program
//! meant to change:
//!
//! - assigning to an immutable binding of this kind is an error whose hint matches a mutable link instead
//!   (`if some(e) = &mut this.slots[i]`), not `mut e`, which would only make the lost change compile;
//! - a `mut` binding of this kind that is only assigned to (its value or parts, never read, moved or linked) loses the
//!   change: a warning with the same hint (`lints::locals`, from [`Typed::taken_out`]).
//!
//! [`Typed::taken_out`]: crate::datastructures::types::sigs::Typed::taken_out

use super::Checker;
use crate::datastructures::ir::hir::LocalId;
use crate::datastructures::span::Span;
use crate::utils::diag::Label;

impl<'p> Checker<'p> {
    /// The source text of `span` in the current module.
    pub(super) fn source_text(&self, span: Span) -> String {
        let source = &self.program.module(self.module).source;
        source.get(span.lo..span.hi).unwrap_or_default().to_string()
    }

    /// Labels and hint for a change of the immutable binding `l` that holds a value taken out of a place: change
    /// the place through a mutable link instead; `None` for other variables.
    pub(super) fn taken_out_immutability(&self, l: LocalId) -> Option<(Vec<Label>, String)> {
        let taken = self.b.taken_out_bindings.iter().find(|t| t.local == l)?;
        let decl = self.b.local(l);
        let text = self.source_text(taken.place);
        let holds = match taken.copied {
            true => format!("`{}` is a copy of the value in `{text}`", decl.name),
            false => format!("`{}` holds the value moved out of `{text}`", decl.name),
        };
        Some((vec![self.here(decl.span, holds), self.here(taken.place, taken.label())], taken.in_place_hint(&text, &decl.name)))
    }
}
