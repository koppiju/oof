//! Values that a pattern moved out of a place (D173, `docs/language-reference/src/expr/match.md#bindings`).
//!
//! `if some(e) = this.slots[i] { e.count += 1 }` moves the payload out of `this.slots[i]` into `e`, so a change of
//! `e` does not change the slot. When such a binding is changed, the place is what the program meant to change:
//!
//! - assigning to an immutable binding of this kind is an error whose hint matches a mutable link instead
//!   (`if some(e) = &mut this.slots[i]`), never `mut e`, which would only make the lost change compile;
//! - a `mut` binding of this kind that is only assigned to (its value or parts, never read, moved or linked) is
//!   destroyed with the change: a warning with the same hint.

use super::Checker;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalId};
use crate::datastructures::span::Span;
use crate::utils::diag::{Diag, Label};

impl<'p> Checker<'p> {
    /// The place the binding `l` holds a value moved out of, if a pattern bound it that way.
    fn moved_out_of(&self, l: LocalId) -> Option<Span> {
        self.b.moved_out_bindings.iter().find(|(b, _)| *b == l).map(|(_, place)| *place)
    }

    /// The source text of `span` in the current module.
    fn source_text(&self, span: Span) -> String {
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

    /// Warns about `mut` bindings holding a value moved out of a place that are only assigned to: the changes are
    /// destroyed with the binding instead of reaching the place.
    pub(super) fn warn_lost_changes(&mut self) {
        let candidates: Vec<(LocalId, Span)> =
            self.b.moved_out_bindings.iter().copied().filter(|(l, _)| self.b.local(*l).mutable).collect();
        if candidates.is_empty() {
            return;
        }
        let parents = self.parent_exprs();
        for (l, place) in candidates {
            let uses: Vec<ExprId> = (0..self.b.exprs.len() as u32)
                .map(ExprId)
                .filter(|e| matches!(self.b.exprs[e.0 as usize].kind, ExprKind::Local(x) if x == l))
                .collect();
            let assigned: Option<Vec<Span>> = uses.iter().map(|u| self.assignment_through(*u, &parents)).collect();
            let Some(assigned) = assigned.filter(|a| !a.is_empty()) else { continue };
            let decl = self.b.local(l);
            let (name, text) = (decl.name.clone(), self.source_text(place));
            let d = Diag::warning(self.module, decl.span, format!("the changes to `{name}` are lost"))
                .label(self.module, place, "the pattern moves the matched value out of this place")
                .label(self.module, assigned[0], format!("`{name}` is changed here, but never used afterwards"))
                .note(format!(
                    "`{name}` holds the value moved out of `{text}`: changing it does not change `{text}`, and the \
                     changed value is destroyed with `{name}`"
                ))
                .hint(moved_out_hint(&text));
            self.diags.push(d);
        }
    }

    /// The span of the assignment whose target is the use `u` of a variable or a part of it (`x = ..`, `x.f += ..`,
    /// `x.items[i] = ..`); `None` if the use reads, moves or links the variable.
    fn assignment_through(&self, u: ExprId, parents: &[Option<ExprId>]) -> Option<Span> {
        let mut child = u;
        loop {
            let parent = parents[child.0 as usize]?;
            let pe = &self.b.exprs[parent.0 as usize];
            match pe.kind {
                ExprKind::Field { base, .. } | ExprKind::Index { base, .. } if base == child => child = parent,
                ExprKind::Assign { place, .. } if place == child => return Some(pe.span),
                _ => return None,
            }
        }
    }

    /// The parent of every expression of the current body.
    fn parent_exprs(&self) -> Vec<Option<ExprId>> {
        let mut parents = vec![None; self.b.exprs.len()];
        for (i, e) in self.b.exprs.iter().enumerate() {
            for c in e.kind.children().0 {
                parents[c.0 as usize] = Some(ExprId(i as u32));
            }
        }
        parents
    }
}

/// The hint for changing the place a pattern moved a value out of.
fn moved_out_hint(place: &str) -> String {
    format!("match a mutable link to change the value in place: `&mut {place}`")
}
