//! Slices of whole arrays and growable arrays (D-2026-12-22q, `docs/language-reference/src/types/arrays.md#slices`).
//! An array `[T; N]` or a growable array `[T]`, a place or a temporary value, converts implicitly to a shared slice
//! `[]T` (`coerce.rs`), and `&a` is the same borrow written out. A mutable slice `[]mut T` of a whole list is only
//! written `&mut a`, so that a change of its elements is visible where the list is passed: passing the list itself is
//! reported with that fix. The slice node ([`Coercion::ToSlice`]) is also created for an explicit `&a` where a link
//! to a slice is expected, and for the text of an f-string, which is a mutable slice of a new temporary.

use super::Checker;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Fix};

/// The longest expression text a fix title repeats (`write `&week``); longer ones are named by the `&` alone.
const MAX_TITLE_TEXT: usize = 32;

impl<'p> Checker<'p> {
    /// The slice `to` (`[]T`, or `[]mut T` of a place that may be changed) of all elements of the array or growable
    /// array `e`, if `e` is one with the element type of `to`.
    pub(super) fn slice_of_whole(&mut self, e: ExprId, to: TyId) -> Option<ExprId> {
        let (from, to) = (self.resolve(self.ety(e)), self.resolve(to));
        let (TyKind::Array { elem: x, .. } | TyKind::Buffer(x), TyKind::Slice { mutable, elem: y }) =
            (self.kind_of(from), self.kind_of(to))
        else {
            return None;
        };
        if (mutable && !self.can_link_mut(e)) || self.eq_infer(x, y, true).is_none() {
            return None;
        }
        Some(self.add_derived_expr(ExprKind::Coerce { kind: Coercion::ToSlice, expr: e }, to, e))
    }

    /// The text `text` (the new `[char]` of an f-string) as the text type `ty` that is not a link: a slice and an
    /// `@implicit` `ext` type of a slice (`Path`) borrow the text, which needs no `&` (the f-string's own conversion);
    /// `[char]` takes it.
    pub(super) fn text_as(&mut self, text: ExprId, ty: TyId) -> ExprId {
        let viewed = match self.implicit_ext_repr(ty) {
            Some(repr) => self.slice_of_whole(text, repr).map(|s| self.reinterpret(s, ty)),
            None => self.slice_of_whole(text, ty),
        };
        viewed.unwrap_or_else(|| self.coerce(text, ty))
    }

    /// For an array or growable array `e` where a mutable slice `to` (or an `@implicit` `ext` type of one) of its
    /// element type is expected: what `e` is ("array" or "growable array") and the slice type, which `&mut e` converts
    /// to. A shared slice takes the list implicitly, so it is never a mismatch here.
    pub(super) fn whole_list_for_slice(&mut self, e: ExprId, to: TyId) -> Option<(&'static str, TyId)> {
        let from = self.resolve(self.ety(e));
        let slice = self.implicit_ext_repr(to).unwrap_or(to);
        let slice = self.resolve(slice);
        let (list, x) = match self.kind_of(from) {
            TyKind::Array { elem, .. } => ("array", elem),
            TyKind::Buffer(elem) => ("growable array", elem),
            _ => return None,
        };
        let TyKind::Slice { mutable: true, elem: y } = self.kind_of(slice) else { return None };
        self.eq_infer(x, y, false)?;
        Some((list, slice))
    }

    /// The error for an array or growable array `e` where a mutable slice `to` of its element type is expected (see
    /// [`Self::whole_list_for_slice`]), with the fix `&mut e`; `None` for other mismatches.
    pub(super) fn whole_list_mismatch(&mut self, e: ExprId, to: TyId) -> Option<Diag> {
        let (list, slice) = self.whole_list_for_slice(e, to)?;
        let TyKind::Slice { elem, .. } = self.kind_of(slice) else { return None };
        // the elements of a literal take the slice's element type, as they would with `&` (`[u32; 2]`)
        let from = self.resolve(self.ety(e));
        if let TyKind::Array { elem: x, .. } | TyKind::Buffer(x) = self.kind_of(from) {
            self.take_type_hint(x, elem);
        }
        let from = self.resolve(from);
        let (fs, ts) = (self.ty_str(from), self.ty_str(to));
        let span = self.ex(e).span;
        let expected = match self.implicit_ext_repr(to) {
            None => format!("a mutable slice `{ts}`"),
            Some(_) => format!("`{ts}` (a mutable slice `{}`)", self.ty_str(slice)),
        };
        let link = "&mut ";
        let text = self.program.module(self.module).source[span.lo..span.hi].to_string();
        let wrapped = match self.needs_parens(e) {
            true => format!("{link}({text})"),
            false => format!("{link}{text}"),
        };
        let title = match text.len() <= MAX_TITLE_TEXT && !text.contains('\n') {
            true => format!("write `{wrapped}`"),
            false => format!("write `{link}` before the {list}"),
        };
        let label = self.expectation_source(span);
        let mut d = self
            .err(span, format!("expected {expected}, found the {list} `{fs}`"))
            .local_label(span, format!("this is the whole {list} `{fs}`, not a mutable slice of it"))
            .with_label_opt(label)
            .note(format!(
                "a whole {list} is passed as a mutable slice only with `&mut`, so that a change of its elements is \
                 visible where the {list} is passed; a shared slice `[]T` takes it without `&`"
            ));
        if !self.can_link_mut(e) {
            d = d.note("a mutable slice `[]mut T` needs a place that may be changed: declare the variable `mut`");
        }
        Some(d.fix(Fix::replace(title, span, wrapped)))
    }

    /// Whether `&` before the expression `e` would bind to a part of it only, so that the fix needs parentheses.
    fn needs_parens(&self, e: ExprId) -> bool {
        !matches!(
            self.ex(e).kind,
            ExprKind::Local(_)
                | ExprKind::Static(_)
                | ExprKind::Const(_)
                | ExprKind::List(_)
                | ExprKind::Repeat { .. }
                | ExprKind::Call { .. }
                | ExprKind::CallIndirect { .. }
                | ExprKind::StructInit { .. }
                | ExprKind::Field { .. }
                | ExprKind::Index { .. }
                | ExprKind::Unwrap(_)
                | ExprKind::Deref(_)
                | ExprKind::Block(_)
                | ExprKind::Coerce { .. }
        )
    }
}
