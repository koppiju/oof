//! The implicit conversion to a growable array (`docs/language-reference/src/types/conversions.md#growable-arrays`):
//! where a `[T]` is expected, an array `[T; N]` and a link `&[T; N]` to an array of copy elements (such as a string
//! literal) become a new growable array with the elements. The array's elements are moved into the new buffer (or
//! copied, if they are copy values and the array is a place that stays usable); the linked array's elements are
//! copied.
//!
//! The conversion is the collecting loop `for x in a { x }` (D65) behind a [`Coercion::ToGrowable`] node, which marks
//! the loop's allocations as those of an implicit conversion for the capability check and the reports. It applies only
//! where the target type is known: never when the operands of an operator or the branches of an `if` meet in a common
//! type, which would allocate where no `[T]` was asked for. A slice `[]T` (and a link `&[T]` to a growable array)
//! does not convert: it would copy a sequence of any length silently.

use super::Checker;
use crate::datastructures::ir::hir::{self, Coercion, Collect, ElemAccess, ExprId, ExprKind, ForIter, LocalKind};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::ty::{TyId, TyKind};

/// What a conversion to a growable array takes its elements from.
#[derive(Debug, Clone, Copy)]
pub(super) enum GrowableSource {
    /// an array `[T; N]` (by value)
    Array,
    /// a link `&[T; N]` / `&mut [T; N]` to an array of copy elements
    ArrayLink { target: TyId },
}

impl<'p> Checker<'p> {
    /// Whether `e` (of type `from`) converts to the growable array type `[elem]`, and from what. With `commit`,
    /// inference variables are bound.
    pub(super) fn growable_source(
        &mut self,
        e: ExprId,
        from: TyId,
        elem: TyId,
        commit: bool,
    ) -> Option<GrowableSource> {
        match self.kind_of(from) {
            TyKind::Array { elem: x, .. } => {
                let x = self.moved_elem_ty(e, x);
                self.eq_infer(x, elem, commit).map(|_| GrowableSource::Array)
            }
            TyKind::Link { target, .. } => match self.kind_of(target) {
                TyKind::Array { elem: x, .. } if self.is_copy(x) => {
                    self.eq_infer(x, elem, commit).map(|_| GrowableSource::ArrayLink { target })
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The conversion of `e` from `source` to the growable array type `to` = `[elem]`.
    pub(super) fn convert_to_growable(&mut self, e: ExprId, source: GrowableSource, to: TyId, elem: TyId) -> ExprId {
        let fill = match self.is_empty_source(e, source) {
            true => self.empty_growable(e, to),
            false => self.fill_growable(e, source, to, elem),
        };
        self.add_derived_expr(ExprKind::Coerce { kind: Coercion::ToGrowable, expr: fill }, to, e)
    }

    /// Whether the array that `e` is or links to has no elements in every instance.
    fn is_empty_source(&mut self, e: ExprId, source: GrowableSource) -> bool {
        let array = match source {
            GrowableSource::Array => self.ety(e),
            GrowableSource::ArrayLink { target } => target,
        };
        match self.kind_of(array) {
            TyKind::Array { len, .. } => len == ArrayLen::Known(0),
            _ => true,
        }
    }

    /// A new empty growable array of type `to` for the empty array `e` (`[]`, `""`), which is still evaluated unless
    /// it is a literal.
    fn empty_growable(&mut self, e: ExprId, to: TyId) -> ExprId {
        let empty = self.add_derived_expr(ExprKind::NewBuffer, to, e);
        if matches!(self.ex(e).kind, ExprKind::List(_) | ExprKind::Str(_)) {
            return empty;
        }
        let unit = self.common.unit;
        let discard = self.add_derived_expr(ExprKind::Discard(e), unit, e);
        let block = hir::Block { stmts: vec![hir::Stmt::Expr(discard)], tail: Some(empty) };
        self.add_derived_expr(ExprKind::Block(block), to, e)
    }

    /// The collecting loop that moves or copies the elements of `e` into a new growable array of type `to`.
    fn fill_growable(&mut self, e: ExprId, source: GrowableSource, to: TyId, elem: TyId) -> ExprId {
        let iter = match source {
            GrowableSource::Array if self.copies_elements(e) => ForIter::Elements { seq: e, access: ElemAccess::Copy },
            GrowableSource::Array => ForIter::Consume { seq: e },
            GrowableSource::ArrayLink { target } => {
                let seq = self.deref_expr(e, target);
                ForIter::Elements { seq, access: ElemAccess::Copy }
            }
        };
        let span = self.ex(e).span;
        let binding = self.b.add_local("<element>", elem, false, LocalKind::Binding, span);
        let body = self.add_derived_expr(ExprKind::Local(binding), elem, e);
        let collect = Some(Collect::Buffer { filter: false });
        self.add_derived_expr(ExprKind::For { binding, iter, body, collect, invariant: None }, to, e)
    }

    /// Whether the conversion of the array `e` copies its elements: they are copy values and `e` is a place, which
    /// stays usable (like `for x in a`). Otherwise they are moved out of `e`.
    fn copies_elements(&mut self, e: ExprId) -> bool {
        let TyKind::Array { elem, .. } = self.kind_of(self.ety(e)) else { return false };
        self.is_copy(elem) && self.place_mut(e).is_some()
    }

    /// The type of the elements of type `elem` of the array `e` once converted: elements moved out of a frozen place
    /// stay frozen.
    fn moved_elem_ty(&mut self, e: ExprId, elem: TyId) -> TyId {
        if self.copies_elements(e) { elem } else { self.part_ty(e, elem) }
    }

    /// Why `from` does not convert to the growable array type `to`, if it is a sequence that one might expect to
    /// convert: notes for a type mismatch, the last one a hint.
    pub(super) fn growable_mismatch_notes(&mut self, from: TyId, to: TyId) -> Option<Vec<String>> {
        let TyKind::Buffer(elem) = self.kind_of(to) else { return None };
        let (fs, ts, es) = (self.ty_str(from), self.ty_str(to), self.ty_str(elem));
        // the element type of a slice, or of a linked growable array (which could be moved instead)
        let (sequence, linked_buffer) = match self.kind_of(from) {
            TyKind::Slice { elem: x, .. } => (x, false),
            TyKind::Link { target, .. } => match self.kind_of(target) {
                TyKind::Buffer(x) => (x, true),
                TyKind::Array { elem: x, .. } if self.eq_infer(x, elem, false).is_some() => {
                    return Some(vec![
                        format!(
                            "a link to an array converts to a growable array `{ts}` only if its elements are copy \
                             values: the conversion copies them, but values of type `{es}` are moved"
                        ),
                        "hint: pass the array itself to move its elements into the new growable array, or take a \
                         slice `[]T` instead of a growable array"
                            .to_string(),
                    ]);
                }
                _ => return None,
            },
            _ => return None,
        };
        self.eq_infer(sequence, elem, false)?;
        let move_it = if linked_buffer { "pass the growable array itself to move it, " } else { "" };
        Some(vec![
            format!(
                "`{fs}` does not convert implicitly to a growable array `{ts}`: that would copy every element of a \
                 sequence of any length without a trace in the code"
            ),
            format!(
                "hint: {move_it}copy it explicitly with `.to_array()` (`.copy()` for text), or declare \
                 the parameter or variable as a slice `[]{es}` to avoid the copy"
            ),
        ])
    }
}
