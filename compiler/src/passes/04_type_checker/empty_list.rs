//! The empty list literal `[]` (`docs/language-reference/src/types/arrays.md#the-empty-list`): it has no element to
//! take its type from, so on its own it is an array of `never` (`[never; 0]`), which no variable can have. Wherever
//! it meets another type, it converts to it: where a type is expected (a declaration, an argument, a return value,
//! the right operand of `else`, ...), and where it meets the other branch of an `if` or `match` (or the other operand
//! of `==`). It takes
//!
//! - `[T; 0]`: the empty array itself;
//! - `[T]`: a new empty growable array, which does not allocate;
//! - `[]T` / `[]mut T`: the empty slice, which links to no storage at all (no elements, no root);
//! - `&[T]`: a link to the static empty growable array of the runtime, which has no metadata, so the link is
//!   uncounted (like a link to a string literal). Nothing writes through a read-only link, so all of them can share
//!   one. Neither this link nor the empty slice depends on a temporary, so both live as long as needed
//!   (`m.get(&k) else []` initializing a variable, a branch of an `if`, a returned value);
//! - `&mut [T]`, `&[]T` and links to `[T; 0]`: a link to such an empty value stored in a temporary, like every value
//!   that is linked (`docs/language-reference/src/expr/index.md#places-and-values`); a mutable link cannot share storage.
//!
//! This is the typing of a literal, not a conversion of a value: an empty list never borrows anything, so it needs no
//! `&mut`, unlike a whole array or growable array passed as a mutable slice (D-2026-12-22q).

use super::Checker;
use super::coerce::{RANK_EXACT, RANK_LINK};
use crate::datastructures::ir::hir::{self, ExprId, ExprKind};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::ty::{TyId, TyKind};

impl<'p> Checker<'p> {
    /// The conversion of `e` to `to` if `e` is the empty list literal (still of type `[never; 0]`), or a block ending
    /// in one (a branch `{ [] }`), and `to` a type it takes (see the module documentation), with its rank. With
    /// `commit`, the literal typed `to` is created; otherwise `e` is returned.
    pub(super) fn coerce_empty_list(&mut self, e: ExprId, to: TyId, commit: bool) -> Option<(ExprId, u8)> {
        if !self.is_untyped_empty_list(e) || !self.takes_empty_list(to) {
            return None;
        }
        let rank = match self.kind_of(to) {
            TyKind::Array { .. } | TyKind::Buffer(_) => RANK_EXACT,
            _ => RANK_LINK,
        };
        let id = if commit { self.retype_empty_list(e, to)? } else { e };
        Some((id, rank))
    }

    /// Whether `e` is the empty list literal without a type of its own (`[never; 0]`), or a block ending in one.
    pub(super) fn is_untyped_empty_list(&mut self, e: ExprId) -> bool {
        match &self.ex(e).kind {
            ExprKind::List(xs) => {
                xs.is_empty()
                    && matches!(self.kind_of(self.ety(e)), TyKind::Array { elem, .. } if self.kind_of(elem) == TyKind::Never)
            }
            ExprKind::Block(hir::Block { tail: Some(t), .. }) => {
                let t = *t;
                self.is_untyped_empty_list(t)
            }
            _ => false,
        }
    }

    /// The empty list `e` (see [`Self::is_untyped_empty_list`]) typed `ty`: the literal is replaced, and so is each
    /// block it ends, keeping the block's statements.
    fn retype_empty_list(&mut self, e: ExprId, ty: TyId) -> Option<ExprId> {
        match self.ex(e).kind.clone() {
            ExprKind::Block(hir::Block { stmts, tail: Some(t) }) => {
                let tail = Some(self.retype_empty_list(t, ty)?);
                Some(self.add_derived_expr(ExprKind::Block(hir::Block { stmts, tail }), ty, e))
            }
            _ => self.empty_list_as(ty, e),
        }
    }

    /// Whether the empty list converts to `ty`.
    fn takes_empty_list(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Array { len, .. } => len == ArrayLen::Known(0),
            TyKind::Buffer(_) | TyKind::Slice { .. } => true,
            TyKind::Link { target, .. } => {
                matches!(self.kind_of(target), TyKind::Buffer(_) | TyKind::Slice { .. } | TyKind::Array { len: ArrayLen::Known(0), .. })
            }
            _ => false,
        }
    }

    /// The empty list literal `literal` as a value of the type `ty`, if it converts to it.
    fn empty_list_as(&mut self, ty: TyId, literal: ExprId) -> Option<ExprId> {
        let kind = match self.kind_of(ty) {
            TyKind::Array { len: ArrayLen::Known(0), .. } => ExprKind::List(Vec::new()),
            TyKind::Buffer(_) => ExprKind::NewBuffer,
            TyKind::Slice { .. } => ExprKind::EmptySequence,
            TyKind::Link { mutable: false, target } if matches!(self.kind_of(target), TyKind::Buffer(_)) => {
                ExprKind::EmptySequence
            }
            TyKind::Link { mutable, target } if self.takes_empty_list(ty) => {
                let place = self.empty_list_as(target, literal)?;
                ExprKind::Link { mutable, place }
            }
            _ => return None,
        };
        Some(self.add_derived_expr(kind, ty, literal))
    }
}
