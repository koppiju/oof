//! Type patterns (D249, `docs/language-reference/src/errors.md#matching-error-unions`): `T p` matches the values of
//! the member `T` of an error union (`[char] msg =>`, `u32 code =>`, `ParseErr e =>`).

use super::constant_patterns::path_of;
use super::patterns::PatCtx;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::PatKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;

impl Checker<'_> {
    /// The type pattern `T p` (D249) matching a value of type `ty`: `ty` must be an error union that holds its
    /// values, with the member `T` (an enum member matches all its variants); `p` is a binding or `_` of type `T`.
    pub(super) fn check_type_pat(
        &mut self,
        written: &ast::Type,
        binding: &ast::Pat,
        ty: TyId,
        cx: &PatCtx,
        bound: &mut Vec<(String, Span)>,
        span: Span,
    ) -> PatKind {
        let member = self.lower_ty(written);
        let is_member = self.is_union_member(member, ty);
        if !is_member && !matches!(self.kind_of(ty), TyKind::Error) && member != self.common.error {
            self.report_no_member(written, member, ty, span);
        }
        let inner_ty = if is_member { member } else { self.common.error };
        let pat = match &binding.kind {
            // `T NAME` declares a variable, which cannot take the name of a constant
            ast::PatKind::Binding { is_mut, name } if self.names_constant(&path_of(name), inner_ty) => {
                let kind = self.check_binding_pat(name, *is_mut, inner_ty, &cx.payload(), bound);
                self.add_pat(kind, inner_ty, binding.span, binding.id)
            }
            _ => self.check_pat(binding, inner_ty, &cx.payload(), bound),
        };
        match is_member {
            true => PatKind::Member { member, pat },
            false => PatKind::Wild,
        }
    }

    /// Whether `member` is a member of the error union `ty`, which holds its values: one of its types that are no
    /// enums, or one of its enums.
    fn is_union_member(&mut self, member: TyId, ty: TyId) -> bool {
        if !self.set_holds_values(ty) {
            return false;
        }
        match self.kind_of(member) {
            TyKind::Enum { def, args } if args.is_empty() && self.set_atoms(ty).contains(&def) => true,
            _ => self.set_values(ty).contains(&member),
        }
    }

    /// Reports the type pattern `written` (of type `member`) on a value of type `ty` that has no such member.
    fn report_no_member(&mut self, written: &ast::Type, member: TyId, ty: TyId, span: Span) {
        let (ms, ts) = (self.ty_str(member), self.ty_str(ty));
        let d = if self.set_holds_values(ty) {
            let members = self.members_str(ty);
            self.err(written.span, format!("`{ms}` is not a member of `{ts}`"))
                .local_label(span, format!("this pattern matches the values of `{ms}`"))
                .note(format!("the members of `{ts}` are {members}"))
                .hint("match one of the members, or `_` for the remaining ones")
        } else {
            self.err(span, format!("a type pattern needs a value of an error union, found `{ts}`"))
                .local_label(written.span, format!("matches the values of the member `{ms}`"))
                .note("type patterns (`u32 n =>`) tell the members of an error union such as `![char] | u32` apart")
                .hint("match the value by its variants, or bind it by a name alone")
        };
        self.emit(d);
    }
}
