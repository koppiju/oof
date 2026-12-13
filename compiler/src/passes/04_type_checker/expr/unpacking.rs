//! Unpacking (`docs/language-reference/src/expr/blocks.md#unpacking`, D111, D145): `a, mut b, .. := s` binds the
//! fields of a struct value in declaration order; `_` drops a field, `..` skips fields. Unpacking a link `&s` /
//! `&mut s` binds links to the fields instead.

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, LocalId, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::sigs::FieldSig;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::{Checker, plural};
use crate::utils::diag::Diag;

impl<'p> Checker<'p> {
    /// `a, mut b, .. := s`: binds the fields of a struct value in declaration order; `..` skips fields. Unpacking a
    /// link `&s` / `&mut s` binds links to the fields instead (D145).
    pub(super) fn check_unpack(&mut self, targets: &[ast::UnpackTarget], value: &ast::Expr, span: Span) -> Vec<hir::Stmt> {
        let v = self.check_expr(value, Expect::None);
        let t = self.ety_default(v);
        let link = match self.kind_of(t) {
            TyKind::Link { mutable, target } => Some((mutable, target)),
            _ => None,
        };
        let fields = self.unpacked_fields(link.map_or(t, |(_, target)| target), value.span);
        let bound = self.unpack_targets(targets, fields.as_ref().map(Vec::len), span);
        let n_fields = fields.as_ref().map_or(bound.len(), Vec::len);
        // the field types of the locals: the parts of a frozen value are frozen; links to them through a link
        let field_ty = |this: &mut Self, i: Option<usize>| match (&fields, i, link) {
            (Some(fs), Some(i), None) => this.part_ty(v, fs[i].ty),
            (Some(fs), Some(i), Some((mutable, _))) => this.types.link(mutable, fs[i].ty),
            _ => this.common.error,
        };
        let mut locals: Vec<(LocalId, Option<usize>)> = Vec::new();
        let mut to_declare = Vec::new();
        for (name, modifier, field_idx) in bound {
            let fty = field_ty(self, field_idx);
            let l = self.add_var_local(name, fty, modifier);
            locals.push((l, field_idx));
            to_declare.push((name.name.clone(), l, name.span));
        }
        for (name, l, span) in to_declare {
            self.declare_local(&name, l, span);
        }
        match (link, fields) {
            (Some((mutable, target)), Some(fields)) => self.unpack_link(v, t, target, mutable, &fields, &locals),
            _ => {
                let mut out: Vec<Option<LocalId>> = vec![None; n_fields];
                for (l, i) in locals {
                    if let Some(i) = i.filter(|i| *i < out.len()) {
                        out[i] = Some(l);
                    }
                }
                vec![hir::Stmt::Unpack { targets: out, value: v }]
            }
        }
    }

    /// The bindings of the unpacking `targets` with the index of the field each one binds (`None` if there is no
    /// such field), for a struct with `n_fields` fields (`None`: not known after an error); reports a wrong number of
    /// targets and a second `..`.
    fn unpack_targets<'t>(
        &mut self,
        targets: &'t [ast::UnpackTarget],
        n_fields: Option<usize>,
        span: Span,
    ) -> Vec<(&'t ast::Ident, ast::DeclModifier, Option<usize>)> {
        let rest: Vec<usize> = targets
            .iter()
            .enumerate()
            .filter(|(_, t)| matches!(t, ast::UnpackTarget::Rest(_)))
            .map(|(i, _)| i)
            .collect();
        if rest.len() > 1 {
            self.error_because(
                span,
                "`..` can appear at most once in an unpacking",
                "with two `..` it is not clear which fields each one skips",
                "keep one `..`",
            );
        }
        let n_targets = targets.len() - rest.len();
        let known = n_fields.is_some();
        let n_fields = n_fields.unwrap_or(n_targets);
        let ok_count = if rest.is_empty() { n_targets == n_fields } else { n_targets <= n_fields };
        if known && !ok_count {
            self.error_because(
                span,
                format!("{} for {}", plural(n_targets, "target"), plural(n_fields, "field")),
                "an unpacking binds one target per field, in field order",
                "write one target per field, `_` for the ones you do not need, or `..` for the rest",
            );
        }
        let rest_at = rest.first().copied();
        let mut out = Vec::new();
        for (i, target) in targets.iter().enumerate() {
            // targets after `..` count from the last field
            let field_idx = match rest_at {
                Some(r) if i > r => n_fields as isize - (targets.len() - i) as isize,
                _ => i as isize,
            };
            let field_idx = usize::try_from(field_idx).ok().filter(|i| *i < n_fields);
            if let ast::UnpackTarget::Binding { modifier, name } = target {
                out.push((name, *modifier, field_idx));
            }
        }
        out
    }

    /// `x, y := &p` (D145): the link value `v` (of type `link_ty`, to a `target` struct with `fields`) is kept in a
    /// hidden local, and each bound local is initialized with a link to its field, `&(*hidden).f` (`&mut` through a
    /// mutable link). Nothing is moved and the struct's destructor is not involved.
    fn unpack_link(
        &mut self,
        v: ExprId,
        link_ty: TyId,
        target: TyId,
        mutable: bool,
        fields: &[FieldSig],
        locals: &[(LocalId, Option<usize>)],
    ) -> Vec<hir::Stmt> {
        let span = self.ex(v).span;
        let hidden = self.b.add_local("<unpacked>", link_ty, false, LocalKind::Var, span);
        let mut stmts = vec![hir::Stmt::Local { local: hidden, init: Some(v) }];
        for &(l, i) in locals {
            let Some(f) = i.and_then(|i| fields.get(i).map(|f| (i, f))) else { continue };
            let (i, f) = f;
            let origin = self.ex(v).origin;
            let base = self.add_expr(ExprKind::Local(hidden), link_ty, span, origin);
            let place = self.add_expr(ExprKind::Deref(base), target, span, origin);
            let field = self.add_expr(ExprKind::Field { base: place, field: f.def, index: i as u32 }, f.ty, span, origin);
            let ty = self.types.link(mutable, f.ty);
            let link = self.add_expr(ExprKind::Link { mutable, place: field }, ty, span, origin);
            stmts.push(hir::Stmt::Local { local: l, init: Some(link) });
        }
        stmts
    }

    /// The fields of the unpacked value of type `t`, which must be a struct whose fields are all visible; `None` after
    /// an error. Unpacking takes the value apart as a whole: its destructor (if any) does not run, and the code that
    /// unpacks it becomes responsible for every field.
    fn unpacked_fields(&mut self, t: TyId, span: Span) -> Option<Vec<FieldSig>> {
        match self.kind_of(t) {
            TyKind::Struct { def, args } => {
                let mut sig = self.structs[&def].clone();
                for f in &mut sig.fields {
                    f.ty = self.types.subst(f.ty, &args);
                }
                // the module declaring the struct (an `ext` of it in another module does not count)
                let private = sig.fields.iter().find(|f| !f.is_pub);
                if let Some(f) = private
                    && self.program.def(def).module != self.module
                {
                    let (n, decl) = (&self.program.def(def).name, self.program.def(f.def));
                    let msg = format!("`{n}` cannot be unpacked here: its field `{}` is private", f.name);
                    let diag = Diag::error(self.module, span, msg)
                        .label(decl.module, decl.span, format!("`{n}.{}` is declared here without `pub`", f.name))
                        .note(format!(
                            "unpacking takes every field out of the value and skips its destructor, which only the \
                             module declaring `{n}` may do"
                        ))
                        .hint(format!("use the functions of `{n}` that take its values apart"));
                    self.diags.push(diag);
                }
                Some(sig.fields)
            }
            TyKind::Error => None,
            _ => {
                let ts = self.ty_str(t);
                self.error_hint(
                    span,
                    format!("unpacking requires a value of a struct type, found `{}`", ts),
                    "unpack a struct value, or bind the value to one variable",
                );
                None
            }
        }
    }
}
