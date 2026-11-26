//! Patterns and `match` (`docs/language-reference/src/expr/match.md`); the exhaustiveness check is in `exhaustiveness.rs`.

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, BindingMode, ExprId, ExprKind, LocalKind, PatId, PatKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::VariantSig;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::place::PlaceMut;
use crate::passes::type_checker::types::int_suffix_ty;
use crate::passes::type_checker::{Checker, path_str, plural};
use crate::utils::diag::Diag;

/// How the scrutinee of a pattern is reached; determines the binding modes
/// (`docs/language-reference/src/expr/match.md#bindings`).
#[derive(Debug, Clone)]
pub(super) struct PatCtx {
    /// bindings of owners link to the owners' targets instead of transferring them: the scrutinee is a link to an
    /// optional, or an enum reached through a link; other move-type payloads cannot be bound
    pub binds_links: bool,
    /// the linked place is mutable (owners bound as links become `&mut`)
    pub mutable: bool,
    /// why move-type parts cannot be moved out of the scrutinee: it is an immutable place reached through a link
    pub immovable: Option<String>,
}

impl<'p> Checker<'p> {
    /// Checks the scrutinee of `match` or of a pattern condition (a place context) and returns it with the type
    /// that the patterns match:
    /// - a link to an optional (`&?T`, `&mut ?T`) is dereferenced; the patterns match the optional, owner payloads
    ///   are bound as links to their targets,
    /// - an optional place is matched by transfer, also if it is reached through a link (`*head`): a moved
    ///   payload leaves `none`, which requires a mutable place,
    /// - an enum place reached through a link binds owner payloads as links.
    pub(super) fn check_scrutinee(&mut self, e: &ast::Expr) -> (ExprId, PatCtx, TyId) {
        let s = self.check_expr(e, Expect::None);
        let t = self.ety_default(s);
        if let TyKind::Link { mutable, target } = self.kind_of(t)
            && matches!(self.kind_of(target), TyKind::Optional(_))
        {
            let d = self.deref_expr(s, target);
            return (d, PatCtx { binds_links: true, mutable, immovable: None }, target);
        }
        let through_link = self.through_link(s);
        let place_mut = self.place_mut(s);
        let optional = matches!(self.kind_of(t), TyKind::Optional(_));
        let mutable = place_mut == Some(PlaceMut::Mutable);
        let immovable = match place_mut {
            Some(PlaceMut::Immutable(why)) if through_link && optional => Some(why),
            _ => None,
        };
        (s, PatCtx { binds_links: through_link && !optional, mutable, immovable }, t)
    }

    /// Checks pattern `p` against a scrutinee of type `ty`; the names bound so far in the whole pattern are
    /// collected in `bound`.
    pub(super) fn check_pat(&mut self, p: &ast::Pat, ty: TyId, cx: &PatCtx, bound: &mut Vec<String>) -> PatId {
        let (span, origin) = (p.span, p.id);
        let ty = self.resolve(ty);
        if let Some((target, inner_cx)) = self.variant_pat_through_pointer(p, ty, cx) {
            return self.check_pat(p, target, &inner_cx, bound);
        }
        let kind = self.kind_of(ty);
        let is_err = kind == TyKind::Error;
        let pk = match &p.kind {
            ast::PatKind::Wild => PatKind::Wild,
            ast::PatKind::Binding { is_mut, name } => {
                if bound.contains(&name.name) {
                    self.error(name.span, format!("`{}` is bound more than once in this pattern", name.name));
                }
                bound.push(name.name.clone());
                let (mode, lty) = self.binding_mode(name, ty, cx);
                let l = self.b.add_local(&name.name, lty, *is_mut, LocalKind::Binding, name.span);
                self.declare_local(&name.name, l, name.span);
                PatKind::Binding { local: l, mode }
            }
            ast::PatKind::Lit { negative, lit } => match self.lit_pat_value(*negative, lit, ty, span) {
                Some(Ok(v)) => PatKind::Lit { value: v },
                Some(Err(b)) => PatKind::Bool(b),
                None => PatKind::Wild,
            },
            ast::PatKind::Range { lo, hi, inclusive } => {
                let bound_of = |this: &mut Self, q: &ast::Pat| -> Option<i128> {
                    match &q.kind {
                        ast::PatKind::Lit { negative, lit } => match this.lit_pat_value(*negative, lit, ty, q.span) {
                            Some(Ok(v)) => Some(v),
                            Some(Err(_)) => {
                                this.error(q.span, "range patterns are not allowed for `bool`");
                                None
                            }
                            None => None,
                        },
                        _ => {
                            this.error(q.span, "the bounds of a range pattern must be literals");
                            None
                        }
                    }
                };
                let (l, h) = (bound_of(self, lo), bound_of(self, hi));
                match (l, h) {
                    (Some(l), Some(h)) => {
                        if (*inclusive && l > h) || (!*inclusive && l >= h) {
                            self.error(span, "this range pattern is empty");
                        }
                        PatKind::Range { lo: l, hi: h, inclusive: *inclusive }
                    }
                    _ => PatKind::Wild,
                }
            }
            ast::PatKind::None => match kind {
                TyKind::Optional(_) => PatKind::None,
                _ => {
                    if !is_err {
                        self.report_optional_pat_mismatch(ty, span);
                    }
                    PatKind::Wild
                }
            },
            ast::PatKind::Some(inner) => match kind {
                TyKind::Optional(t) => PatKind::Some(self.check_pat(inner, t, cx, bound)),
                _ => {
                    if !is_err {
                        self.report_optional_pat_mismatch(ty, span);
                    }
                    let e = self.common.error;
                    PatKind::Some(self.check_pat(inner, e, cx, bound))
                }
            },
            ast::PatKind::Path(path) => {
                let name = path_str(path);
                match self.error_id_by_path(path) {
                    Ok(Some(id)) => return self.error_id_pat(id, ty, span, origin),
                    Err(msg) => {
                        self.error(span, msg);
                        return self.add_pat(PatKind::Wild, ty, span, origin);
                    }
                    Ok(None) => {}
                }
                match self.pat_variant(path, ty, span) {
                    Some((_, v)) if !v.fields.is_empty() => {
                        let n = vec!["_"; v.fields.len()].join(", ");
                        self.error_note(
                            span,
                            format!("the variant `{}` has a payload", name),
                            format!("list one pattern per payload field: `{}({})`", name, n),
                        );
                        PatKind::Wild
                    }
                    Some((d, _)) => PatKind::Const(d),
                    None => PatKind::Wild,
                }
            }
            ast::PatKind::Variant { path, fields } => match self.pat_variant(path, ty, span) {
                Some((d, v)) => {
                    if v.fields.is_empty() {
                        self.error_note(
                            span,
                            format!("the variant `{}` has no payload", path_str(path)),
                            format!("match it without parentheses: `{}`", path_str(path)),
                        );
                    } else if v.fields.len() != fields.len() {
                        let msg = format!(
                            "the variant `{}` has {}, but the pattern has {}",
                            path_str(path),
                            plural(v.fields.len(), "payload field"),
                            plural(fields.len(), "sub-pattern")
                        );
                        self.error(span, msg);
                    }
                    let error = self.common.error;
                    let subs = fields
                        .iter()
                        .enumerate()
                        .map(|(i, f)| self.check_pat(f, v.fields.get(i).copied().unwrap_or(error), cx, bound))
                        .collect();
                    let arity_ok = v.fields.len() == fields.len();
                    if arity_ok { PatKind::Variant { def: d, fields: subs } } else { PatKind::Wild }
                }
                None => {
                    let error = self.common.error;
                    for f in fields {
                        self.check_pat(f, error, cx, bound);
                    }
                    PatKind::Wild
                }
            },
            ast::PatKind::Or(alts) => {
                let mut ids = Vec::new();
                for a in alts {
                    let mut inner_bound = Vec::new();
                    ids.push(self.check_pat(a, ty, cx, &mut inner_bound));
                    if !inner_bound.is_empty() {
                        self.error(a.span, "the alternatives of `|` cannot bind variables");
                    }
                }
                PatKind::Or(ids)
            }
        };
        self.add_pat(pk, ty, span, origin)
    }

    /// A variant pattern matching an owner or a link to an enum (a nested pattern on a payload such as `*Expr`)
    /// matches the enum it points to: its type and the context for its sub-patterns. Through a link, owners are
    /// bound as links and other move types cannot be bound (D12).
    fn variant_pat_through_pointer(&mut self, p: &ast::Pat, ty: TyId, cx: &PatCtx) -> Option<(TyId, PatCtx)> {
        if !matches!(p.kind, ast::PatKind::Variant { .. } | ast::PatKind::Path(_)) {
            return None;
        }
        let (target, cx) = match self.kind_of(ty) {
            TyKind::Owner(t) => (t, cx.clone()),
            TyKind::Link { mutable, target } => (target, PatCtx { binds_links: true, mutable, immovable: None }),
            _ => return None,
        };
        matches!(self.kind_of(target), TyKind::Enum { .. }).then_some((target, cx))
    }

    /// The enum variant named by the path of a variant pattern matching a value of type `ty`, with its signature;
    /// `None` after reporting why the path is not a variant of that type.
    fn pat_variant(&mut self, path: &ast::Path, ty: TyId, span: Span) -> Option<(DefId, VariantSig)> {
        let name = path_str(path);
        let d = match self.lookup_path(path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Variant => d,
            Some(_) => {
                self.error(span, format!("`{}` is not an enum variant", name));
                return None;
            }
            None => {
                self.error(span, format!("cannot find enum variant `{}`", name));
                return None;
            }
        };
        let (parent, mut v) = self.variant_sig(d)?;
        match self.kind_of(ty) {
            TyKind::Enum { def, args } if def == parent => {
                for f in &mut v.fields {
                    *f = self.types.subst(*f, &args);
                }
                Some((d, v))
            }
            TyKind::Error => Some((d, v)),
            _ => {
                let ts = self.ty_str(ty);
                let en = self.program.def(parent).name.clone();
                self.error(span, format!("mismatched types: expected `{}`, found a variant of `{}`", ts, en));
                None
            }
        }
    }

    /// The pattern of error id `id` matching a value of type `ty`, which must be an error set containing it
    /// (`docs/language-reference/src/errors.md#matching-errors`).
    fn error_id_pat(&mut self, id: DefId, ty: TyId, span: Span, origin: ast::NodeId) -> PatId {
        let id_ty = self.error_id_ty(id);
        let kind = match self.kind_of(ty) {
            TyKind::Errset(_) if !self.errset_subset(id_ty, ty) => {
                self.report_id_not_in_set(id, ty, "", span);
                PatKind::Wild
            }
            TyKind::Errset(_) | TyKind::Error => PatKind::Const(id),
            _ => {
                let (ts, ids) = (self.ty_str(ty), self.error_id_str(id));
                self.error(span, format!("mismatched types: expected `{}`, found the error id `{}`", ts, ids));
                PatKind::Wild
            }
        };
        self.add_pat(kind, ty, span, origin)
    }

    /// How the binding `name` of a part of type `ty` obtains its value, and the type of the bound variable.
    fn binding_mode(&mut self, name: &ast::Ident, ty: TyId, cx: &PatCtx) -> (BindingMode, TyId) {
        if self.is_copy(ty) {
            return (BindingMode::Value, ty);
        }
        if cx.binds_links {
            if let TyKind::Owner(target) = self.kind_of(ty) {
                let lt = self.types.link(cx.mutable, target);
                return (BindingMode::Link { mutable: cx.mutable }, lt);
            }
            let ts = self.ty_str(ty);
            self.error_note(
                name.span,
                format!("cannot bind a value of the move type `{}` through a link", ts),
                "only copy types and owners (bound as links to their targets) can be bound through a link",
            );
        } else if let Some(why) = &cx.immovable {
            let ts = self.ty_str(ty);
            self.error_note(
                name.span,
                format!("cannot move the value of the move type `{}` out of this place: {}", ts, why),
                "match a link to the optional instead (`if some(x) = &place`); it binds owners as links",
            );
        }
        (BindingMode::Value, ty)
    }

    fn report_optional_pat_mismatch(&mut self, ty: TyId, span: Span) {
        let ts = self.ty_str(ty);
        self.error(span, format!("mismatched types: expected `{}`, found an optional pattern", ts));
    }

    /// The value of a literal pattern: `Ok(integer or char)`, `Err(bool)`; `None` after an error.
    fn lit_pat_value(&mut self, negative: bool, lit: &ast::Lit, ty: TyId, span: Span) -> Option<Result<i128, bool>> {
        let kind = self.kind_of(ty);
        if kind == TyKind::Error {
            return None;
        }
        let ts = self.ty_str(ty);
        match lit {
            ast::Lit::Int { value, suffix } => {
                let TyKind::Int(it) = kind else {
                    self.error(span, format!("mismatched types: expected `{}`, found an integer pattern", ts));
                    return None;
                };
                if let Some(s) = suffix
                    && int_suffix_ty(*s) != it
                {
                    self.error(
                        span,
                        format!("mismatched types: expected `{}`, found `{}`", ts, int_suffix_ty(*s).name()),
                    );
                    return None;
                }
                let v = if negative { -(*value as i128) } else { *value as i128 };
                let (lo, hi) = it.range();
                if v < lo || v > hi {
                    self.error(span, format!("integer literal `{}` does not fit in `{}`", v, ts));
                    return None;
                }
                Some(Ok(v))
            }
            ast::Lit::Char(c) if !negative => {
                if kind != TyKind::Char {
                    self.error(span, format!("mismatched types: expected `{}`, found `char`", ts));
                    return None;
                }
                Some(Ok(*c as i128))
            }
            ast::Lit::Bool(b) if !negative => {
                if kind != TyKind::Bool {
                    self.error(span, format!("mismatched types: expected `{}`, found `bool`", ts));
                    return None;
                }
                Some(Err(*b))
            }
            _ => {
                self.error(span, "only integer, character and boolean literals can be used as patterns");
                None
            }
        }
    }

    /// `match` (`docs/language-reference/src/expr/match.md`): the arms must be exhaustive; unreachable arms are warned about.
    pub(super) fn check_match(
        &mut self,
        scrutinee: &ast::Expr,
        arms: &[ast::MatchArm],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let (s, cx, ty) = self.check_scrutinee(scrutinee);
        let mut out = Vec::new();
        for arm in arms {
            self.b.push_scope();
            let mut bound = Vec::new();
            let pat = self.check_pat(&arm.pat, ty, &cx, &mut bound);
            let b = self.common.bool;
            let guard = arm.guard.as_ref().map(|g| self.check_coerce(g, b));
            let body = self.check_expr(&arm.body, ex);
            self.b.pop_scope();
            out.push(hir::Arm { pat, guard, body });
        }
        self.check_arms_coverage(&out, arms, ty, scrutinee.span);
        let mut bodies: Vec<ExprId> = out.iter().map(|a| a.body).collect();
        let ty = match self.branches_type(ex, &mut bodies) {
            Some(t) => {
                for (a, b) in out.iter_mut().zip(&bodies) {
                    a.body = *b;
                }
                t
            }
            None => {
                let found = self.quoted_types(&bodies);
                self.error(span, format!("the arms of `match` have incompatible types: {}", found));
                self.common.error
            }
        };
        self.add_expr(ExprKind::Match { scrutinee: s, arms: out }, ty, span, origin)
    }

    /// Warns about arms whose values are all matched by earlier (unguarded) arms, and reports a value of the
    /// scrutinee type `ty` that no arm matches (`exhaustiveness.rs`).
    fn check_arms_coverage(&mut self, out: &[hir::Arm], arms: &[ast::MatchArm], ty: TyId, scrutinee_span: Span) {
        let mut seen: Vec<PatId> = Vec::new();
        for (arm, ast_arm) in out.iter().zip(arms) {
            if !seen.is_empty() && !self.is_useful(&seen, arm.pat, ty) {
                let msg = "unreachable match arm: all its values are matched by earlier arms";
                let d = Diag::warning(self.module, ast_arm.pat.span, msg);
                self.diags.push(d);
            }
            if arm.guard.is_none() {
                seen.push(arm.pat);
            }
        }
        if let Some(w) = self.missing_value(&seen, ty) {
            self.error_note(
                scrutinee_span,
                format!("non-exhaustive match: `{}` not covered", w),
                "add an arm for the missing values, or a wildcard arm `_ => ..`",
            );
        }
    }
}
