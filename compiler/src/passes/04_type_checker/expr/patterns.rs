//! Patterns and `match` (`docs/language-reference/src/expr/match.md`); the exhaustiveness check is in `exhaustiveness.rs`.

use super::Expect;
use super::constant_patterns::{Bound, ConstantKey, PatternValue, path_of};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, BindingMode, Coercion, ExprId, ExprKind, LocalId, LocalKind, PatId, PatKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::{TakenOut, VariantSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, Program};
use crate::passes::type_checker::place::PlaceMut;
use crate::passes::type_checker::types::int_suffix_ty;
use crate::passes::type_checker::{Checker, path_str, plural};
use crate::utils::diag::{Diag, Fix, Label};
use crate::utils::why_moved;
use crate::utils::suggest::closest;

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
    /// the scrutinee is frozen: mutable links bound by value only read (`&mut U` binds as `&U`)
    pub frozen: bool,
    /// the scrutinee is frozen by a read-only owner: owners bound by value are frozen too (`*mut U` binds as `*U`)
    pub frozen_owners: bool,
    /// the shared global that freezes the scrutinee, if one does
    pub frozen_global: Option<DefId>,
    /// the pattern matches a part of the payload of an enum variant or an optional
    pub in_payload: bool,
    /// the pattern matches an element of a tuple (D153)
    pub in_tuple: bool,
    /// how many owners and links the pattern was looked through to match what they lead to
    pub pointers: usize,
    /// the `ext` type of the scrutinee, which is matched as its representation (D150)
    pub ext: Option<TyId>,
    /// the scrutinee is this place (not a temporary value): parts bound by value are taken out of it (D173)
    pub place: Option<Span>,
}

impl PatCtx {
    /// The context of the sub-patterns of a variant or `some` pattern.
    pub(super) fn payload(&self) -> PatCtx {
        PatCtx { in_payload: true, pointers: 0, ext: None, ..self.clone() }
    }

    /// The context of the sub-patterns of a tuple pattern.
    fn tuple_elements(&self) -> PatCtx {
        PatCtx { in_tuple: true, pointers: 0, ext: None, ..self.clone() }
    }
}

impl<'p> Checker<'p> {
    /// Checks the scrutinee of `match` or of a pattern condition (a place context) and returns it with the type
    /// that the patterns match:
    /// - a link to an optional (`&?T`, `&mut ?T`) is dereferenced; the patterns match the optional, owner payloads
    ///   are bound as links to their targets,
    /// - an optional place is matched by transfer, also if it is reached through a link (`*head`): a moved
    ///   payload leaves `none`, which requires a mutable place,
    /// - an enum place reached through a link binds owner payloads as links.
    ///
    /// A call of a fallible function matched by the `Result` patterns `pats` is stored as a result (D228).
    pub(super) fn check_scrutinee(&mut self, e: &ast::Expr, pats: &[&ast::Pat]) -> (ExprId, PatCtx, TyId) {
        self.b.outcome_use = Self::scrutinee_outcome_use(pats);
        let s = self.check_expr(e, Expect::None);
        self.scrutinee_of(s, e.span)
    }

    /// The scrutinee `s` (checked already, written at `span`) prepared for matching, as [`Self::check_scrutinee`].
    pub(super) fn scrutinee_of(&mut self, s: ExprId, span: Span) -> (ExprId, PatCtx, TyId) {
        // the values of an `ext` type are matched as values of its representation (D150)
        let written = self.ety(s);
        let s = self.representation(s);
        let t = self.ety_default(s);
        let ext = matches!(self.kind_of(written), TyKind::Ext { .. }).then_some(written);
        if let TyKind::Link { mutable, target } = self.kind_of(t)
            && matches!(self.kind_of(target), TyKind::Optional(_))
        {
            let d = self.deref_expr(s, target);
            let frozen = self.frozen(d).is_some();
            let cx = PatCtx {
                binds_links: true,
                mutable,
                immovable: None,
                frozen,
                frozen_owners: false,
                frozen_global: None,
                in_payload: false,
                in_tuple: false,
                pointers: 0,
                ext: None,
                place: None,
            };
            return (d, cx, target);
        }
        let through_link = self.through_link(s);
        let place_mut = self.place_mut(s);
        let place = place_mut.is_some().then_some(span);
        let optional = matches!(self.kind_of(t), TyKind::Optional(_));
        let mutable = place_mut == Some(PlaceMut::Mutable);
        let immovable = match place_mut {
            Some(PlaceMut::Immutable(why)) if through_link && optional => Some(why),
            _ => None,
        };
        let (frozen_by, frozen_owners) = (self.frozen(s), self.frozen_by_owner(s));
        let (frozen, frozen_global) = (frozen_by.is_some(), frozen_by.and_then(|at| self.frozen_global(at)));
        let binds_links = through_link && !optional;
        let cx = PatCtx {
            binds_links,
            mutable,
            immovable,
            frozen,
            frozen_owners,
            frozen_global,
            in_payload: false,
            in_tuple: false,
            pointers: 0,
            ext,
            place,
        };
        (s, cx, t)
    }

    /// The scrutinee `s` as the arms with the patterns `pats` hold it: if one of them binds a part in place and `s`
    /// lies behind a link, it is reached through a temporary link of the arm's own, so that `match a.items[i]` is
    /// `match &mut a.items[i]` (`&` if no binding writes). The arm then holds its view on the storage the matched value
    /// lies in (the elements of `a.items`, not `a`), and on the same storage until it ends, whatever happens to `a`
    /// or `i` meanwhile.
    pub(super) fn linked_scrutinee(&mut self, s: ExprId, pats: &[PatId]) -> ExprId {
        let modes: Vec<bool> = pats.iter().flat_map(|p| self.in_place_modes(*p)).collect();
        if modes.is_empty() || !self.reached_again(s) {
            return s;
        }
        let ty = self.ety(s);
        let (place, target) = match self.kind_of(ty) {
            TyKind::Link { target, .. } => (self.deref_expr(s, target), target),
            _ => (s, ty),
        };
        let mutable = modes.contains(&true);
        let link_ty = self.types.link(mutable, target);
        let link = self.add_derived_expr(ExprKind::Link { mutable, place }, link_ty, s);
        self.deref_expr(link, target)
    }

    /// Whether each in-place binding of the pattern `p` writes.
    fn in_place_modes(&self, p: PatId) -> Vec<bool> {
        match &self.b.pat(p).kind {
            PatKind::Binding { mode: BindingMode::Link { mutable, in_place: true }, .. } => vec![*mutable],
            PatKind::Some(sub) | PatKind::Member { pat: sub, .. } => self.in_place_modes(*sub),
            PatKind::Variant { fields: subs, .. } | PatKind::Tuple(subs) | PatKind::Or(subs) => {
                subs.iter().flat_map(|sub| self.in_place_modes(*sub)).collect()
            }
            PatKind::Binding { .. }
            | PatKind::Wild
            | PatKind::Lit { .. }
            | PatKind::Range { .. }
            | PatKind::Bool(_)
            | PatKind::None
            | PatKind::Const(_) => Vec::new(),
        }
    }

    /// Whether evaluating the place `s` again may lead to other storage, or `s` lies in other storage than the
    /// target of its last link: it is reached through an element of an array or slice, an owner, or a link that can be
    /// changed. A link in a temporary or in an immutable variable stays what it is.
    fn reached_again(&mut self, s: ExprId) -> bool {
        let ty = self.ety(s);
        let holds_link = matches!(self.kind_of(ty), TyKind::Link { .. });
        match self.ex(s).kind.clone() {
            ExprKind::Local(l) => holds_link && self.b.locals[l.0 as usize].mutable,
            ExprKind::Static(_) => holds_link,
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => holds_link || self.reached_again(base),
            ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => self.reached_again(expr),
            ExprKind::Deref(base) => {
                let base_ty = self.ety(base);
                !matches!(self.kind_of(base_ty), TyKind::Link { .. }) || self.reached_again(base)
            }
            ExprKind::Index { base, .. } => {
                let base_ty = self.ety(base);
                !matches!(self.kind_of(base_ty), TyKind::Array { .. }) || self.reached_again(base)
            }
            _ => false,
        }
    }

    /// Checks pattern `p` against a scrutinee of type `ty`; the names bound so far in the whole pattern are
    /// collected in `bound`.
    pub(super) fn check_pat(&mut self, p: &ast::Pat, ty: TyId, cx: &PatCtx, bound: &mut Vec<(String, Span)>) -> PatId {
        let (span, origin) = (p.span, p.id);
        let ty = self.resolve(ty);
        if let Some((target, inner_cx)) = self.variant_pat_through_pointer(p, ty, cx) {
            return self.check_pat(p, target, &inner_cx, bound);
        }
        let kind = self.kind_of(ty);
        let is_err = kind == TyKind::Error;
        if let ast::PatKind::Binding { is_mut, name } = &p.kind
            && self.scrutinee_variant(&name.name, ty).is_some()
        {
            if *is_mut {
                let d = self
                    .err(p.span, format!("`mut` cannot be applied to the variant `{}`", name.name))
                    .note(format!("`{}` names a variant of the matched enum, not a new variable", name.name))
                    .fix(Fix::replace("remove `mut`", Span::new(p.span.lo, name.span.lo), ""));
                self.emit(d);
            }
            return self.check_pat(&ast::Pat { kind: ast::PatKind::Path(path_of(name)), ..p.clone() }, ty, cx, bound);
        }
        // the name of a constant stands for its value; with `mut` it is a variable that would hide the constant
        if let ast::PatKind::Binding { is_mut: false, name } = &p.kind
            && self.names_constant(&path_of(name), ty)
        {
            return self.check_pat(&ast::Pat { kind: ast::PatKind::Path(path_of(name)), ..p.clone() }, ty, cx, bound);
        }
        let mut key = None;
        let pk = match &p.kind {
            ast::PatKind::Wild => PatKind::Wild,
            ast::PatKind::Binding { is_mut, name } => self.check_binding_pat(name, *is_mut, ty, cx, bound),
            ast::PatKind::Lit { negative: false, lit: ast::Lit::Str(text) } => {
                self.string_pattern(vec![text.clone()], ty, (span, origin))
            }
            ast::PatKind::Lit { negative, lit } => match self.lit_pat_value(*negative, lit, ty, span) {
                Some(Ok(v)) => PatKind::Lit { value: v },
                Some(Err(b)) => PatKind::Bool(b),
                None => PatKind::Wild,
            },
            ast::PatKind::Range { lo, hi, inclusive } => {
                let (kind, constants) = self.check_range_pat((lo, hi), *inclusive, ty, cx, span);
                key = constants;
                kind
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
                TyKind::Optional(t) => PatKind::Some(self.check_pat(inner, t, &cx.payload(), bound)),
                _ => {
                    if !is_err {
                        self.report_optional_pat_mismatch(ty, span);
                    }
                    let e = self.common.error;
                    PatKind::Some(self.check_pat(inner, e, cx, bound))
                }
            },
            ast::PatKind::Path(path) => {
                match self.variant_by_path(path, "", span) {
                    Ok(Some((id, _))) => return self.variant_pat(id, ty, span, origin),
                    Err(()) => return self.add_pat(PatKind::Wild, ty, span, origin),
                    Ok(None) => {}
                }
                if let Some(v) = self.set_variant_by_path(path, ty) {
                    return self.variant_pat(v, ty, span, origin);
                }
                match self.constant_pat(path, ty, cx, (span, origin)) {
                    Some((kind, constant)) => {
                        key = constant;
                        kind
                    }
                    None => self.check_const_pat(path, ty, span),
                }
            }
            ast::PatKind::Variant { path, fields } => self.check_variant_payload_pat(path, fields, ty, cx, bound, span),
            ast::PatKind::Tuple(elems) => self.check_tuple_pat(elems, ty, cx, bound, span),
            ast::PatKind::Or(alts) => match self.string_alternatives(alts, ty, cx) {
                Some(texts) => self.string_pattern(texts, ty, (span, origin)),
                None => self.check_or_pat(alts, ty, cx, span),
            },
            ast::PatKind::Typed { ty: written, binding } => self.check_type_pat(written, binding, ty, cx, bound, span),
        };
        let id = self.add_pat(pk, ty, span, origin);
        if let Some(key) = key {
            self.b.constant_keys.insert(id, key);
        }
        id
    }

    /// The binding `name` (`mut` if `is_mut`) of a part of type `ty`: declares its local; reports a name bound twice
    /// in the pattern (`bound` holds the names bound so far).
    pub(super) fn check_binding_pat(
        &mut self,
        name: &ast::Ident,
        is_mut: bool,
        ty: TyId,
        cx: &PatCtx,
        bound: &mut Vec<(String, Span)>,
    ) -> PatKind {
        if let Some((_, first)) = bound.iter().find(|(n, _)| *n == name.name) {
            let d = self
                .err(name.span, format!("`{}` is bound more than once in this pattern", name.name))
                .local_label(*first, format!("`{}` is first bound here", name.name))
                .hint("give the bindings different names, or match the second part with `_`");
            self.emit(d);
        }
        bound.push((name.name.clone(), name.span));
        let (mode, lty) = self.binding_mode(name, is_mut, ty, cx);
        let l = self.b.add_local(&name.name, lty, is_mut, LocalKind::Binding, name.span);
        if let (BindingMode::Value, Some(place)) = (mode, cx.place)
            && let copied = self.is_copy(lty)
            // a copy of a part behind a link is not changed by mistake: `mut` changes the part itself
            && (!copied || cx.mutable && !cx.binds_links)
        {
            self.b.taken_out_bindings.push(TakenOut { local: l, place, copied, mutable: cx.mutable });
        }
        if let (BindingMode::Value, Some(global)) = (mode, cx.frozen_global)
            && lty != ty
        {
            self.b.shared_global_links.push((l, global));
        }
        if let BindingMode::Link { in_place: true, .. } = mode {
            // the binding denotes the matched part itself
            self.b.info_mut(l).lock_alias = true;
        }
        self.declare_local(&name.name, l, name.span);
        PatKind::Binding { local: l, mode }
    }

    /// The range pattern `lo..hi` (`lo..=hi` if `inclusive`) against a scrutinee of type `ty`, with the constants that
    /// bound it: its bounds must be literals or constants and the range must not be empty.
    fn check_range_pat(
        &mut self,
        (lo, hi): (&ast::Pat, &ast::Pat),
        inclusive: bool,
        ty: TyId,
        cx: &PatCtx,
        span: Span,
    ) -> (PatKind, Option<ConstantKey>) {
        let (Some(lo), Some(hi)) = (self.range_pat_bound(lo, ty, cx), self.range_pat_bound(hi, ty, cx)) else {
            return (PatKind::Wild, None);
        };
        let (l, h) = (lo.1, hi.1);
        if (inclusive && l > h) || (!inclusive && l >= h) {
            let d = self
                .err(span, "this range pattern is empty")
                .note(format!("no value lies in the range from {l} to {h}"))
                .hint("swap the bounds, or use `..=` to include the upper bound");
            self.emit(d);
        }
        (PatKind::Range { lo: l, hi: h, inclusive }, ConstantKey::range(lo, hi, inclusive))
    }

    /// The bound `q` of a range pattern against a scrutinee of type `ty`; `None` after an error.
    fn range_pat_bound(&mut self, q: &ast::Pat, ty: TyId, cx: &PatCtx) -> Option<Bound> {
        let value = match &q.kind {
            ast::PatKind::Lit { negative, lit } => match self.lit_pat_value(*negative, lit, ty, q.span)? {
                Ok(v) => return Some((None, v)),
                Err(_) => None,
            },
            ast::PatKind::Path(path) if self.names_constant(path, ty) => {
                let constant = self.named_value(path, ty, cx, (q.span, q.id))?;
                match constant.value {
                    PatternValue::Number(v) => return Some((constant.open_def(), v)),
                    PatternValue::Bool(_) => None,
                    PatternValue::Text(_) | PatternValue::Variant(_) => Some("a number or character"),
                }
            }
            ast::PatKind::Path(path) => {
                if self.lookup_path(path).is_none() {
                    self.report_unknown_pattern_name(path, ty, true, q.span);
                    return None;
                }
                Some("a literal or a constant")
            }
            _ => Some("a literal or a constant"),
        };
        match value {
            None => {
                self.error_hint(q.span, "range patterns are not allowed for `u1`", "match `true` and `false` separately")
            }
            Some(needed) => {
                let d = self
                    .err(q.span, format!("the bound of a range pattern must be {needed}"))
                    .note("the values a pattern matches are known at compile time")
                    .hint("write an integer or character, or test the value in a guard (`if ..`)");
                self.emit(d);
            }
        }
        None
    }

    /// The path `path` in a pattern that names no variant directly: a variant of the scrutinee's enum without a
    /// payload (matched as a constant).
    fn check_const_pat(&mut self, path: &ast::Path, ty: TyId, span: Span) -> PatKind {
        match self.pat_variant(path, ty, span) {
            Some((_, v)) if !v.fields.is_empty() => {
                let name = path_str(path);
                let n = vec!["_"; v.fields.len()].join(", ");
                let d = self
                    .err(span, format!("the variant `{}` has a payload", name))
                    .with_label_opt(self.variant_label(path, ty))
                    .note("a variant with a payload is matched with one pattern per payload field")
                    .hint(format!("list one pattern per payload field: `{}({})`", name, n));
                self.emit(d);
                PatKind::Wild
            }
            Some((d, _)) => PatKind::Const(d),
            None => PatKind::Wild,
        }
    }

    /// The variant pattern `path(fields)`: one sub-pattern per payload field.
    fn check_variant_payload_pat(
        &mut self,
        path: &ast::Path,
        fields: &[ast::Pat],
        ty: TyId,
        cx: &PatCtx,
        bound: &mut Vec<(String, Span)>,
        span: Span,
    ) -> PatKind {
        let error = self.common.error;
        let Some((d, v)) = self.pat_variant(path, ty, span) else {
            for f in fields {
                self.check_pat(f, error, cx, bound);
            }
            return PatKind::Wild;
        };
        if v.fields.is_empty() {
            let d = self
                .err(span, format!("the variant `{}` has no payload", path_str(path)))
                .with_label_opt(self.variant_label(path, ty))
                .hint(format!("match it without parentheses: `{}`", path_str(path)));
            self.emit(d);
        } else if v.fields.len() != fields.len() {
            let msg = format!(
                "the variant `{}` has {}, but the pattern has {}",
                path_str(path),
                plural(v.fields.len(), "payload field"),
                plural(fields.len(), "sub-pattern")
            );
            let d = self
                .err(span, msg)
                .with_label_opt(self.variant_label(path, ty))
                .hint("write one sub-pattern per payload field (`_` for the fields you do not need)");
            self.emit(d);
        }
        let subs = fields
            .iter()
            .enumerate()
            .map(|(i, f)| self.check_pat(f, v.fields.get(i).copied().unwrap_or(error), &cx.payload(), bound))
            .collect();
        let arity_ok = v.fields.len() == fields.len();
        if arity_ok { PatKind::Variant { def: d, fields: subs } } else { PatKind::Wild }
    }

    /// The alternatives `alts` of `|`: they cannot bind variables, and texts can only be alternatives of
    /// each other (handled by the caller).
    fn check_or_pat(&mut self, alts: &[ast::Pat], ty: TyId, cx: &PatCtx, span: Span) -> PatKind {
        let strings_before = self.b.string_patterns.len();
        let mut ids = Vec::new();
        for a in alts {
            let mut inner_bound = Vec::new();
            ids.push(self.check_pat(a, ty, cx, &mut inner_bound));
            if !inner_bound.is_empty() {
                let d = self
                    .err(a.span, "the alternatives of `|` cannot bind variables")
                    .note("only one alternative matches, so the bindings of the others would have no value")
                    .hint("match the alternatives in separate arms, or replace the bindings by `_`");
                self.emit(d);
            }
        }
        if self.b.string_patterns.len() > strings_before {
            self.b.string_patterns.truncate(strings_before);
            let d = self
                .err(span, "string patterns can be alternatives of `|` only with other string literals")
                .note("a string pattern is tested after the rest of the pattern has matched")
                .hint("write the alternatives as separate arms");
            self.emit(d);
        }
        PatKind::Or(ids)
    }

    /// The variant named `name` of the enum that a scrutinee of type `ty` holds (directly, or through an owner or a
    /// link): a bare name in a pattern names it (D116).
    fn scrutinee_variant(&mut self, name: &str, ty: TyId) -> Option<DefId> {
        let target = self.pointee_or_self(ty);
        self.enum_variant_named(target, name)
    }

    /// The target of the owner or link type `ty`, else `ty` itself.
    fn pointee_or_self(&mut self, ty: TyId) -> TyId {
        match self.kind_of(ty) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => target,
            _ => ty,
        }
    }

    /// The variant named by `path` in a pattern matching a value of type `ty`: a single name is looked up among the
    /// variants of the scrutinee first (D116), then in scope like any other path.
    fn pat_path_target(&mut self, path: &ast::Path, ty: TyId) -> Option<Binding> {
        let bare = match path.segments.as_slice() {
            [name] => {
                let target = self.pointee_or_self(ty);
                self.report_ambiguous_bare_variant(target, &name.name, path.span);
                self.scrutinee_variant(&name.name, ty)
            }
            _ => None,
        };
        bare.map(Binding::Def).or_else(|| self.lookup_expected_path(path, Some(ty)))
    }

    /// A variant pattern matching an owner or a link to an enum (a nested pattern on a payload such as `*Expr`)
    /// matches the enum it points to: its type and the context for its sub-patterns; so does a tuple pattern
    /// matching an owner or a link to a tuple (D153). Through a link, owners are bound as links and other move types
    /// cannot be bound (D12).
    fn variant_pat_through_pointer(&mut self, p: &ast::Pat, ty: TyId, cx: &PatCtx) -> Option<(TyId, PatCtx)> {
        let tuple = matches!(p.kind, ast::PatKind::Tuple(_));
        if !tuple && !matches!(p.kind, ast::PatKind::Variant { .. } | ast::PatKind::Path(_)) {
            return None;
        }
        let pointers = cx.pointers + 1;
        let (target, cx) = match self.kind_of(ty) {
            TyKind::Owner { mutable, target: t } => {
                let (frozen, frozen_owners) = (cx.frozen || !mutable, cx.frozen_owners || !mutable);
                (t, PatCtx { frozen, frozen_owners, pointers, ..cx.clone() })
            }
            TyKind::Link { mutable, target } => {
                let frozen = cx.frozen || !mutable;
                let mutable = mutable && !cx.frozen;
                let frozen_owners = false;
                (target, PatCtx { binds_links: true, mutable, immovable: None, frozen, frozen_owners, pointers, ..cx.clone() })
            }
            _ => return None,
        };
        let matched = match self.kind_of(target) {
            TyKind::Enum { .. } => !tuple,
            TyKind::Tuple(_) => tuple,
            _ => false,
        };
        matched.then_some((target, cx))
    }

    /// The tuple pattern `(p, q, ..)` (at `span`) matching a value of type `ty`: one sub-pattern per element.
    fn check_tuple_pat(
        &mut self,
        elems: &[ast::Pat],
        ty: TyId,
        cx: &PatCtx,
        bound: &mut Vec<(String, Span)>,
        span: Span,
    ) -> PatKind {
        let elem_tys = match self.kind_of(ty) {
            TyKind::Tuple(tys) if tys.len() == elems.len() => Some(tys),
            TyKind::Tuple(tys) => {
                let ts = self.ty_str(ty);
                let msg = format!(
                    "the tuple has {}, but the pattern has {}",
                    plural(tys.len(), "element"),
                    plural(elems.len(), "sub-pattern")
                );
                let d = self
                    .err(span, msg)
                    .note(format!("the matched value has type `{ts}`"))
                    .hint("write one sub-pattern per element (`_` for the elements you do not need)");
                self.emit(d);
                None
            }
            TyKind::Error => None,
            _ => {
                let ts = self.ty_str(ty);
                self.pattern_mismatch(span, &ts, "a tuple pattern");
                None
            }
        };
        let error = self.common.error;
        let subs: Vec<PatId> = elems
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let t = elem_tys.as_ref().map_or(error, |tys| tys[i]);
                self.check_pat(p, t, &cx.tuple_elements(), bound)
            })
            .collect();
        if elem_tys.is_some() { PatKind::Tuple(subs) } else { PatKind::Wild }
    }

    /// The enum variant named by the path of a variant pattern matching a value of type `ty`, with its signature;
    /// `None` after reporting why the path is not a variant of that type.
    fn pat_variant(&mut self, path: &ast::Path, ty: TyId, span: Span) -> Option<(DefId, VariantSig)> {
        let name = path_str(path);
        let d = match self.pat_path_target(path, ty) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Variant => d,
            Some(_) => {
                let d = self
                    .err(span, format!("`{}` is neither an enum variant nor a constant", name))
                    .note("a pattern with a path matches a variant or the value of a constant")
                    .hint("bind the value with a plain name, or name a variant: `Enum::Variant`");
                self.emit(d);
                return None;
            }
            None => {
                self.report_unknown_pattern_name(path, ty, false, span);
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
            // a variant of an enum of a set that holds values (D228)
            TyKind::EnumSet(_) if self.set_atoms(ty).contains(&parent) => Some((d, v)),
            TyKind::EnumSet(_) => {
                self.report_id_not_in_set(d, ty, "", span);
                None
            }
            _ => {
                let ts = self.ty_str(ty);
                let en = self.program.def(parent).name.clone();
                self.pattern_mismatch(span, &ts, &format!("a variant of `{en}`"));
                None
            }
        }
    }

    /// The variant named by `path` in a pattern matching a value of the enum set type `ty` (D228): it is matched by
    /// its variant id like a variant. `None` for other paths and scrutinee types.
    fn set_variant_by_path(&mut self, path: &ast::Path, ty: TyId) -> Option<DefId> {
        if !matches!(self.kind_of(ty), TyKind::EnumSet(_)) {
            return None;
        }
        if let Some(v) = self.numbered_variant(path, Some(ty)) {
            return Some(v);
        }
        // a variant without payload of an enum with payloads, in a set that holds values
        match self.lookup_expected_path(path, Some(ty))? {
            Binding::Def(d) if self.program.def(d).kind == DefKind::Variant => {
                let without_payload = self.variant_sig(d).is_some_and(|(_, v)| v.fields.is_empty());
                (without_payload && self.set_holds_values(ty)).then_some(d)
            }
            _ => None,
        }
    }

    /// The pattern of variant `id` matching a value of type `ty`, which must be an enum set type
    /// containing it (`docs/language-reference/src/errors.md#matching-errors`).
    fn variant_pat(&mut self, id: DefId, ty: TyId, span: Span, origin: ast::NodeId) -> PatId {
        let id_ty = self.variant_ty(id);
        let kind = match self.kind_of(ty) {
            TyKind::EnumSet(_) if !self.set_subset(id_ty, ty) => {
                self.report_id_not_in_set(id, ty, "", span);
                PatKind::Wild
            }
            TyKind::EnumSet(_) | TyKind::Error => PatKind::Const(id),
            // a variant named through an alias of a set (`U::X`) matching a value of its own enum
            TyKind::Enum { def, .. } if self.program.def(id).parent == Some(def) => PatKind::Const(id),
            _ => {
                let (ts, ids) = (self.ty_str(ty), self.variant_str(id));
                self.pattern_mismatch(span, &ts, &format!("the variant `{ids}`"));
                PatKind::Wild
            }
        };
        self.add_pat(kind, ty, span, origin)
    }

    /// How the binding `name` (declared `mut` if `is_mut`) of a part of type `ty` obtains its value, and the type of
    /// the bound variable.
    fn binding_mode(&mut self, name: &ast::Ident, is_mut: bool, ty: TyId, cx: &PatCtx) -> (BindingMode, TyId) {
        if self.is_copy(ty) {
            // a `mut` binding of a copy payload matched through a mutable link is bound in place (D187): assigning
            // to it changes the matched value, as for a move-type payload (a copy would silently lose the change)
            if is_mut && self.binds_in_place(cx) {
                return (BindingMode::Link { mutable: true, in_place: true }, self.types.link(true, ty));
            }
            // a mutable link copied out of a frozen value only reads
            let ty = if cx.frozen { self.freeze_ty(ty, false) } else { ty };
            return (BindingMode::Value, ty);
        }
        if cx.binds_links {
            if let TyKind::Owner { mutable, target } = self.kind_of(ty) {
                // the target of a read-only owner is only linked to for reading
                let mutable = cx.mutable && mutable && !cx.frozen;
                let lt = self.types.link(mutable, target);
                return (BindingMode::Link { mutable, in_place: false }, lt);
            }
            // other move types are bound in place, like a `lock` binding (D121), unless they are elements of tuples
            // outside of any payload: no assignment changes the shape of a tuple, so the binding is an ordinary link
            // to the element, like a link from unpacking (D145, D153)
            let mutable = cx.mutable && !cx.frozen;
            let in_place = !cx.in_tuple || cx.in_payload;
            return (BindingMode::Link { mutable, in_place }, self.types.link(mutable, ty));
        }
        if let Some(why) = &cx.immovable {
            let ts = self.ty_str(ty);
            let d = self
                .err(name.span, format!("cannot move the value of the move type `{}` out of this place: {}", ts, why))
                .note("binding the payload moves it out of the matched place")
                .hint("match a link to the optional instead (`if some(x) = &place`); it binds owners as links");
            let d = why_moved::explain_move(self, d, ty);
            self.emit(d);
        }
        // parts moved out of a frozen value stay frozen
        let ty = if cx.frozen { self.freeze_ty(ty, cx.frozen_owners) } else { ty };
        (BindingMode::Value, ty)
    }

    /// The variables that the pattern `p` binds by value.
    fn value_bindings(&self, p: PatId) -> Vec<LocalId> {
        match &self.b.pat(p).kind {
            PatKind::Binding { local, mode: BindingMode::Value } => vec![*local],
            PatKind::Some(sub) | PatKind::Member { pat: sub, .. } => self.value_bindings(*sub),
            PatKind::Variant { fields: subs, .. } | PatKind::Tuple(subs) | PatKind::Or(subs) => {
                subs.iter().flat_map(|sub| self.value_bindings(*sub)).collect()
            }
            PatKind::Binding { mode: BindingMode::Link { .. }, .. }
            | PatKind::Wild
            | PatKind::Lit { .. }
            | PatKind::Range { .. }
            | PatKind::Bool(_)
            | PatKind::None
            | PatKind::Const(_) => Vec::new(),
        }
    }

    /// Whether a part matched in the context `cx` can be bound in place and written: it is reached through a
    /// mutable link that is not frozen, and it is not an element of a tuple outside of any payload (those are bound
    /// as ordinary links, see [`Self::binding_mode`]).
    fn binds_in_place(&self, cx: &PatCtx) -> bool {
        cx.binds_links && cx.mutable && !cx.frozen && (!cx.in_tuple || cx.in_payload)
    }

    fn report_optional_pat_mismatch(&mut self, ty: TyId, span: Span) {
        let ts = self.ty_str(ty);
        self.pattern_mismatch(span, &ts, "an optional pattern");
    }

    /// Reports a pattern that cannot match a value of type `ts`; `found` describes the pattern.
    fn pattern_mismatch(&mut self, span: Span, ts: &str, found: &str) {
        let d = self
            .err(span, format!("mismatched types: expected `{ts}`, found {found}"))
            .note(format!("the matched value has type `{ts}`, so every pattern must match values of that type"))
            .hint(format!("write a pattern for a `{ts}`, or `_`"));
        self.emit(d);
    }

    /// A label at the declaration of the variant `path` names, if it names one.
    fn variant_label(&mut self, path: &ast::Path, ty: TyId) -> Option<Label> {
        let Some(Binding::Def(d)) = self.pat_path_target(path, ty) else { return None };
        let n = self.variant_sig(d)?.1.fields.len();
        Some(self.def_label(d, format!("`{}` is declared here with {}", path_str(path), plural(n, "payload field"))))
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
                    self.pattern_mismatch(span, &ts, "an integer pattern");
                    return None;
                };
                if let Some(s) = suffix
                    && int_suffix_ty(*s) != it
                {
                    self.pattern_mismatch(span, &ts, &format!("`{}`", int_suffix_ty(*s).name()));
                    return None;
                }
                let v = if negative { -(*value as i128) } else { *value as i128 };
                let (lo, hi) = it.range();
                if v < lo || v > hi {
                    let d = self
                        .err(span, format!("integer literal `{}` does not fit in `{}`", v, ts))
                        .note(format!("`{ts}` holds the values from {lo} to {hi}"))
                        .hint("remove the arm (no value can match it), or match a wider type");
                    self.emit(d);
                    return None;
                }
                Some(Ok(v))
            }
            ast::Lit::Char(c) if !negative => {
                if kind != TyKind::Char {
                    self.pattern_mismatch(span, &ts, "`char`");
                    return None;
                }
                Some(Ok(*c as i128))
            }
            ast::Lit::Bool(b) if !negative => {
                if kind != TyKind::Bool {
                    self.pattern_mismatch(span, &ts, "`u1`");
                    return None;
                }
                Some(Err(*b))
            }
            _ => {
                let d = self
                    .err(span, "only integer, character and boolean literals can be used as patterns")
                    .note("strings and floating point numbers have no exact match at compile time")
                    .hint("compare the value in a guard (`x if x == ..`) or with `if`");
                self.emit(d);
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
        let pats: Vec<&ast::Pat> = arms.iter().map(|a| &a.pat).collect();
        let (s, cx, ty) = self.check_scrutinee(scrutinee, &pats);
        let mut out = Vec::new();
        let mut known = Vec::new();
        for arm in arms {
            self.b.push_scope();
            let mut bound = Vec::new();
            let errors = self.diags.errors().count();
            self.b.unguarded_pattern = arm.guard.is_none().then_some(arm.pat.span);
            let pat = self.check_pat(&arm.pat, ty, &cx, &mut bound);
            self.b.unguarded_pattern = None;
            let unknown = std::mem::take(&mut self.b.unknown_pattern) || self.diags.errors().count() > errors;
            known.push(!unknown);
            let b = self.common.bool;
            let outer = self.b.guard_bindings.len();
            let bindings = self.value_bindings(pat);
            self.b.guard_bindings.extend(bindings);
            let guard = arm.guard.as_ref().map(|g| self.check_coerce(g, b));
            self.b.guard_bindings.truncate(outer);
            let guard = self.with_string_tests(guard);
            let body = self.check_expr(&arm.body, ex);
            self.b.pop_scope();
            out.push(hir::Arm { pat, guard, body });
        }
        let pats: Vec<PatId> = out.iter().map(|a| a.pat).collect();
        let s = self.linked_scrutinee(s, &pats);
        // a scrutinee that was reported already has no values to cover
        if !matches!(self.kind_of(ty), TyKind::Error) {
            self.check_arms_coverage(&out, &known, arms, ty, scrutinee.span);
        }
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
                let mut d = self.err(span, format!("the arms of `match` have incompatible types: {}", found));
                for b in &bodies {
                    let ts = self.ety(*b);
                    let ts = self.ty_str(ts);
                    d = d.local_label(self.ex(*b).span, format!("this arm has type `{ts}`"));
                }
                let d = d
                    .note("the value of a `match` is the value of the arm taken, so all arms need one type")
                    .hint("convert the arms to one type (e.g. with `as`), or declare the expected type");
                self.emit(d);
                self.common.error
            }
        };
        self.add_expr(ExprKind::Match { scrutinee: s, arms: out }, ty, span, origin)
    }

    /// Warns about arms whose values are all matched by earlier (unguarded) arms, and reports a value of the
    /// scrutinee type `ty` that no arm matches (`exhaustiveness.rs`). The values of the arms whose patterns are not
    /// `known`, because they have errors or wait for a later stage of constants, are unknown: nothing is said about
    /// them, nor about values they may match.
    fn check_arms_coverage(
        &mut self,
        out: &[hir::Arm],
        known: &[bool],
        arms: &[ast::MatchArm],
        ty: TyId,
        scrutinee_span: Span,
    ) {
        let mut seen: Vec<PatId> = Vec::new();
        // the first arm that is only a new variable
        let mut catch_all: Option<&ast::Ident> = None;
        for ((arm, ast_arm), _) in out.iter().zip(arms).zip(known).filter(|(_, known)| **known) {
            let unreachable = !seen.is_empty()
                && !self.is_useful(&seen, arm.pat, ty)
                && !self.is_reachable_in_principle(&seen, arm.pat, ty);
            if unreachable {
                let msg = "unreachable match arm: all its values are matched by earlier arms";
                let mut d = Diag::warning(self.module, ast_arm.pat.span, msg);
                if let Some(name) = catch_all {
                    let variable = format!("`{}` is a new variable, which every value fits", name.name);
                    d = d.local_label(name.span, variable);
                    if let Some(meant) = self.constant_or_variant_like(&name.name, ty) {
                        d = d.hint(format!("a similar name exists: `{meant}`"));
                    }
                } else if let Some(first) = seen.iter().copied().find(|p| !self.is_useful(&[*p], arm.pat, ty)) {
                    d = d.local_label(self.b.pat(first).span, "this arm matches them already");
                }
                self.diags.push(d.hint("remove the arm, or move it before the arms that match its values"));
            }
            if arm.guard.is_none() {
                seen.push(arm.pat);
                if let (PatKind::Binding { .. }, ast::PatKind::Binding { name, .. }) =
                    (&self.b.pat(arm.pat).kind, &ast_arm.pat.kind)
                {
                    catch_all.get_or_insert(name);
                }
            }
        }
        if known.contains(&false) {
            return;
        }
        if let Some(w) = self.missing_value(&seen, ty) {
            let ts = self.ty_str(ty);
            let d = self
                .err(scrutinee_span, format!("non-exhaustive match: `{}` not covered", w))
                .note(format!("a `match` must have an arm for every value of `{ts}`; no arm matches `{w}`"))
                .hint("add an arm for the missing values, or a wildcard arm `_ => ..`");
            self.emit(d);
        }
    }

    /// The variant of the matched type `ty` or the visible constant that the new variable `name` may be a misspelling
    /// of.
    fn constant_or_variant_like(&mut self, name: &str, ty: TyId) -> Option<String> {
        let variants = match self.pointee_or_self(ty) {
            t if let TyKind::Enum { def, .. } = self.kind_of(t) => self.program.children(def).to_vec(),
            _ => Vec::new(),
        };
        let variants = variants.iter().map(|v| self.program.def(*v).name.as_str());
        closest(name, variants.chain(visible_constants(self.program, self.module))).map(str::to_string)
    }
}

/// The names of the globals that can be named alone in `module`.
pub(in crate::passes::type_checker) fn visible_constants(program: &Program, module: ModuleId) -> impl Iterator<Item = &str> {
    program.visible_names(module).into_iter().filter(move |n| {
        matches!(program.lookup(module, n), Some(Binding::Def(d)) if program.def(d).kind == DefKind::Static)
    })
}
