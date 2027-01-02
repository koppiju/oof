//! Constants as patterns (`docs/language-reference/src/expr/match.md#constants`): a name of an immutable global or of
//! an associated constant stands for its value, as if the value were written in its place. So a constant fits wherever
//! a literal of its value does, also as a bound of a range, and the later passes see literal patterns only.
//!
//! What can be matched: integers, `char`, `u1`, texts (`[]char`) and variants without payload, if the type checker
//! knows the value. Every other constant is an error that names the reason and shows the guard to write instead.

use super::patterns::PatCtx;
use super::unparen;
use crate::datastructures::const_values::Uncomputed;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Lit, PatKind, PatternConstant};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::const_scalars::ConstValue;
use crate::passes::type_checker::consts::common_int_ty;
use crate::passes::type_checker::{Checker, name_span, path_str};
use crate::utils::diag::{Diag, Fix, Label};

/// What a name in a pattern stands for, other than a variant or a new variable.
#[derive(Debug, Clone)]
enum Named {
    /// a global variable (`NOT_FOUND`, `codes::NOT_FOUND`), which may be mutable
    Global(DefId),
    /// an associated constant with the type arguments of its impl (`i64::MAX`, `Self::LIMIT`)
    Associated(DefId, Vec<TyId>),
    /// a const parameter (`N` of `[usize N]`)
    Parameter,
}

/// The value of a constant, as far as patterns can match it.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum PatternValue {
    /// an integer or `char`
    Number(i128),
    Bool(bool),
    Text(Vec<u8>),
    /// a variant without payload
    Variant(DefId),
}

/// The value of a constant that a pattern names.
#[derive(Debug, Clone)]
pub(super) struct NamedValue {
    def: DefId,
    pub(super) value: PatternValue,
    /// whether `value` is a choice of the program that another version or system may make differently: every global,
    /// not the limits of the number types (`u8::MAX`)
    open: bool,
}

impl NamedValue {
    /// The constant, if its value is open ([`ConstantKey`]).
    pub(super) fn open_def(&self) -> Option<DefId> {
        self.open.then_some(self.def)
    }
}

/// A bound of a range: its constant, if one is named whose value is open, and its value.
pub(super) type Bound = (Option<DefId>, i128);

/// The constants that a pattern is written with. Two patterns with equal keys match the same values whatever the values
/// of the constants are; patterns with different keys may only happen to overlap (`exhaustiveness.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::passes::type_checker) enum ConstantKey {
    Value(DefId),
    Range { lo: Bound, hi: Bound, inclusive: bool },
}

impl ConstantKey {
    /// The key of the range `lo..hi` (`lo..=hi` if `inclusive`), if a constant bounds it.
    pub(super) fn range(lo: Bound, hi: Bound, inclusive: bool) -> Option<ConstantKey> {
        (lo.0.is_some() || hi.0.is_some()).then_some(ConstantKey::Range { lo, hi, inclusive })
    }
}

/// The guard to write instead of a constant that cannot be a pattern.
#[derive(Debug, Clone, Copy)]
struct GuardExample<'n> {
    /// the constant, as the pattern names it
    name: &'n str,
    /// how many links and owners lead from a variable for the matched part to the value to compare
    stars: usize,
}

impl GuardExample<'_> {
    /// The pattern `variable` with a guard that compares it with the constant.
    fn with(self, variable: &str) -> String {
        format!("{variable} if {}{variable} == {}", "*".repeat(self.stars), self.name)
    }
}

/// The path of the single name `name`.
pub(super) fn path_of(name: &ast::Ident) -> ast::Path {
    ast::Path { segments: vec![name.clone()], span: name.span }
}

impl<'p> Checker<'p> {
    /// Whether `path` names a constant (or a global or const parameter that cannot be used as one, which
    /// [`Self::named_value`] reports) instead of a new variable or a variant, in a pattern for a part of type `ty`.
    pub(super) fn names_constant(&mut self, path: &ast::Path, ty: TyId) -> bool {
        self.named_constant(path, ty).is_some()
    }

    fn named_constant(&mut self, path: &ast::Path, ty: TyId) -> Option<Named> {
        if let [name] = path.segments.as_slice()
            && self.lookup_const_param(name).is_some()
        {
            return Some(Named::Parameter);
        }
        match self.lookup_path(path) {
            Some(Binding::Def(d)) => (self.program.def(d).kind == DefKind::Static).then_some(Named::Global(d)),
            _ => {
                let found = self.assoc_constant_of_path(path, &[]).or_else(|| self.constant_of_nested_type(path, ty));
                found.map(|(f, args)| Named::Associated(f, args))
            }
        }
    }

    /// The associated constant that `path` names because the matched part of type `ty` is of a nested type, which may be
    /// named without its struct there (`Node::EMPTY` for `Tree::Node::EMPTY`), and the type arguments of its impl.
    fn constant_of_nested_type(&mut self, path: &ast::Path, ty: TyId) -> Option<(DefId, Vec<TyId>)> {
        let Some(Binding::Fns(fs)) = self.lookup_expected_path(path, Some(ty)) else { return None };
        let known = self.args_of_path(path, &fs, &[]);
        self.covering_constant(&fs, &known)
    }

    /// The constant pattern `path` (at `span`) against a part of type `ty`, if `path` names a constant.
    pub(super) fn constant_pat(
        &mut self,
        path: &ast::Path,
        ty: TyId,
        cx: &PatCtx,
        (span, origin): (Span, ast::NodeId),
    ) -> Option<(PatKind, Option<ConstantKey>)> {
        if !self.names_constant(path, ty) {
            return None;
        }
        let Some(named) = self.named_value(path, ty, cx, (span, origin)) else { return Some((PatKind::Wild, None)) };
        let key = named.open_def().map(ConstantKey::Value);
        let kind = match named.value {
            PatternValue::Number(value) => PatKind::Lit { value },
            PatternValue::Bool(b) => PatKind::Bool(b),
            PatternValue::Text(text) => self.string_pattern(vec![text], ty, (span, origin)),
            PatternValue::Variant(v) => PatKind::Const(v),
        };
        Some((kind, key))
    }

    /// Whether the pattern `p` is a string literal or names a constant.
    pub(super) fn may_be_text(&mut self, p: &ast::Pat, ty: TyId) -> bool {
        match &p.kind {
            ast::PatKind::Lit { negative: false, lit: ast::Lit::Str(_) } => true,
            ast::PatKind::Path(path) => self.names_constant(path, ty),
            ast::PatKind::Binding { is_mut: false, name } => self.names_constant(&path_of(name), ty),
            _ => false,
        }
    }

    /// The text of the pattern `p`, which [`Self::may_be_text`], matched against a part of the slice type `ty`. `None` if
    /// it is no text, which has been reported.
    pub(super) fn pattern_text(&mut self, p: &ast::Pat, ty: TyId, cx: &PatCtx) -> Option<Vec<u8>> {
        let path = match &p.kind {
            ast::PatKind::Lit { lit: ast::Lit::Str(text), .. } => return Some(text.clone()),
            ast::PatKind::Path(path) => path.clone(),
            ast::PatKind::Binding { name, .. } => path_of(name),
            _ => return None,
        };
        match self.named_value(&path, ty, cx, (p.span, p.id))?.value {
            PatternValue::Text(text) => Some(text),
            _ => None,
        }
    }

    /// The value of the constant that `path` (at `span`, the pattern `origin`) names, for a part of type `ty`. `None`
    /// if it cannot be matched against the part, which has been reported.
    pub(super) fn named_value(
        &mut self,
        path: &ast::Path,
        ty: TyId,
        cx: &PatCtx,
        (span, origin): (Span, ast::NodeId),
    ) -> Option<NamedValue> {
        let name = path_str(path);
        let guard = GuardExample { name: &name, stars: cx.pointers + self.pointers_of(ty) };
        let (def, args) = match self.named_constant(path, ty)? {
            Named::Global(d) => (d, None),
            Named::Associated(f, args) => (f, Some(args)),
            Named::Parameter => {
                self.reject_const_parameter(guard, span);
                return None;
            }
        };
        let own = match &args {
            Some(args) => self.assoc_constant_ty(def, args),
            None => self.static_tys.get(&def).copied().unwrap_or(self.common.error),
        };
        let at = name_span(path);
        if args.is_some() && !self.sees_fn(def, at) {
            let error = self.private_constant(def, &name, (self.module, at));
            self.emit(error);
            return None;
        }
        // editors find the constant through this also if it does not fit
        self.b.pattern_constants.push(PatternConstant { node: origin, span, def, ty: own, value: None });
        if self.reject_mutable_global(def, guard, span) {
            return None;
        }
        if own == self.common.error || self.kind_of(ty) == TyKind::Error || !self.fits_part(def, own, ty, cx, guard, span) {
            return None;
        }
        if args.is_none() && self.constant_pending(def) {
            self.b.unknown_pattern = true;
            return None;
        }
        let shape = self.primitive_repr(own).unwrap_or(own);
        let (value, unknown) = match self.kind_of(shape) {
            TyKind::Int(_) | TyKind::Char | TyKind::Bool => {
                (self.constant_scalar(def, args.as_deref()), "its value is not known at compile time")
            }
            TyKind::Slice { .. } if self.is_text_slice(shape) => {
                (self.constant_text(def).map(PatternValue::Text), "its value is not written as a text")
            }
            TyKind::Enum { .. } => {
                let variant = self.constant_variant(def, shape).map(PatternValue::Variant);
                (variant, "its value is not written as a variant without payload")
            }
            _ if self.types.has_params(own) => (None, "its type is a type parameter"),
            _ => {
                self.reject_constant_type(def, own, guard, span);
                return None;
            }
        };
        let Some(value) = value else {
            let depends = args.is_some_and(|args| args.iter().any(|a| self.types.has_params(*a)));
            let why = if depends { "its value depends on a type parameter" } else { unknown };
            self.reject_unknown_value(def, why, guard, span);
            return None;
        };
        if let Some(used) = self.b.pattern_constants.last_mut() {
            used.value = match value {
                PatternValue::Number(v) => Some(ConstValue::Int(v).literal(self.types.kind(shape))),
                PatternValue::Bool(b) => Some(Lit::Bool(b)),
                PatternValue::Text(_) | PatternValue::Variant(_) => None,
            };
        }
        Some(NamedValue { def, value, open: !self.is_type_limit(def) })
    }

    /// Whether `ty` is a slice of characters, which texts are matched against.
    pub(super) fn is_text_slice(&mut self, ty: TyId) -> bool {
        matches!(self.kind_of(ty), TyKind::Slice { elem, .. } if self.kind_of(elem) == TyKind::Char)
    }

    /// Whether the constant `def` belongs to a built-in type (`u8::MAX`, `f64::EPSILON`).
    fn is_type_limit(&self, def: DefId) -> bool {
        let self_ty = self.fn_items.get(&def).and_then(|f| f.self_ty);
        self_ty.is_some_and(|t| super::is_builtin_receiver(self.types.kind(t)))
    }

    /// Whether the value of the global `def` is computed in a later stage of compile-time evaluation, or failed to
    /// compute, which has been reported.
    fn constant_pending(&self, def: DefId) -> bool {
        self.static_items.get(&def).is_some_and(|(module, _, s)| self.const_pending(*module, &s.value))
    }

    // --------------------------------------------------------------------------------------------
    // values
    // --------------------------------------------------------------------------------------------

    /// The expression that gives the constant `def` its value, with the module whose names it uses. `None` for a
    /// mutable global.
    fn constant_source(&self, def: DefId) -> Option<(ModuleId, &'p ast::Expr)> {
        if let Some((module, item, s)) = self.static_items.get(&def) {
            return (!Self::is_mutable_static(item, s)).then_some((*module, &s.value));
        }
        let value = self.fn_items.get(&def)?.f.body.as_ref()?.tail.as_deref()?;
        Some((self.program.def(def).module, value))
    }

    /// The value of the constant `def` (associated, with the type arguments `args` of its impl), a number, `char` or
    /// `u1`.
    fn constant_scalar(&mut self, def: DefId, args: Option<&[TyId]>) -> Option<PatternValue> {
        let value = match args {
            // (the value may be the same for all type arguments)
            Some(args) if args.iter().any(|a| self.types.has_params(*a)) => self.assoc_constant_folded(def, &[]),
            Some(args) => self.assoc_constant_folded(def, args),
            None => self.global_constant(def),
        };
        match value? {
            ConstValue::Int(v) => Some(PatternValue::Number(v)),
            ConstValue::Bool(b) => Some(PatternValue::Bool(b)),
            ConstValue::Float(_) => None,
        }
    }

    /// The text of the constant `def`: a string literal, also by way of other constants.
    fn constant_text(&self, def: DefId) -> Option<Vec<u8>> {
        self.follow_constant(def, |_, e| match &e.kind {
            ast::ExprKind::Lit(ast::Lit::Str(text)) => Some(text.clone()),
            _ => None,
        })
    }

    /// The variant without payload of the enum type `ty` that the constant `def` holds, also by way of other constants.
    fn constant_variant(&mut self, def: DefId, ty: TyId) -> Option<DefId> {
        let TyKind::Enum { def: of, .. } = self.kind_of(ty) else { return None };
        let variant = self.follow_constant(def, |module, e| {
            let ast::ExprKind::Path { path, .. } = &e.kind else { return None };
            match (self.program.resolve_path(module, path), path.segments.as_slice()) {
                (Some(Binding::Def(v)), _) if self.program.def(v).kind == DefKind::Variant => Some(v),
                // a variant named without its enum (D120)
                (None, [name]) => {
                    self.program.children(of).iter().copied().find(|v| self.program.def(*v).name == name.name)
                }
                _ => None,
            }
        })?;
        (self.program.def(variant).parent == Some(of) && !self.variant_has_payload(variant)).then_some(variant)
    }

    /// What `read` finds in the value of the constant `def`, or of the constant that its value names, and so on.
    fn follow_constant<T>(&self, def: DefId, read: impl Fn(ModuleId, &ast::Expr) -> Option<T>) -> Option<T> {
        let mut seen = vec![def];
        loop {
            let (module, value) = self.constant_source(*seen.last()?)?;
            let value = unparen(value);
            if let Some(found) = read(module, value) {
                return Some(found);
            }
            let ast::ExprKind::Path { path, .. } = &value.kind else { return None };
            let next = match self.program.resolve_path(module, path)? {
                Binding::Def(d) if self.program.def(d).kind == DefKind::Static => d,
                Binding::Fns(fs) if fs.len() == 1 && self.is_assoc_constant(fs[0]) => fs[0],
                _ => return None,
            };
            if seen.contains(&next) {
                return None;
            }
            seen.push(next);
        }
    }

    // --------------------------------------------------------------------------------------------
    // errors
    // --------------------------------------------------------------------------------------------

    /// Whether a constant of type `own` can be matched against a part of type `ty`; reports it if not. A scrutinee
    /// of an `ext` type is matched as its representation, but takes constants of the `ext` type.
    fn fits_part(&mut self, def: DefId, own: TyId, ty: TyId, cx: &PatCtx, guard: GuardExample<'_>, span: Span) -> bool {
        let part = cx.ext.unwrap_or(ty);
        if own == part {
            return true;
        }
        // a variant of one of the enums of an error set
        if let (TyKind::EnumSet(_), TyKind::Enum { def: of, .. }) = (self.kind_of(part), self.kind_of(own))
            && self.set_atoms(part).contains(&of)
        {
            return true;
        }
        let comparable = self.compares_with(own, part);
        let (name, own, ts) = (guard.name, self.ty_str(own), self.ty_str(part));
        let label = self.def_label(def, format!("`{name}` is declared here with the type `{own}`"));
        let d = self
            .err(span, format!("mismatched types: expected `{ts}`, found the constant `{name}` of type `{own}`"))
            .with_label(label)
            .note(format!("the matched value has type `{ts}`, so every pattern must match values of that type"));
        let matched = format!("match a value of type `{own}`");
        self.emit(match comparable {
            true => d.hint(format!("{matched}, or compare in a guard: `{} => ..`", guard.with("x"))),
            false => d.hint(matched),
        });
        false
    }

    /// The number of links and owners around the value that `ty` leads to.
    fn pointers_of(&mut self, ty: TyId) -> usize {
        match self.kind_of(ty) {
            TyKind::Link { target, .. } | TyKind::Owner { target, .. } => 1 + self.pointers_of(target),
            _ => 0,
        }
    }

    /// Whether `==` compares a constant of type `own` with the value that `part` leads to: they have the same type, or
    /// integer types of which one widens to the other.
    fn compares_with(&mut self, own: TyId, part: TyId) -> bool {
        match (self.kind_of(own), self.kind_of(part)) {
            (_, TyKind::Link { target, .. } | TyKind::Owner { target, .. }) => self.compares_with(own, target),
            (TyKind::Int(l), TyKind::Int(r)) => common_int_ty(l, r).is_some(),
            _ => own == part,
        }
    }

    /// Reports the use of a mutable global `def` as a pattern; whether it is one.
    fn reject_mutable_global(&mut self, def: DefId, guard: GuardExample<'_>, span: Span) -> bool {
        let mutable = self.static_items.get(&def).is_some_and(|(_, item, s)| Self::is_mutable_static(item, s));
        if mutable {
            let why = self.def_label(def, format!("`{}` can change while the program runs", guard.name));
            self.reject_as_pattern(guard, span, "it is a variable, not a constant", |d| d.with_label(why));
        }
        mutable
    }

    /// Reports a const parameter used as a pattern.
    fn reject_const_parameter(&mut self, guard: GuardExample<'_>, span: Span) {
        let name = guard.name;
        let decl = self.generics.params.iter().find(|p| p.name == name).map(|p| p.span);
        let label = decl.map(|s| self.here(s, format!("`{name}` is declared here as a const parameter")));
        let why = "its value differs between the instances of this code";
        self.reject_as_pattern(guard, span, why, |d| d.with_label_opt(label));
    }

    /// Reports the constant `def`, whose type `ty` patterns cannot match.
    fn reject_constant_type(&mut self, def: DefId, ty: TyId, guard: GuardExample<'_>, span: Span) {
        let ts = self.ty_str(ty);
        let label = self.def_label(def, format!("`{}` is declared here with the type `{ts}`", guard.name));
        let why = "only integers, `char`, `u1`, texts of type `[]char` and variants without payload can be matched";
        self.reject_as_pattern(guard, span, why, |d| d.with_label(label));
    }

    /// Reports the constant `def`, whose value patterns cannot use because of `why`: with its value, and the code because
    /// of which the program computes it when it starts. If the value is missing because of errors of the program, they are
    /// what is reported.
    fn reject_unknown_value(&mut self, def: DefId, why: &str, guard: GuardExample<'_>, span: Span) {
        let source = self.constant_source(def);
        let reason = source.and_then(|(module, value)| self.uncomputed_reason(module, value));
        if source.is_some_and(|(module, value)| self.has_reported_error(module, value)) {
            self.b.unknown_pattern = true;
            return;
        }
        let errors = match reason {
            Some(Uncomputed::Rejected(errors)) => Some(errors.clone()),
            _ => self.const_failures.get(&def).map(|error| vec![error.clone()]),
        };
        if let Some(errors) = errors {
            self.b.unknown_pattern = true;
            self.emit_once(errors);
            return;
        }
        self.reject_as_pattern(guard, span, why, |d| {
            let msg = format!("this is the value of `{}`", guard.name);
            let d = d.with_label_opt(source.map(|(module, value)| Label { module, span: value.span, msg }));
            match reason {
                Some(Uncomputed::AtRunTime(reason)) => reason.explain(d, "the value"),
                _ => d,
            }
        });
    }

    /// Reports those of `errors` that are not reported yet.
    fn emit_once(&mut self, errors: Vec<Diag>) {
        for error in errors {
            let same = |d: &Diag| (d.module, d.span, &d.msg) == (error.module, error.span, &error.msg);
            if !self.diags.errors().any(same) {
                self.emit(error);
            }
        }
    }

    /// Reports the path `path` in a pattern (at `span`), which names nothing visible: a private item, or a misspelt
    /// variant or constant, in a pattern for a part of type `ty`. `bound`: it is the bound of a range, which can only be a
    /// constant.
    pub(super) fn report_unknown_pattern_name(&mut self, path: &ast::Path, ty: TyId, bound: bool, span: Span) {
        let name = path_str(path);
        let last = path.segments.last().expect("a path has a segment");
        let prefix = ast::Path { segments: path.segments[..path.segments.len() - 1].to_vec(), span: path.span };
        let of = if prefix.segments.is_empty() { None } else { self.lookup_path(&prefix) };
        let d = match of {
            Some(Binding::Module(m)) => {
                if let Some(hidden) = self.program.module(m).names.get(&last.name) {
                    self.program.not_exported_error(self.module, span, m, &last.name, hidden)
                } else {
                    let d = self.err(span, format!("cannot find the constant `{name}`"));
                    let names = self.program.module(m).names.iter();
                    let exported = names.filter(|(n, b)| self.program.is_exported(m, n, b)).map(|(n, _)| n.as_str());
                    self.suggestion_hint(d, &last.name, exported, "check the spelling, or declare the constant in the module")
                }
            }
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Enum => {
                let variants = self.program.children(d).iter().map(|v| self.program.def(*v).name.as_str());
                let e = self.err(span, format!("cannot find enum variant `{name}`"));
                self.suggestion_hint(e, &last.name, variants, "check the spelling of the variant")
            }
            // (a name alone is a new variable, unless it has a payload)
            _ if prefix.segments.is_empty() && !bound => {
                let d = self.err(span, format!("cannot find enum variant `{name}`"));
                self.unknown_name_hint(d, path, "name a variant of the matched enum, or one with its enum: `Enum::Variant`")
            }
            _ if prefix.segments.is_empty() => {
                let d = self.err(span, format!("cannot find the constant `{name}`"));
                self.unknown_name_hint(d, path, "declare the constant, or import it")
            }
            _ => {
                let d = self.err(span, format!("cannot find enum variant or constant `{name}`"));
                self.hidden_nested_type(d, path, Some(ty)).unwrap_or_else(|d| match self.private_item(path) {
                    Some(private) => self.private_item_explained(d, private),
                    None => {
                        let hint = "name a variant with its enum (`Enum::Variant`) or a constant with its module or type";
                        self.unknown_name_hint(d, path, hint)
                    }
                })
            }
        };
        self.emit(d);
    }

    /// Reports that the constant of `guard` cannot be a pattern (at `span`) because of `why`, with what `explain` adds and
    /// the guard to write instead.
    fn reject_as_pattern(
        &mut self,
        guard: GuardExample<'_>,
        span: Span,
        why: &str,
        explain: impl FnOnce(Diag) -> Diag,
    ) {
        let d = explain(self.err(span, format!("`{}` cannot be used as a pattern: {why}", guard.name)))
            .note("the values that a pattern matches are known at compile time");
        let d = match self.guard_fix(guard, span) {
            Some(fix) => d.fix(fix),
            None => d.hint(guard_advice(&guard.with("x"))),
        };
        self.emit(d);
    }

    /// The fix that writes `guard`, if the pattern at `span` is all that its arm has before `=>`.
    fn guard_fix(&self, guard: GuardExample<'_>, span: Span) -> Option<Fix> {
        if self.b.unguarded_pattern != Some(span) {
            return None;
        }
        let free = |n: &&str| self.visible_local(n, span).is_none() && self.program.lookup_at(self.module, n, span).is_none();
        let variable = ["x", "value", "found", "matched"].into_iter().find(free)?;
        let guard = guard.with(variable);
        Some(Fix::replace(guard_advice(&guard), span, guard))
    }
}

/// The advice to write `guard`, a [`GuardExample`].
fn guard_advice(guard: &str) -> String {
    format!("bind the value and compare it in a guard: `{guard} => ..`")
}
