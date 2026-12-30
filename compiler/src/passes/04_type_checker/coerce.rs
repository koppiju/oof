//! Implicit conversions (`docs/language-reference/src/types/conversions.md`) and their ranking for overload resolution
//! (`docs/language-reference/src/expr/calls.md#overload-resolution`).

use super::Checker;
use super::infer::{BindCheck, InferTable, VarKind};
use super::place::PlaceMut;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, named_function};
use super::numeric_notes::{inexact_int_literal_notes, numeric_mismatch_notes};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Fix};
use crate::datastructures::types::ty::{EnumSetTy, FloatTy, FnTy, IntTy, TyId, TyKind};
use crate::datastructures::types::numeric::NumClass;

/// identical types (including an untyped literal taking its default type)
pub(super) const RANK_EXACT: u8 = 0;
/// `&mut T` → `&T`, owner → link, array/growable array → slice link
pub(super) const RANK_LINK: u8 = 1;
/// numeric widening, an untyped literal taking a non-default type
pub(super) const RANK_WIDEN: u8 = 2;
/// an untyped integer literal taking a floating point type: an integer type is preferred for it
pub(super) const RANK_INT_AS_FLOAT: u8 = 3;
/// a tuple whose elements get names, or lose them; its elements have one of the ranks above, which is added. A target with
/// the names of the tuple is preferred, whatever literals in it become: no element gets another meaning there.
pub(super) const RANK_NAMES: u8 = 4;
/// `T` → `?T`, `none` → `?T`
pub(super) const RANK_WRAP: u8 = RANK_NAMES + RANK_INT_AS_FLOAT + 1;
/// `[T; N]`, `&[T; N]` → `[T]`: allocates and copies, so every other conversion is preferred
pub(super) const RANK_ALLOC: u8 = RANK_WRAP + 1;
/// a call of an `@implicit` constructor (`implicit_inits.rs`): runs code of its own, so every built-in conversion is
/// preferred
pub(super) const RANK_IMPLICIT: u8 = RANK_ALLOC + 1;

/// Whether a conversion may allocate a new growable array (`growable.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Allocating {
    /// where the target type is given by the context (a declaration, a parameter, a return type, ...)
    Allowed,
    /// where expressions meet in a common type (operands, branches): no `[T]` was asked for
    Excluded,
}

/// Whether every value of `a` is a value of `b` (and the widening is implicit: `usize`/`isize`/64-bit types
/// never widen implicitly).
pub(super) fn int_widens(a: IntTy, b: IntTy) -> bool {
    match a {
        IntTy::U8 | IntTy::U16 | IntTy::U32 => b.bits() > a.bits(),
        IntTy::I8 | IntTy::I16 | IntTy::I32 => b.is_signed() && b.bits() > a.bits(),
        _ => false,
    }
}

/// Whether every value of `a` is exactly representable in `f`.
fn int_to_float_exact(a: IntTy, f: FloatTy) -> bool {
    match f {
        FloatTy::F32 => a.bits() <= 16,
        FloatTy::F64 => a.bits() <= 32,
    }
}

impl<'p> Checker<'p> {
    /// Structural equality of two types modulo inference variables. With `commit`, variables are unified/bound and a
    /// literal that does not fit the type it takes is reported; without, the answer is that of a trial that is taken
    /// back, and such a literal is no match. `None` has to be handled in both cases: the types are different then, and a
    /// value of one must not go on as a value of the other.
    /// Returns the rank of the match (`RANK_EXACT`; `RANK_WIDEN` if a literal takes a non-default type,
    /// `RANK_INT_AS_FLOAT` if an integer literal takes a floating point type).
    #[must_use = "`None` means that the types are different"]
    pub(super) fn eq_infer(&mut self, a: TyId, b: TyId, commit: bool) -> Option<u8> {
        if commit {
            return self.unify(a, b, true);
        }
        // `P[T, T]` is no `P[u8, u64]`: a literal type that occurs twice has to match both times
        let trial = self.infer.begin_trial();
        let rank = self.unify(a, b, false);
        self.infer.end_trial(trial);
        rank
    }

    /// Unifies the types `a` and `b` ([`Self::eq_infer`]); without `report`, a literal that does not fit is no match.
    pub(super) fn unify(&mut self, a: TyId, b: TyId, report: bool) -> Option<u8> {
        let a = self.infer.shallow(&mut self.types, a);
        let b = self.infer.shallow(&mut self.types, b);
        if a == b {
            return Some(RANK_EXACT);
        }
        let (ka, kb) = (self.types.kind(a).clone(), self.types.kind(b).clone());
        match (&ka, &kb) {
            (TyKind::Error, _) | (_, TyKind::Error) => Some(RANK_EXACT),
            (TyKind::IntVar(x) | TyKind::FloatVar(x), TyKind::IntVar(y) | TyKind::FloatVar(y)) => {
                self.infer.union(x.0, y.0);
                Some(RANK_EXACT)
            }
            (TyKind::IntVar(x) | TyKind::FloatVar(x), _) => self.bind_var(x.0, b, report),
            (_, TyKind::IntVar(y) | TyKind::FloatVar(y)) => self.bind_var(y.0, a, report),
            (TyKind::Optional(x), TyKind::Optional(y))
            | (TyKind::Buffer(x), TyKind::Buffer(y))
            | (TyKind::Future(x), TyKind::Future(y)) => self.unify(*x, *y, report),
            (TyKind::Array { elem: x, len: lx }, TyKind::Array { elem: y, len: ly }) if lx == ly => {
                self.unify(*x, *y, report)
            }
            (TyKind::Sync { writable: wx, inner: x }, TyKind::Sync { writable: wy, inner: y }) if wx == wy => {
                self.unify(*x, *y, report)
            }
            (TyKind::Owner { mutable: mx, target: x }, TyKind::Owner { mutable: my, target: y })
            | (TyKind::Link { mutable: mx, target: x }, TyKind::Link { mutable: my, target: y })
            | (TyKind::Slice { mutable: mx, elem: x }, TyKind::Slice { mutable: my, elem: y })
                if mx == my =>
            {
                self.unify(*x, *y, report)
            }
            (TyKind::Raw { mutable: mx, own: ox, target: x }, TyKind::Raw { mutable: my, own: oy, target: y })
                if mx == my && ox == oy =>
            {
                self.unify(*x, *y, report)
            }
            // so are the elements of tuples (a tuple value is converted element-wise where it is built, D153)
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) if xs.same_shape(ys) => {
                let mut rank = RANK_EXACT;
                for (x, y) in xs.iter().zip(ys) {
                    rank = rank.max(self.unify(*x, *y, report)?);
                }
                Some(rank)
            }
            // type arguments of generic types are invariant
            (TyKind::Struct { def: d1, args: a1 }, TyKind::Struct { def: d2, args: a2 })
            | (TyKind::Enum { def: d1, args: a1 }, TyKind::Enum { def: d2, args: a2 })
            | (TyKind::Ext { def: d1, args: a1 }, TyKind::Ext { def: d2, args: a2 })
                if d1 == d2 && a1.len() == a2.len() =>
            {
                let mut rank = RANK_EXACT;
                for (x, y) in a1.iter().zip(a2) {
                    rank = rank.max(self.unify(*x, *y, report)?);
                }
                Some(rank)
            }
            (TyKind::Fn(f), TyKind::Fn(g))
                if f.is_unsafe == g.is_unsafe
                    && f.caps == g.caps
                    && f.params.len() == g.params.len()
                    && f.error_ty == g.error_ty
                    && f.conds == g.conds =>
            {
                let mut rank = self.unify(f.ret, g.ret, report)?;
                for (p, q) in f.params.iter().zip(&g.params) {
                    rank = rank.max(self.unify(*p, *q, report)?);
                }
                Some(rank)
            }
            _ => None,
        }
    }

    /// Unifies the type `ty` of a value with `hint`, the type that its context would like: literals take their types from
    /// it. Nothing depends on the outcome: a value of another type is converted, or reported, where it is used.
    pub(super) fn take_type_hint(&mut self, ty: TyId, hint: TyId) {
        let _ = self.eq_infer(ty, hint, true);
    }

    /// Unifies the type `found` of the value at `span` with the type `expected`, which it was found to fit before, and
    /// reports it if they are different types nevertheless (a literal that both hold got its type in between).
    pub(super) fn require_same_type(&mut self, found: TyId, expected: TyId, span: Span) {
        if self.eq_infer(found, expected, true).is_some() {
            return;
        }
        let (fs, es) = (self.ty_str(found), self.ty_str(expected));
        self.error_because(
            span,
            format!("mismatched types: expected `{es}`, found `{fs}`"),
            "a literal without a type of its own takes one type for all its uses, and these uses need different ones",
            "give the literal a type, e.g. `5u32`",
        );
    }

    /// Binds the literal variable `v` to `ty`; a literal takes an `ext` type of a number type as that number type
    /// would (D150).
    fn bind_var(&mut self, v: u32, ty: TyId, report: bool) -> Option<u8> {
        if let Some(class) = self.param_num_class(ty) {
            return self.bind_var_to_param(v, ty, class, report);
        }
        let number = self.primitive_repr(ty).unwrap_or(ty);
        match self.infer.can_bind(&self.types, v, number) {
            BindCheck::Ok => {
                let default = self.infer.default_of(&mut self.types, v);
                let int_as_float = self.infer.kind(v) == VarKind::Int && matches!(self.types.kind(number), TyKind::Float(_));
                self.infer.bind(v, ty);
                Some(match default == ty {
                    true => RANK_EXACT,
                    false if int_as_float => RANK_INT_AS_FLOAT,
                    false => RANK_WIDEN,
                })
            }
            BindCheck::Incompatible => None,
            BindCheck::OutOfRange { value, span } => {
                if !report {
                    return None;
                }
                let t = self.ty_str(ty);
                let (lo, hi) = match self.types.kind(number) {
                    TyKind::Int(it) => it.range(),
                    _ => (0, 0),
                };
                // the literal in the value of a global may have been reported by a constant that reads it
                if !self.error_reported_at(self.module, span) {
                    self.error_because(
                        span,
                        format!("integer literal `{}` does not fit in `{}`", value, t),
                        format!("the range of `{}` is {}..={}", t, lo, hi),
                        "use a wider type, or a value in the range",
                    );
                }
                self.infer.bind(v, ty);
                Some(RANK_EXACT)
            }
            BindCheck::InexactInt { value, span } => {
                if !report {
                    return None;
                }
                self.inexact_int_literal(value, span, number);
                self.infer.bind(v, ty);
                Some(RANK_EXACT)
            }
            BindCheck::FloatOutOfRange { value, span } => {
                if !report {
                    return None;
                }
                self.float_out_of_range(value, span, ty);
                self.infer.bind(v, ty);
                Some(RANK_EXACT)
            }
            BindCheck::Unsigned => {
                if !report {
                    return None;
                }
                let t = self.ty_str(ty);
                let span =
                    self.b.exprs.iter().rev().find(|e| InferTable::var_of(&self.types, e.ty).is_some()).map(|e| e.span);
                self.error_because(
                    span.unwrap_or_default(),
                    format!("a negative value cannot have the unsigned type `{}`", t),
                    format!("`{t}` has no negative values"),
                    "use a signed type (e.g. `i64`), or a value of 0 or more",
                );
                self.infer.bind(v, ty);
                Some(RANK_EXACT)
            }
        }
    }

    /// Binds the literal variable `v` to the type parameter `param` with a marker bound of class `class`: the
    /// literal must fit every member of the class (`docs/language-reference/src/stdlib/numeric-bounds.md#literals`).
    fn bind_var_to_param(&mut self, v: u32, param: TyId, class: NumClass, report: bool) -> Option<u8> {
        let (check, misfits) = self.literal_fits_class(v, class);
        match check {
            BindCheck::Ok => {
                self.infer.bind(v, param);
                Some(RANK_WIDEN)
            }
            // a float literal for an integer class: an ordinary mismatch
            BindCheck::Incompatible if misfits.len() == class.members().len() => None,
            _ if !report => None,
            _ => {
                self.report_literal_misfit(param, class, &check, &misfits);
                self.infer.bind(v, param);
                Some(RANK_EXACT)
            }
        }
    }

    /// Reports the integer literal `value` at `span`, which is not exactly representable in the float type `ty` it
    /// takes (D119): it would be rounded silently.
    pub(super) fn inexact_int_literal(&mut self, value: i128, span: Span, ty: TyId) {
        let TyKind::Float(f) = self.kind_of(ty) else { return };
        let t = self.ty_str(ty);
        let rounded = match f {
            FloatTy::F32 => format!("{}", value as f32),
            FloatTy::F64 => format!("{}", value as f64),
        };
        let mut d = self
            .err(span, format!("integer literal `{value}` is not exactly representable in `{t}`"))
            .local_label(span, format!("this literal would be rounded to {rounded}"));
        for note in inexact_int_literal_notes(f) {
            d = d.note(note);
        }
        let text = &self.program.module(self.module).source[span.lo..span.hi];
        let fix = format!("write the float literal `{text}.0`, which rounds visibly, or convert with `as {t}`");
        d = match text.chars().all(|c| c.is_ascii_digit() || c == '_') {
            true => d.fix(Fix::replace(fix, Span::new(span.hi, span.hi), ".0")),
            false => d.hint(format!("write a float literal, or convert with `as {t}`")),
        };
        self.emit(d);
    }

    /// Reports the float literal `value` at `span`, which lies beyond the range of the float type `ty`.
    pub(super) fn float_out_of_range(&mut self, value: f64, span: Span, ty: TyId) {
        let t = self.ty_str(ty);
        let d = self
            .err(span, format!("float literal `{value:e}` is out of the range of `{t}`"))
            .local_label(span, format!("this literal would become infinite in `{t}`"))
            .note(format!("the largest finite `f32` is about {:e}", f32::MAX))
            .hint("use `f64`, or a smaller value");
        self.emit(d);
    }

    /// Whether `&mut` may be taken of the place `e` (values are stored in mutable temporaries).
    pub(super) fn can_link_mut(&mut self, e: ExprId) -> bool {
        !matches!(self.place_mut(e), Some(PlaceMut::Immutable(_)))
    }

    /// Whether `&mut` may be taken of the target of the owner `e` (a `*mut T` that is not frozen).
    fn can_link_target_mut(&mut self, e: ExprId) -> bool {
        self.owner_target_mut(e) == PlaceMut::Mutable
    }

    /// Whether `from` freezes to `to`: `*mut T` → `*T` and `?*mut T` → `?*T` (`docs/language-reference/src/types/
    /// conversions.md`). Types around owners are invariant: `[*mut T]` does not convert to `[*T]`, nor
    /// `&mut *mut T` to `&mut *T` (a `*T` stored through such a link would become mutable again).
    #[must_use = "`false` means that the types are different"]
    pub(super) fn freezes(&mut self, from: TyId, to: TyId, commit: bool) -> bool {
        match (self.kind_of(from), self.kind_of(to)) {
            (TyKind::Owner { mutable: true, target: x }, TyKind::Owner { mutable: false, target: y }) => {
                self.eq_infer(x, y, commit).is_some()
            }
            (TyKind::Optional(x), TyKind::Optional(y)) => {
                matches!(self.kind_of(x), TyKind::Owner { mutable: true, .. }) && self.freezes(x, y, commit)
            }
            _ => false,
        }
    }

    /// Tries to convert `e` to type `to`. With `commit`, inference variables are bound and `Coerce` nodes are
    /// created; otherwise only the rank of the conversion is computed. Where the target type is given by the context
    /// (`Allocating::Allowed`), an `@implicit` constructor of `to` may convert the value (`implicit_inits.rs`).
    pub(super) fn coerce_impl(
        &mut self,
        e: ExprId,
        to: TyId,
        commit: bool,
        allocating: Allocating,
    ) -> Option<(ExprId, u8)> {
        if allocating == Allocating::Allowed {
            let fitting = self.fitting_implicit_inits(e, to);
            if !fitting.is_empty() {
                return self.coerce_by_implicit_init(e, to, fitting, commit);
            }
        }
        self.builtin_coercion(e, to, commit, allocating)
    }

    /// The built-in conversion of `e` to `to` (see [`Self::coerce_impl`]): every implicit conversion but those by
    /// `@implicit` constructors.
    pub(super) fn builtin_coercion(
        &mut self,
        e: ExprId,
        to: TyId,
        commit: bool,
        allocating: Allocating,
    ) -> Option<(ExprId, u8)> {
        let from = self.resolve(self.ety(e));
        let to = self.resolve(to);
        if let Some(r) = self.eq_infer(from, to, commit) {
            return Some((e, r));
        }
        if let Some(r) = self.coerce_empty_list(e, to, commit) {
            return Some(r);
        }
        if let Some(r) = self.coerce_into_union(e, from, to, commit, allocating) {
            return Some(r);
        }
        let (fk, tk) = (self.types.kind(from).clone(), self.types.kind(to).clone());
        // the conversion node (only when committing)
        let mk = |this: &mut Self, kind: Coercion, expr: ExprId| -> ExprId {
            if commit { this.add_derived_expr(ExprKind::Coerce { kind, expr }, to, e) } else { expr }
        };
        match (&fk, &tk) {
            (TyKind::Never, _) => return Some((mk(self, Coercion::Unify, e), RANK_EXACT)),
            (TyKind::Int(a), TyKind::Int(b)) if int_widens(*a, *b) => {
                return Some((mk(self, Coercion::NumericWiden, e), RANK_WIDEN));
            }
            (TyKind::Int(a), TyKind::Float(f)) if int_to_float_exact(*a, *f) => {
                return Some((mk(self, Coercion::NumericWiden, e), RANK_WIDEN));
            }
            (TyKind::Float(FloatTy::F32), TyKind::Float(FloatTy::F64)) => {
                return Some((mk(self, Coercion::NumericWiden, e), RANK_WIDEN));
            }
            (TyKind::Link { mutable: true, target: x }, TyKind::Link { mutable: false, target: y })
            | (TyKind::Slice { mutable: true, elem: x }, TyKind::Slice { mutable: false, elem: y })
                if self.eq_infer(*x, *y, commit).is_some() =>
            {
                return Some((mk(self, Coercion::LinkWeaken, e), RANK_LINK));
            }
            // `&mut sync T` lends shared storage for reading as `&sync T` (D244)
            (TyKind::Link { target: x, .. }, TyKind::Link { mutable: false, target: y })
                if self.sync_weakens(*x, *y, commit) =>
            {
                return Some((mk(self, Coercion::LinkWeaken, e), RANK_LINK));
            }
            // a raw pointer lends its address as a weaker one (D128, D231): `#own T` → `#mut T` → `#T`
            (TyKind::Raw { own, mutable: from_mut, target: x }, TyKind::Raw { own: false, mutable, target: y })
                if self.raw_weakens(e, *own, *from_mut, *mutable) && self.eq_infer(*x, *y, commit).is_some() =>
            {
                return Some((mk(self, Coercion::RawAddress, e), RANK_LINK));
            }
            (TyKind::Owner { .. } | TyKind::Optional(_), TyKind::Owner { .. } | TyKind::Optional(_))
                if self.freezes(from, to, commit) =>
            {
                return Some((mk(self, Coercion::Freeze, e), RANK_LINK));
            }
            // a set of variant ids into a set that holds values is re-wrapped by monomorphization (D249)
            (TyKind::EnumSet(_), TyKind::EnumSet(_)) if self.set_subset(from, to) => {
                return Some((mk(self, Coercion::SetWiden, e), RANK_WIDEN));
            }
            (TyKind::Enum { .. }, TyKind::EnumSet(_)) if self.set_subset(from, to) => {
                return Some((mk(self, Coercion::EnumToSet, e), RANK_WIDEN));
            }
            (TyKind::Fn(f), TyKind::Fn(g))
                if self.fn_outcome_fits(e, f, g) && let Some(kind) = self.fn_conversion(f, g, commit) =>
            {
                return Some((mk(self, kind, e), RANK_WIDEN));
            }
            (TyKind::Optional(x), TyKind::Optional(y)) => {
                let (kx, ky) = (self.kind_of(*x), self.kind_of(*y));
                match (kx, ky) {
                    (TyKind::Never, _) => return Some((mk(self, Coercion::Unify, e), RANK_WRAP)),
                    (TyKind::Link { mutable: true, target: a }, TyKind::Link { mutable: false, target: b })
                        if self.eq_infer(a, b, commit).is_some() =>
                    {
                        return Some((mk(self, Coercion::LinkWeaken, e), RANK_LINK));
                    }
                    (TyKind::Owner { mutable: om, target: a }, TyKind::Link { mutable, target: b })
                        if (!mutable || om && self.can_link_target_mut(e)) && self.eq_infer(a, b, commit).is_some() =>
                    {
                        return Some((mk(self, Coercion::OptionalOwnerToLink, e), RANK_LINK));
                    }
                    _ => {}
                }
            }
            (TyKind::Owner { mutable: om, target: x }, TyKind::Link { mutable, target: y })
                if (!mutable || *om && self.can_link_target_mut(e)) && self.eq_infer(*x, *y, commit).is_some() =>
            {
                return Some((mk(self, Coercion::OwnerToLink, e), RANK_LINK));
            }
            // a whole array or growable array is borrowed as a shared slice implicitly; a mutable slice needs `&mut a`
            // (D-2026-12-22q)
            (TyKind::Array { elem: x, .. } | TyKind::Buffer(x), TyKind::Slice { mutable: false, elem: y })
                if self.eq_infer(*x, *y, commit).is_some() =>
            {
                return Some((mk(self, Coercion::ToSlice, e), RANK_LINK));
            }
            (TyKind::Link { mutable: lm, target }, TyKind::Slice { mutable, elem: y }) if *lm || !*mutable => {
                if let TyKind::Array { elem: x, .. } | TyKind::Buffer(x) = self.kind_of(*target)
                    && self.eq_infer(x, *y, commit).is_some()
                {
                    if !commit {
                        return Some((e, RANK_LINK));
                    }
                    // a string literal is built as a slice right away (D136)
                    if let ExprKind::Str(bytes) = &self.ex(e).kind {
                        let id = self.add_derived_expr(ExprKind::Str(bytes.clone()), to, e);
                        return Some((id, RANK_LINK));
                    }
                    // `&a` → slice of `a`; any other link value → slice of its target
                    let place = match self.ex(e).kind {
                        ExprKind::Link { place, .. } => place,
                        _ => self.deref_expr(e, *target),
                    };
                    let id = self.add_derived_expr(ExprKind::Coerce { kind: Coercion::ToSlice, expr: place }, to, e);
                    return Some((id, RANK_LINK));
                }
            }
            // `&[T; N]`, `&[T]` → `&[]T`: a link to the slice of the linked elements, stored in a temporary
            (TyKind::Link { target: from_target, .. }, TyKind::Link { mutable: false, target: slice })
                if matches!(self.kind_of(*from_target), TyKind::Array { .. } | TyKind::Buffer(_))
                    && matches!(self.kind_of(*slice), TyKind::Slice { mutable: false, .. }) =>
            {
                let (value, _) = self.coerce_impl(e, *slice, commit, Allocating::Excluded)?;
                let id = match commit {
                    true => self.add_derived_expr(ExprKind::Link { mutable: false, place: value }, to, e),
                    false => e,
                };
                return Some((id, RANK_LINK));
            }
            _ => {}
        }
        // `(T x, U y)` → `(T, U)` and back
        if let (TyKind::Tuple(a), TyKind::Tuple(b)) = (&fk, &tk)
            && let Some(rank) = self.tuple_names_convert(a, b, false, commit)
        {
            return Some((mk(self, Coercion::TupleNames, e), RANK_NAMES + rank));
        }
        // `[T; N]`, `&[T; N]` → `[T]`, a new growable array
        if let (TyKind::Buffer(elem), Allocating::Allowed) = (&tk, allocating)
            && let Some(source) = self.growable_source(e, from, *elem, commit)
        {
            let id = if commit { self.convert_to_growable(e, source, to, *elem) } else { e };
            return Some((id, RANK_ALLOC));
        }
        // an `ext` type and its representation, if declared `@implicit` (D150)
        if self.ext_converts(from, to, false, commit) {
            return Some((mk(self, Coercion::Reinterpret, e), RANK_WIDEN));
        }
        if let Some(r) = self.coerce_through_ext(e, to, commit, allocating) {
            return Some(r);
        }
        // into and out of stored results (D228)
        if let Some(r) = self.result_coercion(e, from, to, commit) {
            return Some(r);
        }
        // `T` → `?T`; a new owner `*mut T` may be frozen on the way (`?*T x = new T(..)`)
        if let TyKind::Optional(inner) = tk
            && (self.eq_infer(from, inner, commit).is_some() || self.freezes(from, inner, commit))
        {
            return Some((mk(self, Coercion::WrapSome, e), RANK_WRAP));
        }
        None
    }

    /// Whether the raw pointer `e` (owning if `own`, else mutable if `from_mut`) converts implicitly to a plain raw
    /// pointer, mutable if `to_mut` (D231): an owning pointer lends `#mut T`, or only `#T` where it is read through a
    /// frozen place; `#mut T` lends `#T`. Never stronger: `#T` does not become `#mut T`.
    fn raw_weakens(&mut self, e: ExprId, own: bool, from_mut: bool, to_mut: bool) -> bool {
        match (own, to_mut) {
            (true, true) => self.frozen(e).is_none(),
            (true, false) => true,
            (false, true) => false,
            (false, false) => from_mut,
        }
    }

    /// The conversion of a value to an `@implicit` `ext` type `N` through its representation `S` (D198): a value
    /// that converts implicitly to `S` (by a conversion of its own, not through another `ext` type) converts to `N`.
    /// So a string literal and a growable array `[char]` convert to `@implicit ext []char as Path`, without a copy.
    fn coerce_through_ext(
        &mut self,
        e: ExprId,
        to: TyId,
        commit: bool,
        allocating: Allocating,
    ) -> Option<(ExprId, u8)> {
        let repr = self.implicit_ext_repr(to)?;
        if self.implicit_ext_repr(repr).is_some() {
            return None;
        }
        let (value, rank) = self.builtin_coercion(e, repr, commit, allocating)?;
        let id = match commit {
            true => self.add_derived_expr(ExprKind::Coerce { kind: Coercion::Reinterpret, expr: value }, to, e),
            false => e,
        };
        Some((id, rank.max(RANK_WIDEN)))
    }

    /// The conversion of functions of type `f` to the function type `g` by their types alone, if there is one: whether
    /// a certain function value converts also depends on [`Self::fn_outcome_fits`].
    fn fn_conversion(&mut self, f: &FnTy, g: &FnTy, commit: bool) -> Option<Coercion> {
        if self.fn_errors_widen(f, g, commit) {
            Some(Coercion::SetWiden)
        } else if self.fn_conditions_weaken(f, g, commit) {
            Some(Coercion::Precondition)
        } else if self.fn_caps_drop(f, g, commit) {
            Some(Coercion::DropCapabilities)
        } else {
            None
        }
    }

    /// Whether a call through a pointer of type `g` can read the outcome of the function value `e` of type `f`: errors
    /// are stored alike in both types, or `e` names a function or lambda, which monomorphization replaces by an
    /// adapter that converts the error (`monomorphization::fn_adapters`). A pointer has no place for the function
    /// an adapter would call, so any other function value does not convert.
    fn fn_outcome_fits(&mut self, e: ExprId, f: &FnTy, g: &FnTy) -> bool {
        match (f.error_ty, g.error_ty) {
            (Some(a), Some(b)) => self.errors_stored_alike(a, b) || named_function(&self.b.exprs, e).is_some(),
            _ => true,
        }
    }

    /// Whether a pointer to a function of type `f` converts to `g` by its error type alone: the types are equal
    /// except that `g` has a superset of the errors of `f` (`docs/language-reference/src/errors.md#function-pointers`). An
    /// infallible function does not convert to a fallible pointer type (the representations differ).
    fn fn_errors_widen(&mut self, f: &FnTy, g: &FnTy, commit: bool) -> bool {
        let (Some(a), Some(b)) = (f.error_ty, g.error_ty) else { return false };
        let same_sig = FnTy { error_ty: g.error_ty, ..f.clone() };
        let same_sig = self.types.intern(TyKind::Fn(same_sig));
        let g_ty = self.types.intern(TyKind::Fn(g.clone()));
        self.set_subset(a, b) && self.eq_infer(same_sig, g_ty, commit).is_some()
    }

    /// Whether a pointer to a function of type `f` converts to `g` because `g` requires more (D86): every conjunct of
    /// the preconditions of `f` is one of `g`'s, and otherwise the types are equal except that `g`'s error type may be
    /// larger. A caller of `g` establishes all of `g`'s conditions, so a function needing less can be called through
    /// it; the reverse would call a function without establishing its precondition.
    fn fn_conditions_weaken(&mut self, f: &FnTy, g: &FnTy, commit: bool) -> bool {
        let required = g.precondition_conjuncts();
        if f.conds == g.conds || !f.precondition_conjuncts().iter().all(|c| required.contains(c)) {
            return false;
        }
        let errors_fit = match (f.error_ty, g.error_ty) {
            (Some(a), Some(b)) => self.set_subset(a, b),
            (a, b) => a == b,
        };
        let same_sig = FnTy { error_ty: g.error_ty, conds: g.conds.clone(), names: g.names.clone(), ..f.clone() };
        let same_sig = self.types.intern(TyKind::Fn(same_sig));
        let g_ty = self.types.intern(TyKind::Fn(g.clone()));
        errors_fit && self.eq_infer(same_sig, g_ty, commit).is_some()
    }

    /// Whether a pointer to a function of type `f` converts to `g` because `g` promises fewer capabilities (D170):
    /// with `g`'s capabilities, `f` is `g` or converts to it as above. A caller of `g` relies only on `g`'s
    /// capabilities; the reverse would promise what the function does not keep.
    fn fn_caps_drop(&mut self, f: &FnTy, g: &FnTy, commit: bool) -> bool {
        if f.caps == g.caps || !f.caps.includes(g.caps) {
            return false;
        }
        let same_caps = FnTy { caps: g.caps, ..f.clone() };
        let f_ty = self.types.intern(TyKind::Fn(same_caps.clone()));
        let g_ty = self.types.intern(TyKind::Fn(g.clone()));
        self.eq_infer(f_ty, g_ty, commit).is_some()
            || self.fn_errors_widen(&same_caps, g, commit)
            || self.fn_conditions_weaken(&same_caps, g, commit)
    }

    /// The rank of converting `e` to `to`, or `None` if it is not convertible.
    pub(super) fn coerce_rank(&mut self, e: ExprId, to: TyId) -> Option<u8> {
        self.coerce_impl(e, to, false, Allocating::Allowed).map(|r| r.1)
    }

    /// Converts `e` to `to` if possible (binding inference variables).
    pub(super) fn try_coerce(&mut self, e: ExprId, to: TyId) -> Option<ExprId> {
        self.coerce_impl(e, to, true, Allocating::Allowed).map(|r| r.0)
    }

    /// Converts `e` to `to` if possible without allocating: where expressions meet in a common type, and for the
    /// operand of `&e` where a link to a slice is expected.
    pub(super) fn try_coerce_in_place(&mut self, e: ExprId, to: TyId) -> Option<ExprId> {
        self.coerce_impl(e, to, true, Allocating::Excluded).map(|r| r.0)
    }

    /// Converts `e` to `to`, reporting a type mismatch if that is impossible.
    pub(super) fn coerce(&mut self, e: ExprId, to: TyId) -> ExprId {
        if let Some(id) = self.try_coerce(e, to) {
            return id;
        }
        self.report_mismatch(e, to);
        e
    }

    /// Whether a link to the shared storage type `from` converts to a link to `to`: `mut sync T` to `sync T`.
    fn sync_weakens(&mut self, from: TyId, to: TyId, commit: bool) -> bool {
        match (self.kind_of(from), self.kind_of(to)) {
            (TyKind::Sync { writable: true, inner: x }, TyKind::Sync { writable: false, inner: y }) => {
                self.eq_infer(x, y, commit).is_some()
            }
            _ => false,
        }
    }

    /// Reports that `e` cannot be converted to `to`, with a hint for common mistakes.
    pub(super) fn report_mismatch(&mut self, e: ExprId, to: TyId) {
        let from = self.ety(e);
        // a value given for a type parameter (or a type for a const parameter) was reported where it was given
        if self.is_ill_kinded(to) || self.is_ill_kinded(from) {
            return;
        }
        let (fs, ts) = (self.ty_str(from), self.ty_str(to));
        let span = self.ex(e).span;
        if let Some(d) = self.whole_list_mismatch(e, to) {
            return self.diags.push(d);
        }
        let msg = format!("mismatched types: expected `{}`, found `{}`", ts, fs);
        let (fk, tk) = (self.kind_of(from), self.kind_of(to));
        let note = match (&fk, &tk) {
            (TyKind::Owner { mutable: false, .. }, TyKind::Link { mutable: true, .. }) => {
                Some("a read-only owner `*T` gives only immutable links (`&T`) to its target")
            }
            (TyKind::Owner { .. }, TyKind::Link { mutable: true, .. }) if !self.can_link_target_mut(e) => {
                Some("the owner is reached through a read-only owner or an immutable link, which freezes it: it gives \
                      only immutable links (`&T`) to its target")
            }
            (TyKind::Owner { mutable: false, .. }, TyKind::Owner { mutable: true, .. }) => {
                Some("a read-only owner `*T` never becomes mutable again: everything reached through it stays \
                      read-only")
            }
            (
                TyKind::Array { .. } | TyKind::Buffer(_),
                TyKind::Link { mutable: true, .. } | TyKind::Slice { mutable: true, .. },
            ) if !self.can_link_mut(e) => Some("a mutable link can only be created from a mutable place"),
            (TyKind::Link { mutable: false, .. }, TyKind::Link { mutable: true, .. })
                if self.frozen(e).is_some() || self.is_frozen_link_field(e) =>
            {
                Some("the link is read from a frozen value, where a `&mut` field only reads: everything reached from a \
                      value frozen by a read-only owner `*T` or an immutable link is read-only")
            }
            (TyKind::Link { mutable: false, .. }, TyKind::Link { mutable: true, .. }) => {
                Some("an immutable link cannot be converted to a mutable one")
            }
            (TyKind::Link { target: x, .. }, TyKind::Link { target: y, .. })
                if matches!(
                    (self.kind_of(*x), self.kind_of(*y)),
                    (TyKind::Sync { writable: false, .. }, TyKind::Sync { writable: true, .. })
                ) =>
            {
                Some("a read-only `&sync T` cannot become a writable `&mut sync T`: lend the storage with `&mut x`")
            }
            (TyKind::Link { .. }, TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char) => {
                Some("links are not dereferenced automatically; use `*`")
            }
            (TyKind::Fn(f), TyKind::Fn(g))
                if f.precondition_conjuncts().iter().any(|c| !g.precondition_conjuncts().contains(c)) =>
            {
                Some("a function with a precondition converts only to a function type that has the precondition too: \
                      a call through the pointer must establish it (a function without a precondition converts to \
                      every function type with one)")
            }
            (TyKind::Fn(f), TyKind::Fn(g)) if !f.caps.includes(g.caps) => Some(
                "a function converts to a function type with capabilities (`@nowait fn ..`) only if it declares them \
                 (`@nowait u0 f()`), since a call through the pointer relies on them",
            ),
            _ if fs != ts && fs.replace("*mut ", "*") == ts.replace("*mut ", "*") => {
                Some("only an owner value converts from `*mut T` to `*T` (and `?*mut T` to `?*T`); inside other types \
                      (`&mut *mut T`, `[*mut T]`, `Box[*mut T]`) the owner types must match, since a read-only owner \
                      stored there could be changed as a mutable one")
            }
            (_, TyKind::Never) => Some(
                "hint: a value of type `never` does not exist: the expression must not complete, for example a call \
                 of a function that does not return (like `sal.rt::exit`), `return`, or an endless `loop`",
            ),
            (TyKind::EnumSet(EnumSetTy { nominal: Some(_), .. }), TyKind::Enum { .. } | TyKind::EnumSet(_)) => Some(
                "a union enum is a type of its own: it converts only into the union enums it is a member of and into \
                 enum set types with all its variants, never into one of its members; `match` on the variants to \
                 get a value of a member",
            ),
            (TyKind::Optional(_), _) if self.ends_with_optional_if(e) => {
                Some("an `if` without `else` is `none` when its condition does not hold; add an `else` branch")
            }
            _ => None,
        };
        let notes = match note {
            Some(n) => vec![n.to_string()],
            None => match (self.raw_mismatch_notes(e, &fk, &tk))
                .or_else(|| self.infallible_fn_notes(e, &fk, &tk))
                .or_else(|| self.fn_error_storage_notes(e, &fk, &tk))
                .or_else(|| self.growable_mismatch_notes(from, to))
                .or_else(|| self.union_mismatch_notes(from, to))
            {
                Some(notes) => notes,
                None => numeric_mismatch_notes(&fk, &tk),
            },
        };
        let d = Diag::error(self.module, span, msg).local_label(span, format!("this has type `{fs}`"));
        let d = match self.ext_mismatch(d, e, from, to).or_else(|d| self.shared_global_mismatch(d, e, to)) {
            Ok(d) => return self.diags.push(d),
            Err(d) => d,
        };
        let d = match self.implicit_init_mismatch(d, e, to) {
            Ok(d) => {
                let d = match self.expectation_source(span) {
                    Some(l) => d.with_label(l),
                    None => d,
                };
                return self.diags.push(d);
            }
            Err(d) => d,
        };
        if let Some(f) = self.conversion_function(e, to) {
            let d = self.conversion_function_hint(d, e, f);
            return self.diags.push(d);
        }
        let d = match self.tuple_names_mismatch(d, e, from, to) {
            Ok(d) => {
                let source = self.expectation_source(span);
                return self.diags.push(source.into_iter().fold(d, Diag::with_label));
            }
            Err(d) => d,
        };
        let source = self.expectation_source(span);
        let hinted = notes.iter().any(|n| n.starts_with("hint: "));
        let mut d = notes.into_iter().fold(d, Diag::note);
        // a literal has no type yet that could be declared
        let declarable = !matches!(fk, TyKind::IntVar(_) | TyKind::FloatVar(_));
        if let Some(l) = &source {
            d = d.label(l.module, l.span, l.msg.clone());
        }
        if !hinted {
            d = d.hint(match source.is_some() && declarable {
                true => format!("give the value the type `{ts}`, or change the declared type to `{fs}`"),
                false => format!("give the value the type `{ts}`"),
            });
        }
        self.diags.push(d);
    }

    /// Why the function `e` without an error clause does not convert to a fallible function type, and the lambda that
    /// does.
    fn infallible_fn_notes(&self, e: ExprId, from: &TyKind, to: &TyKind) -> Option<Vec<String>> {
        let (TyKind::Fn(f @ FnTy { error_ty: None, .. }), TyKind::Fn(FnTy { error_ty: Some(_), .. })) = (from, to) else {
            return None;
        };
        let function = self.written_path(e).unwrap_or_else(|| "f".to_string());
        Some(vec![
            "a fallible function returns its value together with whether it failed, so a caller that expects this cannot \
             call a function without an error clause"
                .to_string(),
            format!("hint: pass a lambda that calls the function: `{}`", calling_lambda(&function, f.params.len())),
        ])
    }

    /// Why the function pointer `e` does not convert to a function type with more errors, one of which carries a value,
    /// and what does (see [`Self::fn_error_storage_reason`]).
    fn fn_error_storage_notes(&mut self, e: ExprId, from: &TyKind, to: &TyKind) -> Option<Vec<String>> {
        let why = self.fn_error_storage_reason(e, from, to)?;
        let (TyKind::Fn(f), target) = (from, self.types.intern(to.clone())) else { return None };
        let target = self.ty_str(target);
        let hint = match self.written_path(e) {
            // (a lambda that calls an `unsafe` function is no `unsafe` function)
            Some(p) if f.is_unsafe => format!("hint: declare `{p}` with the type `{target}`"),
            Some(p) => format!(
                "hint: declare `{p}` with the type `{target}`, or pass a lambda that calls it: `{}!`",
                calling_lambda(&p, f.params.len())
            ),
            None => format!(
                "hint: let this expression have the type `{target}`, or keep its value in a variable `f` and pass a \
                 lambda that calls it: `{}!`",
                calling_lambda("f", f.params.len())
            ),
        };
        Some(vec![why, hint])
    }

    /// Why the function pointer `e` of the type `from` does not convert to the function type `to`, if only the storage
    /// of the errors is in the way ([`Self::fn_outcome_fits`]).
    pub(super) fn fn_error_storage_reason(&mut self, e: ExprId, from: &TyKind, to: &TyKind) -> Option<String> {
        let (TyKind::Fn(f), TyKind::Fn(g)) = (from, to) else { return None };
        let (few, many) = (f.error_ty?, g.error_ty?);
        self.fn_conversion(f, g, false)?;
        let carrying = self.value_member(many)?;
        let (few, many) = (self.ty_str(few), self.ty_str(many));
        let pointer = self.written_path(e).map_or("this pointer".to_string(), |p| format!("`{p}`"));
        Some(format!(
            "an error of `{many}` is stored in another form than one of `{few}`, because `{carrying}` can carry a value; \
             the compiler converts the errors of a function that is named here, but {pointer} may point to any function"
        ))
    }

    /// The source text of `e` if it is a path or the path of a field (`f`, `ops::add`, `route.handler`).
    fn written_path(&self, e: ExprId) -> Option<String> {
        let written = self.source_text(self.ex(e).span);
        let is_path = !written.is_empty() && written.chars().all(|c| c.is_alphanumeric() || "_:.".contains(c));
        is_path.then_some(written)
    }

    /// Why the raw pointer `e` of kind `fk` does not convert to the raw pointer kind `tk` and what to write instead,
    /// if the conversion would strengthen it (D231: raw pointers only weaken implicitly, `#own T` → `#mut T` → `#T`).
    fn raw_mismatch_notes(&mut self, e: ExprId, fk: &TyKind, tk: &TyKind) -> Option<Vec<String>> {
        let (
            TyKind::Raw { own: from_own, mutable: from_mut, target },
            TyKind::Raw { own: to_own, mutable: to_mut, target: to_target },
        ) = (fk, tk)
        else {
            return None;
        };
        // only the pointer kind differs: a different pointee is a mismatch of its own
        self.eq_infer(*target, *to_target, false)?;
        let t = self.ty_str(*target);
        let (why, hint) = match (*from_own, *to_own) {
            (false, true) => (
                "a plain raw pointer never becomes an owning one implicitly: `#own T` asserts that nothing else owns \
                 the memory, which the compiler cannot know"
                    .to_string(),
                format!("if nothing else owns the memory, convert explicitly in an `unsafe` context: `p as #own {t}`"),
            ),
            (true, false) if *to_mut && self.frozen(e).is_some() => (
                "the owning raw pointer is read through a frozen place (an immutable link or a read-only owner), so it \
                 lends only a read-only address `#T`"
                    .to_string(),
                format!("expect `#{t}` here, or reach the owning pointer through a mutable place"),
            ),
            (false, false) if !from_mut && *to_mut => (
                "raw pointers convert implicitly only to weaker ones (`#own T` → `#mut T` → `#T`): a `#T` may point to \
                 memory that must not be changed"
                    .to_string(),
                format!(
                    "take a `#mut {t}` where the pointer comes from, or convert explicitly with `p as #mut {t}` if the \
                     memory may be changed"
                ),
            ),
            _ => return None,
        };
        Some(vec![why, format!("hint: {hint}")])
    }

    /// A public associated function `from_..` of the struct or enum `to` that converts the value `e` into it: it takes
    /// one parameter, to which `e` converts, and returns `to` (`Permissions::from_mode(0o644)` where a `Permissions`
    /// is expected). The first by name if several do.
    fn conversion_function(&mut self, e: ExprId, to: TyId) -> Option<DefId> {
        let to = self.resolve(to);
        if !matches!(self.kind_of(to), TyKind::Struct { .. } | TyKind::Enum { .. }) {
            return None;
        }
        let mut candidates: Vec<(String, DefId)> = (self.fns.iter())
            .filter(|(f, sig)| {
                let decl = self.program.def(**f);
                sig.self_ty == Some(to)
                    && sig.receiver.is_none()
                    && sig.error_ty.is_none()
                    && sig.params.len() == 1
                    && sig.ret == to
                    && decl.name.starts_with("from_")
                    && (decl.is_pub || self.sees_privates_of(decl.module))
            })
            .map(|(f, _)| (self.program.def(*f).name.clone(), *f))
            .collect();
        candidates.sort();
        candidates.into_iter().map(|(_, f)| f).find(|f| {
            let param = self.fns[f].params[0].ty;
            self.coerce_rank(e, param).is_some()
        })
    }

    /// The hint and fix of converting the value `e` with the function `f` (see [`Self::conversion_function`]): wrap it
    /// in a call, after importing the type if its name is not visible here.
    fn conversion_function_hint(&mut self, d: Diag, e: ExprId, f: DefId) -> Diag {
        let ty = self.fns[&f].ret;
        let (TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) = self.kind_of(ty) else { return d };
        let (tn, fname) = (self.program.def(def).name.clone(), self.program.def(f).name.clone());
        let span = self.ex(e).span;
        let text = self.program.module(self.module).source[span.lo..span.hi].to_string();
        let call = format!("{tn}::{fname}({text})");
        let d = d.note(format!("`{tn}` is a type of its own; `{tn}::{fname}` converts a value into one"));
        if self.program.lookup(self.module, &tn) == Some(Binding::Def(def)) {
            return d.fix(Fix::replace(format!("convert with `{call}`"), span, call));
        }
        let home = self.public_home(def);
        d.hint(format!("convert with `{call}`, after importing the type: `use {home}::{{ {tn} }}`"))
    }

    /// The module to import the item `def` from: a loaded module of `std` that offers it under its name (a re-export
    /// of an item of `sal`), else the module that declares it.
    fn public_home(&self, def: DefId) -> String {
        let name = &self.program.def(def).name;
        let mut std_homes: Vec<&str> = (self.program.modules.iter())
            .filter(|m| m.name.starts_with("std.") && self.program.lookup(m.id, name) == Some(Binding::Def(def)))
            .map(|m| m.name.as_str())
            .collect();
        std_homes.sort();
        match std_homes.first() {
            Some(m) => m.to_string(),
            None => self.program.module(self.program.def(def).module).name.clone(),
        }
    }

    /// Brings the operands of a binary operator to a common type: equal types, or one operand implicitly
    /// converted to the type of the other (`docs/language-reference/src/expr/operators.md`), or the set of both for two set-like values.
    pub(super) fn unify_operands(&mut self, l: ExprId, r: ExprId) -> Option<(ExprId, ExprId, TyId)> {
        let (lt, rt) = (self.ety(l), self.ety(r));
        if self.eq_infer(lt, rt, true).is_some() {
            let t = self.resolve(lt);
            let t = if self.types.kind(t) == &TyKind::Error { self.resolve(rt) } else { t };
            return Some((l, r, t));
        }
        let lt = self.resolve(lt);
        if self.types.kind(lt) != &TyKind::Never
            && let Some(r2) = self.try_coerce_in_place(r, lt)
        {
            return Some((l, r2, lt));
        }
        let rt = self.resolve(rt);
        if let Some(l2) = self.try_coerce_in_place(l, rt) {
            return Some((l2, r, rt));
        }
        // values of any two enum set types can be compared (`docs/language-reference/src/items/enums.md#enum-sets`)
        if self.is_set_like(lt) && self.is_set_like(rt) {
            let both = self.set_join(lt, rt);
            return Some((self.coerce(l, both), self.coerce(r, both), both));
        }
        None
    }

    /// The common type of the values of several branches (`if`/`else`, `match` arms, `break` operands):
    /// the type of the first non-diverging branch to which all other branches convert. The branches are
    /// converted to it. Returns `None` (after which the caller reports an error) if there is no such type.
    pub(super) fn join_branches(&mut self, branches: &mut [ExprId]) -> Option<TyId> {
        let mut candidates = Vec::new();
        for b in branches.iter() {
            let t = self.resolve(self.ety(*b));
            if self.types.kind(t) != &TyKind::Never && !candidates.contains(&t) {
                candidates.push(t);
            }
        }
        if candidates.is_empty() {
            return Some(self.common.never);
        }
        // links to arrays of different lengths (`if c { "yes" } else { "no" }`) meet in the slice type
        if let Some(slice) = self.array_link_slice(candidates[0]) {
            candidates.push(slice);
        }
        for cand in candidates {
            let ok = branches.iter().all(|b| self.coerce_impl(*b, cand, false, Allocating::Excluded).is_some());
            if ok {
                for b in branches.iter_mut() {
                    *b = self.try_coerce_in_place(*b, cand).unwrap_or(*b);
                }
                return Some(self.resolve(cand));
            }
        }
        None
    }

    /// `[]T` for a read-only link `&[T; N]` to an array.
    fn array_link_slice(&mut self, ty: TyId) -> Option<TyId> {
        let TyKind::Link { mutable: false, target } = self.kind_of(ty) else { return None };
        let TyKind::Array { elem, .. } = self.kind_of(target) else { return None };
        Some(self.types.intern(TyKind::Slice { mutable: false, elem }))
    }

    /// Whether `ty` is an unbound literal variable (the type of an untyped integer or float literal expression).
    pub(super) fn is_literal_var(&mut self, ty: TyId) -> bool {
        let t = self.infer.shallow(&mut self.types, ty);
        InferTable::var_of(&self.types, t).is_some()
    }

    /// Whether `ty` is an unbound integer variable (the type of an untyped integer literal expression).
    pub(super) fn is_int_var(&mut self, ty: TyId) -> bool {
        let t = self.infer.shallow(&mut self.types, ty);
        match self.types.kind(t) {
            TyKind::IntVar(v) | TyKind::FloatVar(v) => self.infer.kind(v.0) == VarKind::Int,
            _ => false,
        }
    }
}

/// The lambda that passes its `params` parameters on to `function`: `x => f(x)`, `(x1, x2) => f(x1, x2)`.
fn calling_lambda(function: &str, params: usize) -> String {
    let callee = if function.contains('.') { format!("({function})") } else { function.to_string() };
    if params == 1 {
        return format!("x => {callee}(x)");
    }
    let args = (1..=params).map(|i| format!("x{i}")).collect::<Vec<_>>().join(", ");
    format!("({args}) => {callee}({args})")
}
