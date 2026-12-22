//! Results as values (D228, `docs/language-reference/src/types/results.md`): a stored `Result[T, E]` is a value of
//! the prelude enum `Result(Ok(T value), Err(E error))`, while the outcome of a call of a fallible function keeps its
//! one-word form (`TyKind::Result`). The two meet at the boundaries, where this module converts:
//!
//! - storing an outcome (`r := f()`, `Result[T, E] r = f()`, an argument of type `Result[..]`): `StoreResult`;
//! - widening a stored result to a larger error type (`Result[T, A]` → `Result[T, A | B]`): `ResultWiden`;
//! - a value where a result is expected (`Result[u32, E] r = 5`): wrapped as `Ok(5)`;
//! - returning a stored result from a fallible function as its outcome: forwarded like `r!`.
//!
//! Handling a stored result with `catch`, `!` or `!!` is the handling of a call (`errors.rs`), and `match` tells
//! `Ok(v)` from `Err(e)` like for any enum. A call matched by `Result` patterns (`if Ok(v) = f()`, `while`, `match`)
//! is stored like `r := f()` first. Losing a result unhandled is an error.

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, Handler};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::OutcomeUse;
use crate::passes::type_checker::coerce::{RANK_WIDEN, RANK_WRAP};

impl Checker<'_> {
    /// The value and error type of a stored result `Result[T, E]` (the prelude enum).
    pub(in crate::passes::type_checker) fn result_parts(&mut self, ty: TyId) -> Option<(TyId, TyId)> {
        match self.kind_of(ty) {
            TyKind::Enum { def, args } if Some(def) == self.lang.result && args.len() == 2 => Some((args[0], args[1])),
            _ => None,
        }
    }

    /// The type of a stored result with the value type `ok` and the error type `err`.
    pub(super) fn stored_result_ty(&mut self, ok: TyId, err: TyId) -> Option<TyId> {
        let def = self.lang.result?;
        Some(self.types.intern(TyKind::Enum { def, args: vec![ok, err] }))
    }

    /// Whether the expectation `ex` asks for a stored result: then a call's outcome is not handled at the call but
    /// converted (see [`Self::result_coercion`]).
    pub(super) fn expects_result(&mut self, ex: Expect) -> bool {
        match ex {
            Expect::Coerce(t) => {
                let t = self.resolve(t);
                self.result_parts(t).is_some()
            }
            _ => false,
        }
    }

    /// What a scrutinee matched by the patterns `pats` does with the outcome of a call: a call matched by `Result`
    /// patterns (`Ok(..)`, `Err(..)`, bare or written `Result::Ok(..)`; bindings and `_` may stand beside them) is
    /// stored as a result, like `r := f()` followed by the match. Any other pattern needs the call handled, and its
    /// error points at the pattern.
    pub(super) fn scrutinee_outcome_use(pats: &[&ast::Pat]) -> OutcomeUse {
        let mut matches_result = false;
        for p in pats {
            match result_pattern(p) {
                Some(is_result) => matches_result |= is_result,
                None => return OutcomeUse::NonResultPattern(p.span),
            }
        }
        if matches_result { OutcomeUse::Store } else { OutcomeUse::Handle }
    }

    /// The outcome of the call `call` stored as a value (`r := f()`): of the type `Result[T, E]` of the outcome.
    pub(super) fn store_outcome(&mut self, call: ExprId) -> ExprId {
        let TyKind::Result { ok, err } = self.kind_of(self.ety(call)) else { return call };
        let Some(ty) = self.stored_result_ty(ok, err) else { return call };
        self.add_derived_expr(ExprKind::Coerce { kind: Coercion::StoreResult, expr: call }, ty, call)
    }

    /// The built-in conversions into and out of stored results (see the module documentation) of `e` (of type
    /// `from`) to `to`: with the conversion node if `commit`, and its rank.
    pub(in crate::passes::type_checker) fn result_coercion(
        &mut self,
        e: ExprId,
        from: TyId,
        to: TyId,
        commit: bool,
    ) -> Option<(ExprId, u8)> {
        let mk = |this: &mut Self, kind: Coercion| match commit {
            true => this.add_derived_expr(ExprKind::Coerce { kind, expr: e }, to, e),
            false => e,
        };
        if let Some((ok, err)) = self.result_parts(to) {
            match self.kind_of(from) {
                TyKind::Result { ok: o, err: x } if self.eq_infer(o, ok, commit).is_some() && self.error_fits(x, err) => {
                    return Some((mk(self, Coercion::StoreResult), RANK_WIDEN));
                }
                // stored with its own error type, then widened into a set or union enum that holds values
                TyKind::Result { ok: o, err: x } if self.eq_infer(o, ok, commit).is_some() && self.error_widens(x, err) => {
                    if !commit {
                        return Some((e, RANK_WIDEN));
                    }
                    let stored = self.store_outcome(e);
                    let widened = ExprKind::Coerce { kind: Coercion::ResultWiden, expr: stored };
                    return Some((self.add_derived_expr(widened, to, e), RANK_WIDEN));
                }
                _ => {}
            }
            if let Some((o, x)) = self.result_parts(from) {
                let widens = self.eq_infer(o, ok, commit).is_some() && self.error_widens(x, err);
                return widens.then(|| (mk(self, Coercion::ResultWiden), RANK_WIDEN));
            }
            if !matches!(self.kind_of(from), TyKind::Result { .. }) && self.eq_infer(from, ok, commit).is_some() {
                let ok_variant = self.lang.result.and_then(|r| self.program.children(r).first().copied())?;
                let init = ExprKind::VariantInit { variant: ok_variant, fields: vec![e] };
                return Some((if commit { self.add_derived_expr(init, to, e) } else { e }, RANK_WRAP));
            }
            return None;
        }
        self.returned_result(e, from, to, commit)
    }

    /// A stored result `e` returned by a fallible function whose value type is `to` (the final expression or the
    /// operand of `return`): its error is forwarded like with `e!` (converted into the function's error type if that
    /// is a set or union enum with more variants), its value returned.
    fn returned_result(&mut self, e: ExprId, from: TyId, to: TyId, commit: bool) -> Option<(ExprId, u8)> {
        let (ok, err) = self.result_parts(from)?;
        // a probe of an inferred error set takes the error type as it is (D249)
        let own = match self.b.error_ty {
            Some(own) => own,
            None if self.infers_error_type() => {
                if commit {
                    self.record_inferred_error(err);
                }
                err
            }
            None => return None,
        };
        let span = self.ex(e).span;
        let returned = self.b.lambda.is_none() && self.b.context_depth == 0 && self.expects_return_value(span);
        let converts = !self.error_fits(err, own) && (self.error_widens(err, own) || self.set_subset(err, own));
        if !returned || !(converts || self.error_fits(err, own)) || self.eq_infer(ok, to, commit).is_none() {
            return None;
        }
        if !commit {
            return Some((e, RANK_WIDEN));
        }
        let origin = self.ex(e).origin;
        let handler = match converts {
            true => self.forward_conversion(err, span, origin)?,
            false => Handler::Forward,
        };
        let value = self.add_expr(ExprKind::CallValue, ok, span, origin);
        let handle = ExprKind::Handle { call: e, ok: value, handler };
        Some((self.add_expr(handle, ok, span, origin), RANK_WIDEN))
    }

    /// Reports a stored result that a statement drops (`r;`, `discard r`): its error would be lost.
    pub(super) fn report_lost_result(&mut self, ty: TyId, span: Span) {
        let ts = self.ty_str(ty);
        let d = self
            .err(span, format!("unhandled result of type `{ts}`"))
            .note("a result that is dropped unhandled would lose its error")
            .hint("handle it with `catch { .. }`, forward its error with `!`, or panic with `!!`");
        self.emit(d);
    }

    /// Whether a statement may not drop a value of type `ty`: a stored result.
    pub(super) fn is_result_value(&mut self, ty: TyId) -> bool {
        self.result_parts(ty).is_some()
    }
}

/// Whether `p` matches a `Result` by its variants (`Some(true)`: `Ok(..)`, `Err(..)`, `Result::Ok(..)` or an `|` of
/// them), matches any value (`Some(false)`: a binding, `_`, or an `|` with one of those), or is another pattern (`None`).
fn result_pattern(p: &ast::Pat) -> Option<bool> {
    let is_result_variant = |path: &ast::Path| match path.segments.as_slice() {
        [.., prefix, last] => prefix.name == "Result" && matches!(last.name.as_str(), "Ok" | "Err"),
        [last] => matches!(last.name.as_str(), "Ok" | "Err"),
        [] => false,
    };
    match &p.kind {
        ast::PatKind::Wild | ast::PatKind::Binding { .. } => Some(false),
        ast::PatKind::Path(path) | ast::PatKind::Variant { path, .. } => is_result_variant(path).then_some(true),
        ast::PatKind::Or(alts) => alts.iter().try_fold(false, |any, a| Some(any | result_pattern(a)?)),
        _ => None,
    }
}
