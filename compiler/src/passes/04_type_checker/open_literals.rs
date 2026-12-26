//! Checks of types with an *open* literal, an untyped literal whose type is not determined yet: `L[..]` of `L(5)`
//! implements a trait as long as the literal can become a type for which it does. Later uses may give the literal another
//! type, or none, which makes it an `i32`. The checks are therefore recorded and repeated at the end of the body, with
//! the types that the literals took.

use super::Checker;
use super::generics::Obligation;
use super::infer::InferTable;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind, Types};
use crate::utils::diag::Diag;

/// The checks of a body that are to be repeated.
#[derive(Debug, Default)]
pub(super) struct OpenChecks {
    /// the bounds that held for a type with an open literal
    bounds: Vec<Obligation>,
    /// the elements of repetitions `[x; n]`, with their types
    repetitions: Vec<(Span, TyId)>,
    /// the calls of members of generic traits, with their type arguments
    trait_calls: Vec<(DefId, Vec<TyId>, Span)>,
}

/// Literals that took a type because nothing else determined it, and what would have to be written instead.
struct Defaulted {
    spans: Vec<Span>,
    /// the type they took
    ty: TyId,
    /// a number type for which the check holds
    wanted: Option<TyId>,
}

impl<'p> Checker<'p> {
    /// Whether the type of an open literal is a part of `ty`.
    pub(super) fn has_open_literal(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        let mut open = false;
        self.types.visit_ty(ty, &mut |k| open |= matches!(k, TyKind::IntVar(_) | TyKind::FloatVar(_)));
        open
    }

    /// Repeats the check of the bound `ob`, which holds, at the end of the body if its type has an open literal.
    pub(super) fn recheck_bound(&mut self, ob: Obligation) {
        if self.has_open_literal(ob.ty) {
            self.b.open_checks.bounds.push(ob);
        }
    }

    /// Repeats the check of the element at `span` of a repetition, whose type `ty` can be cloned, at the end of the body
    /// if the type has an open literal.
    pub(super) fn recheck_repetition(&mut self, span: Span, ty: TyId) {
        if self.has_open_literal(ty) {
            self.b.open_checks.repetitions.push((span, ty));
        }
    }

    /// Repeats the check of the type arguments `ty_args` of the call at `span` of the trait member `def`, which are those
    /// of an impl, at the end of the body if one of them has an open literal.
    pub(super) fn recheck_trait_call(&mut self, def: DefId, ty_args: &[TyId], span: Span) {
        if ty_args.iter().any(|t| self.has_open_literal(*t)) {
            self.b.open_checks.trait_calls.push((def, ty_args.to_vec(), span));
        }
    }

    /// Repeats the recorded checks of the body being finished with the types that the literals took: a bound that `L[u8]`
    /// satisfies may not hold for the `L[i32]` that a value became. In a body with a rejected expression a literal may
    /// have missed the type that this expression would have given it, so nothing more is reported there.
    pub(super) fn check_open_types(&mut self) {
        let checks = std::mem::take(&mut self.b.open_checks);
        if self.diags.has_errors() && self.b.exprs.iter().any(|e| matches!(self.types.kind(e.ty), TyKind::Error)) {
            return;
        }
        for ob in checks.bounds {
            if let Some(d) = self.unmet_bound(&ob) {
                let holds = |c: &mut Self, ty: &[TyId]| c.implements(ty[0], ob.trait_);
                self.emit_for_literal(d, &[ob.ty], &holds);
            }
        }
        for (span, ty) in checks.repetitions {
            if let Some(d) = self.unrepeatable(span, ty) {
                self.emit_for_literal(d, &[ty], &|c, ty| c.is_repeatable(ty[0]));
            }
        }
        for (def, ty_args, span) in checks.trait_calls {
            if let Some(d) = self.mismatched_trait_args(def, &ty_args, span) {
                let holds = |c: &mut Self, args: &[TyId]| c.mismatched_trait_args(def, args, span).is_none();
                self.emit_for_literal(d, &ty_args, &holds);
            }
        }
    }

    /// Emits `d`, the error that a check fails for `types`. If it would not fail with another type of a literal that
    /// took its type for want of one, the error says so and proposes that type in place of its other hints.
    fn emit_for_literal(&mut self, mut d: Diag, types: &[TyId], holds: &dyn Fn(&mut Self, &[TyId]) -> bool) {
        if let Some(l) = self.defaulted_literal(types, holds) {
            let ts = self.ty_str(l.ty);
            for span in &l.spans {
                d = d.local_label(*span, format!("this literal is of type `{ts}`: nothing else determines its type"));
            }
            if let (Some(wanted), Some(span)) = (l.wanted, l.spans.first()) {
                let text = &self.program.module(self.module).source[span.lo..span.hi];
                let hint = format!("give the literal the type that is needed: `{text}{}`", self.ty_str(wanted));
                d.notes.retain(|n| !n.starts_with("hint: "));
                d = d.hint(hint);
            }
        }
        self.emit(d);
    }

    /// The literals in `types` that took their default type, one that would have to be another one for `holds` if there is
    /// one.
    fn defaulted_literal(&mut self, types: &[TyId], holds: &dyn Fn(&mut Self, &[TyId]) -> bool) -> Option<Defaulted> {
        let mut literals = Vec::new();
        for ty in types {
            self.types.visit_ty(*ty, &mut |k| {
                if let TyKind::IntVar(v) | TyKind::FloatVar(v) = k {
                    literals.push(v.0);
                }
            });
        }
        let mut found = None;
        for v in literals {
            let Some((ty, spans)) = self.infer.defaulted(v) else { continue };
            let wanted = self.number_types().into_iter().find(|n| {
                let types = self.with_literal(types, v, *n);
                self.infer.fits(&self.types, v, *n) && holds(self, &types)
            });
            let literal = Defaulted { spans, ty, wanted };
            if wanted.is_some() {
                return Some(literal);
            }
            found = found.or(Some(literal));
        }
        found
    }

    /// `types` with the type `number` for the literal `v`.
    fn with_literal(&mut self, types: &[TyId], v: u32, number: TyId) -> Vec<TyId> {
        let root = self.infer.find(v);
        let infer = &mut self.infer;
        let replace = &mut |types: &mut Types, t: TyId| {
            InferTable::var_of(types, t).filter(|v| infer.find(*v) == root).map(|_| number)
        };
        types.iter().map(|t| self.types.map_ty(*t, replace)).collect()
    }

    /// The number types, in the order in which a suffix for a literal is proposed.
    fn number_types(&mut self) -> Vec<TyId> {
        let ints = [IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64, IntTy::Usize, IntTy::I8, IntTy::I16, IntTy::I64, IntTy::Isize];
        let floats = [FloatTy::F32, FloatTy::F64];
        let ints = ints.into_iter().map(TyKind::Int);
        ints.chain(floats.into_iter().map(TyKind::Float)).map(|k| self.types.intern(k)).collect()
    }
}
