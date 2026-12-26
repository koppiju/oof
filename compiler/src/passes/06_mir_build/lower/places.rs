//! Places of place expressions and bounds checks (`B`).

use super::Builder;
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, LocalId};
use crate::datastructures::ir::mir::{
    Local, Operand, Origin, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind, TerminatorKind, UNWRAPPED_NONE,
};
use crate::datastructures::types::ty::TyKind;

/// The bounds check of an index into the sequence at `base`, for the expression at `origin`.
pub(super) struct IndexCheck {
    base: Place,
    index: Local,
    pub origin: Origin,
}

impl Builder<'_, '_> {
    /// Whether the expression denotes a place (rather than a value that must be evaluated into a temporary).
    pub(super) fn is_place(&self, e: ExprId) -> bool {
        if self.preplaced.contains_key(&e) {
            return true;
        }
        matches!(
            self.hir.expr(e).kind,
            ExprKind::CallValue
                | ExprKind::Local(_)
                | ExprKind::Static(_)
                | ExprKind::Deref(_)
                | ExprKind::Field { .. }
                | ExprKind::Index { .. }
                | ExprKind::Unwrap(_)
        ) || matches!(self.hir.expr(e).kind, ExprKind::Coerce { kind: Coercion::Reinterpret, expr } if self.is_place(expr))
    }

    /// Whether the place expression `e` lies in memory reached through a raw pointer: its last dereference is
    /// of a raw pointer (raw pointers are only dereferenced explicitly; links and owners also implicitly, by field
    /// and index projections). Such memory may be uninitialized, so an assignment to the place does not destroy
    /// the old value (D139).
    pub(super) fn behind_raw_pointer(&self, e: ExprId) -> bool {
        match &self.hir.expr(e).kind {
            ExprKind::Deref(x) => matches!(self.kind(self.ty(*x)), TyKind::Raw { .. }),
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                !matches!(self.kind(self.ty(*base)), TyKind::Link { .. } | TyKind::Owner { .. })
                    && self.behind_raw_pointer(*base)
            }
            _ => false,
        }
    }

    /// The place of a place expression; value expressions are evaluated into a temporary.
    pub(super) fn place(&mut self, e: ExprId) -> Place {
        if let Some(t) = self.preplaced.get(&e) {
            return Place::local(*t);
        }
        self.with_origin(e, |this| {
            let hir = this.hir;
            match &hir.expr(e).kind {
                ExprKind::Local(l) => this.local_place(*l),
                ExprKind::Static(d) => Place::global(*d),
                ExprKind::CallValue => {
                    let result = *this.call_results.last().expect("`CallValue` outside of a handled call");
                    this.result_value_place(result)
                }
                ExprKind::Deref(x) => this.place(*x).project(Projection::Deref),
                // an `ext` type has the representation of its type (D150)
                ExprKind::Coerce { kind: Coercion::Reinterpret, expr } if this.is_place(*expr) => this.place(*expr),
                ExprKind::Field { base, index, .. } => this.place(*base).project(Projection::Field(*index)),
                ExprKind::Index { base, index } => this.index_place(*base, *index),
                ExprKind::Unwrap(x) => {
                    let p = this.place(*x);
                    this.unwrap_place(p)
                }
                _ => this.eval_to_temp(e),
            }
        })
    }

    /// The place of a HIR local: its MIR local, or the matched part a guard binding denotes.
    pub(super) fn local_place(&mut self, l: LocalId) -> Place {
        match self.guard_bindings.get(&l) {
            Some(p) => p.clone(),
            None => Place::local(self.local_of(l)),
        }
    }

    /// Evaluates a value expression into a new temporary of the current scope.
    pub(super) fn eval_to_temp(&mut self, e: ExprId) -> Place {
        let t = Place::local(self.temp(self.ty(e)));
        self.expr_into(&t, e);
        t
    }

    /// `u1` operand telling whether the optional place `p` holds `some`: a new temporary that nothing links to, which the
    /// initialization analysis relies on where a branch tests it (`Analysis::none_on_false_edge`).
    pub(super) fn is_some(&mut self, p: &Place) -> Operand {
        let t = Place::local(self.temp(self.tcx.typed.common.bool));
        self.push(StatementKind::Assign(t.clone(), Rvalue::IsSome(p.clone())));
        Operand::Copy(t)
    }

    /// The payload of the optional place `p` (`x!!`); panics if it is `none`.
    pub(super) fn unwrap_place(&mut self, p: Place) -> Place {
        let cond = self.is_some(&p);
        let ok = self.new_block();
        let bad = self.new_block();
        self.terminate(TerminatorKind::If { cond, then: ok, else_: bad });
        self.cur = bad;
        self.terminate(TerminatorKind::Panic(UNWRAPPED_NONE.into()));
        self.cur = ok;
        p.project(Projection::Payload)
    }

    /// The value of a constant index expression.
    pub(super) fn const_index(&self, e: ExprId) -> Option<u64> {
        match &self.hir.expr(e).kind {
            ExprKind::Lit(hir::Lit::Int(v)) => u64::try_from(*v).ok(),
            ExprKind::Coerce { kind: Coercion::NumericWiden | Coercion::Unify, expr } => self.const_index(*expr),
            _ => None,
        }
    }

    /// `base[index]`, with a bounds check unless the index is a constant below the length of the array `base`.
    /// The length is compared here, for this instance: the type checker reports literals beyond a length it knows,
    /// but the length of `[T; N]` is a number only per instance, and nothing may rely on an error that another pass
    /// gives for some of the forms a constant index is written in.
    fn index_place(&mut self, base: ExprId, index: ExprId) -> Place {
        let usize = self.tcx.typed.common.usize;
        let constant = self.const_index(index);
        let (b, i) = self.place_after(base, &[index], |this| match (constant, this.preplaced.get(&index).copied()) {
            (Some(_), _) => None,
            (None, Some(settled)) => Some(settled),
            (None, None) => {
                let i = this.temp(usize);
                this.expr_into(&Place::local(i), index);
                Some(i)
            }
        });
        if let Some(TyKind::Array { len, .. }) = self.place_kind(&b)
            && let Some(len) = len.known()
            && let Some(c) = constant
            && c < len
        {
            return b.project(Projection::ConstIndex(c));
        }
        let i = i.unwrap_or_else(|| {
            let i = self.temp(usize);
            self.expr_into(&Place::local(i), index);
            i
        });
        let check = IndexCheck { base: b.clone(), index: i, origin: self.origin };
        match &mut self.pending_checks {
            Some(pending) => pending.push(check),
            None => self.index_check(check),
        }
        b.project(Projection::Index(i))
    }

    /// The place of the place expression `e`, whose indexes are read now, and the bounds checks of these indexes, in
    /// the order they have to run in. They are left to the caller, who emits them ([`Self::index_check`]) right
    /// before it uses the place. `e` must compute nothing but its indexes.
    pub(super) fn place_with_checks(&mut self, e: ExprId) -> (Place, Vec<IndexCheck>) {
        let outer = self.pending_checks.replace(Vec::new());
        let p = self.place(e);
        let checks = std::mem::replace(&mut self.pending_checks, outer).expect("the checks collected here");
        (p, checks)
    }

    /// Emits the bounds check of an index: it reads the length of the sequence here.
    pub(super) fn index_check(&mut self, check: IndexCheck) {
        let origin = std::mem::replace(&mut self.origin, check.origin);
        let len = self.temp(self.tcx.typed.common.usize);
        self.push(StatementKind::Assign(Place::local(len), Rvalue::Len(check.base.clone())));
        let desc = format!("bounds check: index into `{}`", self.desc(&check.base));
        self.bounds_check(check.index, len, desc);
        self.origin = origin;
    }

    /// The bounds check (`B`) `index < len`.
    pub(super) fn bounds_check(&mut self, index: Local, len: Local, desc: String) {
        let op = RtOpKind::CheckBounds { index: Operand::Copy(Place::local(index)), len: Operand::Copy(Place::local(len)) };
        self.rt(RtKind::BoundsCheck, op, desc);
    }

    /// The storage a slice of `p` points into: links, owners and raw pointers are dereferenced, and so are slices
    /// and growable arrays (to their element storage), so that the place names the root the slice links into —
    /// a local array, or the target root of a link, slice or growable array.
    pub(super) fn sequence_place(&self, mut p: Place) -> Place {
        while matches!(
            self.place_kind(&p),
            Some(
                TyKind::Link { .. }
                    | TyKind::Owner { .. }
                    | TyKind::Raw { .. }
                    | TyKind::Slice { .. }
                    | TyKind::Buffer(_)
            )
        ) {
            p = p.project(Projection::Deref);
        }
        p
    }

    /// The place of the growable array handle a `push`/`pop` operates on (`buf` may be a link to it).
    pub(super) fn buffer_handle(&self, buf: &Place) -> Place {
        match self.place_kind(buf) {
            Some(TyKind::Link { .. }) => buf.project(Projection::Deref),
            _ => buf.clone(),
        }
    }

    /// The expression of the place a link argument points to (`&mut buf` → `buf`), or of the link itself.
    pub(super) fn link_target(&self, e: ExprId) -> ExprId {
        match self.hir.expr(e).kind {
            ExprKind::Link { place, .. } => place,
            _ => e,
        }
    }

    /// The place of [`Self::link_target`].
    pub(super) fn link_target_place(&mut self, e: ExprId) -> Place {
        self.place(self.link_target(e))
    }
}
