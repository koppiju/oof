//! Evaluation order (book: `expr/index.md`, "Evaluation order"): operands are evaluated from left to right, and the
//! value of each is fixed before the next one is evaluated.
//!
//! An operand that reads a place is read by the statement that uses it, after the operands to its right have been
//! evaluated. If one of them may write the place, or move the value out of it, the value is first stored in a
//! temporary ([`Builder::operands`]). What an operand may write is read off its expression ([`Writes`]): this errs on
//! the side of a temporary, but the common operands, which write nothing, need none.
//!
//! A place itself is found last: `p` in `p[i]` is read after `i`, and the target of an assignment after its value. This
//! holds for the whole path of a place ([`Builder::place_after`]): first all values on it are computed, from left to
//! right (its indices, and the value it starts from if that is not a variable), then the operands of the operation;
//! only then is the path walked, with its checks (a payload is there, an index is in bounds). No code of the program
//! runs between a check and the use of the place, so what a check found still holds: an operand that empties the array
//! or the optional on the path makes the check fail.

use std::collections::HashMap;

use super::Builder;
use crate::datastructures::ir::hir::{
    BindingMode, Body, CaptureMode, Coercion, Cond, ElemAccess, ExprId, ExprKind, ForIter, Intrinsic, LocalId, PatKind,
};
use crate::datastructures::ir::mir::{Const, Operand, Place, Projection, Rvalue};
use crate::datastructures::types::ty::TyId;

/// What a sequence of expressions may write: for each kind of write, the index of the last expression with one.
#[derive(Debug, Default)]
struct Writes {
    /// the locals assigned to, linked mutably or moved out of
    locals: HashMap<LocalId, usize>,
    /// whatever a call, or an assignment through a link, can reach: globals, heap objects and the targets of links
    reachable: Option<usize>,
}

impl Writes {
    fn is_empty(&self) -> bool {
        self.reachable.is_none() && self.locals.is_empty()
    }
}

impl Builder<'_, '_> {
    /// The operands of an operation, a constructor or a list, with the values they have from left to right.
    pub(super) fn operands(&mut self, es: &[ExprId]) -> Vec<Operand> {
        self.in_order(es, |this, e| this.operand(e))
    }

    /// The arguments of a call ([`Self::call_arg`]), with the values they have from left to right.
    pub(super) fn call_args(&mut self, es: &[ExprId]) -> Vec<Operand> {
        self.in_order(es, |this, e| this.call_arg(e))
    }

    /// The operands `lower` makes of the expressions `es`, each read before the next one is evaluated if that matters.
    pub(super) fn in_order(&mut self, es: &[ExprId], lower: impl Fn(&mut Self, ExprId) -> Operand) -> Vec<Operand> {
        let writes = self.writes(es);
        es.iter()
            .enumerate()
            .map(|(i, e)| {
                let op = lower(self, *e);
                match op.place() {
                    Some(p) if self.may_change(&writes, i, *e, p) => self.stored_operand(op, self.ty(*e)),
                    _ => op,
                }
            })
            .collect()
    }

    /// The two operands of an operation, with the values they have from left to right.
    pub(super) fn operand_pair(&mut self, lhs: ExprId, rhs: ExprId) -> [Operand; 2] {
        self.operands(&[lhs, rhs]).try_into().expect("two expressions make two operands")
    }

    /// The operands of the comparison `lhs op rhs`: a comparison reads its operands and does not move them (an enum
    /// without payload can be compared whether or not it is copied). A value that is not copied and not in a place is
    /// stored in a temporary, which keeps it, so that it is destroyed after the comparison (or reported, if it is
    /// linear). A variant written as an operand only says what to compare with, like a pattern: it is stored in a
    /// temporary, which has the type of the enum, but no scope destroys it.
    pub(super) fn compared_pair(&mut self, lhs: ExprId, rhs: ExprId) -> [Operand; 2] {
        let compared = |this: &mut Self, e| match this.as_const(e) {
            Some(Const::Def(_)) => {
                let variant = Place::local(this.temp_unscoped(this.ty(e)));
                this.expr_into(&variant, e);
                Operand::Copy(variant)
            }
            None if this.is_place(e) => Operand::Copy(this.place(e)),
            _ if !this.tcx.is_copy(this.ty(e)) => Operand::Copy(this.eval_to_temp(e)),
            _ => this.operand(e),
        };
        self.in_order(&[lhs, rhs], compared).try_into().expect("two expressions make two operands")
    }

    /// The place of the expression `place` and what `evaluate` makes of the `operands` evaluated after it. If one of
    /// them may write something, the values on the path of the place are computed first, then the operands, and the
    /// place is found last (see the module documentation). Otherwise nothing tells the orders apart, and the place is
    /// found first, without temporaries.
    pub(super) fn place_after<T>(
        &mut self,
        place: ExprId,
        operands: &[ExprId],
        evaluate: impl FnOnce(&mut Self) -> T,
    ) -> (Place, T) {
        if !operands.iter().any(|e| self.may_write(*e)) {
            let p = self.place(place);
            return (p, evaluate(self));
        }
        let mut settled = Vec::new();
        self.settle_path(place, &mut settled);
        let value = evaluate(self);
        let p = self.place(place);
        self.unsettle(settled);
        (p, value)
    }

    /// What `find` makes of the place expressions `es`, which one operation uses together: it runs after all values on
    /// their paths have been computed from left to right, unless computing them writes nothing.
    pub(super) fn places_together<T>(&mut self, es: &[ExprId], find: impl FnOnce(&mut Self) -> T) -> T {
        let mut settled = Vec::new();
        if es.iter().skip(1).any(|e| self.place_writes(*e)) {
            es.iter().for_each(|e| self.settle_path(*e, &mut settled));
        }
        let found = find(self);
        self.unsettle(settled);
        found
    }

    /// Computes the values on the path of the place expression `e` from left to right, each into a temporary that
    /// [`Self::place`] reads until [`Self::unsettle`] is called for the expressions added to `settled`.
    pub(super) fn settle_path(&mut self, e: ExprId, settled: &mut Vec<ExprId>) {
        if self.preplaced.contains_key(&e) {
            return;
        }
        if !self.is_place(e) {
            return self.settle(e, settled);
        }
        if let ExprKind::Index { base, index } = self.hir.expr(e).kind {
            self.settle_path(base, settled);
            if self.const_index(index).is_none() && !self.preplaced.contains_key(&index) {
                self.settle(index, settled);
            }
        } else if let Some(base) = path_base(self.hir, e) {
            self.settle_path(base, settled);
        }
    }

    /// Computes the value of `e` into a temporary that [`Self::place`] reads.
    fn settle(&mut self, e: ExprId, settled: &mut Vec<ExprId>) {
        let t = self.with_origin(e, |this| {
            let t = this.temp(this.ty(e));
            this.expr_into(&Place::local(t), e);
            t
        });
        self.preplaced.insert(e, t);
        settled.push(e);
    }

    /// Ends the use of the temporaries of [`Self::settle_path`]: an expression that is lowered again is computed again.
    pub(super) fn unsettle(&mut self, settled: Vec<ExprId>) {
        for e in settled {
            self.preplaced.remove(&e);
        }
    }

    /// The value assigned to `place`, read before evaluating the place can write what it is read from.
    pub(super) fn value_before_place(&mut self, value: ExprId, place: ExprId) -> Operand {
        if self.place_writes(place) { Operand::Move(self.eval_to_temp(value)) } else { self.operand(value) }
    }

    /// Whether evaluating the place expression `place` may write something: its indices contain calls or assignments.
    pub(super) fn place_writes(&self, place: ExprId) -> bool {
        let mut writes = Writes::default();
        self.path_writes(place, 0, &mut writes);
        !writes.is_empty()
    }

    /// The operand `op` of type `ty`, stored in a temporary. The copy of a value that is not copied otherwise (an operand
    /// of a comparison) is a duplicate: its place still owns the value, so no scope destroys the temporary, not even
    /// if a later operand leaves the statement early.
    fn stored_operand(&mut self, op: Operand, ty: TyId) -> Operand {
        let duplicate = matches!(op, Operand::Copy(_)) && !self.tcx.is_copy(ty);
        let t = Place::local(if duplicate { self.temp_unscoped(ty) } else { self.temp(ty) });
        self.assign(t.clone(), Rvalue::Use(op));
        if duplicate { Operand::Copy(t) } else { Operand::Move(t) }
    }

    /// Whether evaluating `e` may write something, or run code that may (see [`Self::value_writes`]).
    pub(super) fn may_write(&self, e: ExprId) -> bool {
        let mut writes = Writes::default();
        self.value_writes(e, 0, &mut writes);
        !writes.is_empty()
    }

    /// Whether evaluating the guard `guard` may write something, or run code that may.
    pub(super) fn guard_writes(&self, guard: ExprId) -> bool {
        !self.writes_of_guard(guard).is_empty()
    }

    /// What evaluating the guard `guard` may write. The temporaries of a guard end with it, before the arm begins, so
    /// their destructors count too (those of other operands run after the operation, at the end of the statement).
    fn writes_of_guard(&self, guard: ExprId) -> Writes {
        let mut writes = Writes::default();
        self.value_writes(guard, 0, &mut writes);
        if self.destroys_temporary(guard) {
            writes.reachable = Some(0);
        }
        writes
    }

    /// Whether `e` or a part of it is a value whose destruction does more than release links, and that may live until
    /// the end of `e`. (The temporaries of the statements in a block end with them.)
    pub(super) fn destroys_temporary(&self, e: ExprId) -> bool {
        let ex = self.hir.expr(e);
        let parts = match &ex.kind {
            ExprKind::Block(block) => block.tail.into_iter().collect(),
            kind => kind.children().0,
        };
        (!self.is_place(e) && self.tcx.needs_destroy(ex.ty) && !self.tcx.destroys_only_links(ex.ty))
            || parts.into_iter().any(|c| self.destroys_temporary(c))
    }

    /// Whether evaluating the guard `guard` may change the value of the matched expression `matched`, which is read at
    /// `places`. A place behind a pointer counts by where it leads, also if the pointer itself is in a temporary: any
    /// write may change it.
    pub(super) fn guard_may_change(&mut self, guard: ExprId, matched: ExprId, places: &[Place]) -> bool {
        let writes = self.writes_of_guard(guard);
        let source = linked_place(&self.hir.expr(matched).kind).unwrap_or(matched);
        let root = root_local(self.hir, source);
        if root.is_some_and(|l| writes.locals.contains_key(&l)) {
            return true;
        }
        let elsewhere = |p: &Place| {
            let place = self.tcx.explicit_derefs(&self.body.locals, p);
            place.global.is_some() || place.projection.contains(&Projection::Deref)
        };
        (!writes.is_empty() && places.iter().any(elsewhere))
            || (writes.reachable.is_some() && root.is_some_and(|l| self.linked_mutably(l)))
    }

    /// What the expressions `es` after the first may write.
    fn writes(&self, es: &[ExprId]) -> Writes {
        let mut writes = Writes::default();
        for (i, e) in es.iter().enumerate().skip(1) {
            self.value_writes(*e, i, &mut writes);
        }
        writes
    }

    /// Whether an expression after the `i`-th one may change the value at `place`, which the `i`-th one, `e`, reads.
    fn may_change(&mut self, writes: &Writes, i: usize, e: ExprId, place: &Place) -> bool {
        let later = |at: Option<&usize>| at.is_some_and(|at| *at > i);
        // a variable of a pattern that refers to the matched value, which the guard may change
        let stale = |l| self.guard_bindings.get(&l).is_some_and(|b| b.rematch.is_some());
        if root_local(self.hir, e).is_some_and(stale) {
            return later(writes.reachable.as_ref()) || writes.locals.values().any(|at| *at > i);
        }
        let root = root_local(self.hir, e).filter(|l| self.locals.get(l) == Some(&place.local));
        if root.is_some_and(|l| later(writes.locals.get(&l))) {
            return true;
        }
        if !later(writes.reachable.as_ref()) {
            return false;
        }
        !self.tcx.root_is_local(&self.body.locals, place) || root.is_some_and(|l| self.linked_mutably(l))
    }

    /// Whether the body links mutably to the local `l` or to a part of it anywhere.
    fn linked_mutably(&mut self, l: LocalId) -> bool {
        if self.linked_mutably.is_none() {
            let es = (0..self.hir.exprs.len()).map(|e| ExprId(e as u32));
            self.linked_mutably = Some(es.flat_map(|e| self.mutably_used(e)).collect());
        }
        self.linked_mutably.as_ref().is_some_and(|linked| linked.contains(&l))
    }

    /// Adds what evaluating the value of `e`, the `i`-th expression, may write.
    fn value_writes(&self, e: ExprId, i: usize, writes: &mut Writes) {
        let hir = self.hir;
        let ex = hir.expr(e);
        if self.preplaced.contains_key(&e) {
            return;
        }
        if self.is_place(e) {
            // a value of a move type is moved out of the place
            if !self.tcx.is_copy(ex.ty)
                && let Some(l) = root_local(hir, e)
            {
                writes.locals.insert(l, i);
            }
            return self.path_writes(e, i, writes);
        }
        for l in self.mutably_used(e) {
            writes.locals.insert(l, i);
        }
        match &ex.kind {
            ExprKind::Lit(_) | ExprKind::Str(_) | ExprKind::FnRef { .. } | ExprKind::Const(_) | ExprKind::None => {}
            ExprKind::Slice { base, lo, hi, .. } => {
                self.path_writes(*base, i, writes);
                lo.iter().chain(hi).for_each(|bound| self.value_writes(*bound, i, writes));
            }
            kind if let Some(place) = linked_place(kind) => self.path_writes(place, i, writes),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.value_writes(*lhs, i, writes);
                self.value_writes(*rhs, i, writes);
            }
            ExprKind::Intrinsic { kind: Intrinsic::Len, args } => {
                args.iter().for_each(|a| self.path_writes(*a, i, writes));
            }
            kind => {
                if !computes_only(kind) {
                    writes.reachable = Some(i);
                }
                kind.children().0.into_iter().for_each(|c| self.value_writes(c, i, writes));
            }
        }
    }

    /// Adds what evaluating the place expression `e` may write, whose value is not moved: its indices, and the value
    /// it starts from if that is not a variable.
    fn path_writes(&self, e: ExprId, i: usize, writes: &mut Writes) {
        match &self.hir.expr(e).kind {
            ExprKind::Local(_) | ExprKind::Static(_) | ExprKind::CallValue => {}
            ExprKind::Index { base, index } => {
                self.path_writes(*base, i, writes);
                self.value_writes(*index, i, writes);
            }
            _ => match path_base(self.hir, e) {
                Some(base) => self.path_writes(base, i, writes),
                None => self.value_writes(e, i, writes),
            },
        }
    }

    /// The variables that the expression `e` itself, without its sub-expressions, writes or links mutably.
    fn mutably_used(&self, e: ExprId) -> Vec<LocalId> {
        let hir = self.hir;
        let ex = hir.expr(e);
        let binds_mutable_link = |p: &_| match &hir.pat(*p).kind {
            PatKind::Binding { mode, .. } => matches!(mode, BindingMode::Link { mutable: true, .. }),
            PatKind::Wild => false,
            _ => true,
        };
        let place = match &ex.kind {
            kind if self.is_mutable_link(ex.ty) && let Some(place) = linked_place(kind) => place,
            ExprKind::Assign { place, .. } => *place,
            ExprKind::For { iter: ForIter::Elements { seq, access: ElemAccess::Link { mutable: true } }, .. } => *seq,
            ExprKind::Match { scrutinee, arms } if arms.iter().any(|a| binds_mutable_link(&a.pat)) => *scrutinee,
            ExprKind::If { cond: Cond::Pattern { pat, expr }, .. } | ExprKind::While { cond: Cond::Pattern { pat, expr }, .. }
                if binds_mutable_link(pat) =>
            {
                *expr
            }
            ExprKind::Lock { targets, .. } => {
                return targets.iter().filter(|t| t.mutable).filter_map(|t| root_local(hir, t.place)).collect();
            }
            ExprKind::Spawn { captures, .. } => {
                let written = |mode| matches!(mode, CaptureMode::Write | CaptureMode::Move);
                return captures.iter().filter(|c| written(c.mode)).map(|c| c.local).collect();
            }
            _ => return Vec::new(),
        };
        root_local(hir, place).into_iter().collect()
    }
}

/// Whether an expression only computes a value from its sub-expressions. All others count as writes: calls and
/// assignments, and the expressions with blocks or conditions, at whose end variables and temporaries may be destroyed.
/// The type checker has made calls of the operators and conversions that a program defines (`==` by an `Eq`, an `@implicit
/// init`), so the operations here are those of the language, which run no code of the program.
fn computes_only(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::EmptySequence
            | ExprKind::SizeOf(_)
            | ExprKind::NewBuffer
            | ExprKind::Some(_)
            | ExprKind::List(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Unsafe(_)
            | ExprKind::Unary { .. }
            | ExprKind::New(_)
            | ExprKind::Cast(_)
            | ExprKind::Coerce { .. }
            | ExprKind::StructInit { .. }
            | ExprKind::VariantInit { .. }
    )
}

/// The place that a link, a slice or a conversion to a link links to.
fn linked_place(kind: &ExprKind) -> Option<ExprId> {
    match kind {
        ExprKind::Link { place, .. } | ExprKind::Slice { base: place, .. } => Some(*place),
        ExprKind::Coerce { kind: Coercion::OwnerToLink | Coercion::OptionalOwnerToLink | Coercion::ToSlice, expr } => {
            Some(*expr)
        }
        _ => None,
    }
}

/// The expression whose place a place expression without an index of its own refines.
fn path_base(hir: &Body, e: ExprId) -> Option<ExprId> {
    match hir.expr(e).kind {
        ExprKind::Deref(base)
        | ExprKind::Unwrap(base)
        | ExprKind::Field { base, .. }
        | ExprKind::Coerce { kind: Coercion::Reinterpret | Coercion::Freeze, expr: base } => Some(base),
        _ => None,
    }
}

/// The variable that a place expression, or a tuple with other element names, starts from.
fn root_local(hir: &Body, e: ExprId) -> Option<LocalId> {
    match hir.expr(e).kind {
        ExprKind::Local(l) => Some(l),
        ExprKind::Index { base, .. } => root_local(hir, base),
        // (no step of a path: a part of the converted tuple is taken out of its value, for which the whole tuple is read)
        ExprKind::Coerce { kind: Coercion::TupleNames, expr } => root_local(hir, expr),
        _ => root_local(hir, path_base(hir, e)?),
    }
}
