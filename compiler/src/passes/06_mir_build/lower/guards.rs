//! Pattern guards (book: `expr/match.md`, "Guards").
//!
//! An arm takes its variables only after its guard has succeeded, so a guard that fails has moved nothing and matching
//! continues with the next arm. While the guard is evaluated, its variables can only be read: moving out of them,
//! assigning to them and linking to them mutably are compile errors.
//!
//! **A guard may change the matched value**, through a link, a global or a destructor. What the pattern found is stale
//! then:
//!
//! - A variable of a copy type is copied before the guard, and the guard and the arm use this copy. (If the guard
//!   writes nothing, [`Builder::guard_writes`], the copy is made after it, and the guard reads the matched part in
//!   place.)
//! - A link variable (of a pattern matched through a link) is a link of its own, made before the guard. The checks of
//!   links and views keep its target.
//! - A variable of a move type refers to the matched part *in place* during the guard and takes it afterwards. If the
//!   guard may change the value ([`Builder::guard_may_change`]), the value is found again, with the checks on the way
//!   to it, and the pattern is tested again: before the guard reads the variable, and before the arm takes it. If the
//!   pattern does not match any more, the program stops at the check `N` ([`Unreached::Guard`]). If it matches another
//!   value now, the arm takes the parts of that one.
//! - A link that the guard makes to such a variable (`&i`, `i.method()`, a closure that uses `i`) is a link into the
//!   matched value. The guard holds a view of the value while the link may live, as if the variable were bound in place
//!   ([`Builder::view_in_guard`]), so the value keeps its variant. The view is one of the matched value only: the guard
//!   may write what lies beside it. It is left out if the guard cannot write the value
//!   (`passes::hbc::guard_changes`).
//! - An arm that neither takes a part of the value nor links to one needs no second test.
//! - After a guard that failed, the next arm finds the value again and tests what is there now. All arms together cover
//!   only a value that stays the same, so where no arm is left, there is a check `N` too. Both depend on what *any*
//!   arm tests ([`Writing::tested`]), not only the arm of the guard: with `_ if change(m)` that one tests nothing.
//!
//! Hybrid borrow checking erases the checks `N` of a guard that cannot change the value (`passes::hbc::guard_changes`).
//! A guard that changes the value directly, by an assignment to it or a move out of it, is a compile error.

use std::collections::HashMap;
use std::rc::Rc;

use super::Builder;
use super::scopes::ScopeKind;
use super::patterns::Bind;
use crate::datastructures::instrumentation::{GUARD_CLAIM, ViewHolder};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Arm, BindingMode, ExprId, ExprKind, LocalId, PatId};
use crate::datastructures::ir::mir::{
    BlockId, GuardClaim, Local, Operand, Place, Projection, Rvalue, Statement, StatementKind, TerminatorKind, Unreached,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::{PTy, guard_links};

/// What a guard tries to do with a matched value or a part of it.
#[derive(Debug, Clone, Copy)]
pub(super) enum GuardAccess {
    Move,
    Assign,
    MutableLink,
}

/// A variable that denotes a place while a guard (or the condition of an `assume`) is evaluated.
#[derive(Debug, Clone)]
pub(super) struct InPlace {
    pub place: Place,
    /// the test to repeat before the place is read, if the guard may have changed the matched value
    pub rematch: Option<Rc<Rematch>>,
}

impl InPlace {
    /// A place that no guard can change.
    pub fn fixed(place: Place) -> InPlace {
        InPlace { place, rematch: None }
    }
}

/// The test of an arm's pattern, to repeat it.
#[derive(Debug)]
pub(super) struct Rematch {
    matched: ExprId,
    pat: PatId,
    start: Local,
    tested: Vec<Place>,
}

/// A matched value whose guard is being lowered.
#[derive(Debug)]
pub(super) struct Guarded {
    place: Place,
    expr: ExprId,
}

/// The matched value of a `match`.
pub(super) struct Matched {
    expr: ExprId,
    place: Place,
    /// a guard before the current arm may have changed the value
    stale: bool,
    /// for a `match` with guards that may write something
    writing: Option<Writing>,
}

/// What finding the matched value again needs.
struct Writing {
    /// a local whose lifetime starts when the place of the value has been found, before the first test
    start: Local,
    /// the values on the way to the matched value, computed once ([`Builder::settle_path`])
    settled: Vec<ExprId>,
    /// the places that the tests of all arms read
    tested: Vec<Place>,
    /// whether one of the guards may change what an arm tests
    changing: bool,
}

const WHY_GUARD: &str = "during a guard, the variables of the pattern can only be read: a guard that fails must leave \
                         the value unchanged for the next arm";
const HINT_GUARD: &str = "move, assign or link mutably in the arm's body, after the guard has succeeded";

impl Builder<'_, '_> {
    /// Evaluates the matched expression `expr` of a `match` with the arms `arms`.
    pub(super) fn matched_value(&mut self, expr: ExprId, arms: &[Arm]) -> Matched {
        let writes = arms.iter().filter_map(|a| a.guard).any(|g| self.guard_writes(g));
        let mut settled = Vec::new();
        if writes {
            self.settle_path(expr, &mut settled);
        }
        let place = self.scrutinee(expr);
        // (from here on nothing but the guards can change the value, or where it is)
        let writing = writes.then(|| {
            let mut tested = Vec::new();
            arms.iter().for_each(|a| self.tested_places(a.pat, place.clone(), &mut tested));
            Writing { start: self.temp(self.tcx.typed.common.bool), settled, tested, changing: false }
        });
        Matched { expr, place, stale: false, writing }
    }

    /// The place of the matched value for the tests of the next arm: found again if a guard may have changed it.
    pub(super) fn unchanged_place(&mut self, matched: &mut Matched) -> Place {
        if std::mem::take(&mut matched.stale) {
            self.place(matched.expr);
        }
        matched.place.clone()
    }

    /// Evaluates the guard `guard` of an arm whose pattern `pat` has matched with the bindings `binds` and unpacks the
    /// enums `unpacked`: link bindings and copies are established, the other bindings refer to the matched
    /// parts in place. Continues in `self.cur` if the guard holds (and the pattern still matches, if the arm takes
    /// something out of the value); otherwise exits the scopes from `depth` on and jumps to `next`. Returns the
    /// bindings to establish and the enums to unpack once the guard has succeeded.
    pub(super) fn guard(
        &mut self,
        (binds, mut unpacked): (Vec<Bind>, Vec<(Place, u32)>),
        guard: ExprId,
        pat: PatId,
        matched: &mut Matched,
        (depth, next): (usize, BlockId),
    ) -> (Vec<Bind>, Vec<(Place, u32)>) {
        let writes = self.guard_writes(guard);
        let copied = |b: &Bind| b.mode == BindingMode::Value && self.tcx.is_copy(self.hir.local(b.local).ty);
        let copies: Vec<LocalId> = binds.iter().filter(|b| writes && copied(b)).map(|b| b.local).collect();
        let (early, taken): (Vec<Bind>, Vec<Bind>) =
            binds.into_iter().partition(|b| b.mode != BindingMode::Value || copies.contains(&b.local));
        // (a value that the arm links to exclusively keeps its variant by the view of the arm)
        let links = |b: &Bind, exclusive: bool| match b.mode {
            BindingMode::Link { mutable, in_place } => (mutable && in_place) == exclusive,
            BindingMode::Value => false,
        };
        let linked = early.iter().any(|b| links(b, false)) && !early.iter().any(|b| links(b, true));
        self.bind(early, matched.expr, Vec::new());
        let changes = self.changes_value(guard, pat, matched);
        // The next arms and the end of the `match` rely on what all arms have tested. This arm may have tested less: a
        // `_` tests nothing.
        let tested_by_all = matched.writing.as_ref().map_or(&[][..], |w| &w.tested);
        let changes_any = changes || self.guard_may_change(guard, matched.expr, tested_by_all);
        // (an enum with linear values has to be consumed by the arm: it is taken)
        let consumed = |(e, _): &(Place, u32)| self.tcx.may_hold_linear(self.place_ty_id(e));
        let takes = !taken.is_empty() || linked || unpacked.iter().any(consumed);
        if changes && !takes {
            // the value may be another variant now: it stays where it is and is destroyed as what it is
            unpacked.clear();
        }
        let rematch = (changes && takes).then(|| self.rematch(pat, matched));
        self.guarded.push(Guarded { place: self.behind_new_link(&matched.place), expr: matched.expr });
        for l in &copies {
            let copy = Place::local(self.local_of(*l));
            self.guard_bindings.insert(*l, InPlace::fixed(copy));
        }
        for b in &taken {
            self.guard_bindings.insert(b.local, InPlace { place: b.place.clone(), rematch: rematch.clone() });
        }
        let cond = self.guard_condition(guard, &taken, matched);
        for l in taken.iter().map(|b| &b.local).chain(&copies) {
            self.guard_bindings.remove(l);
        }
        self.guarded.pop();
        let ok = self.new_block();
        let failed = self.new_block();
        self.branch(cond, ok, failed);
        self.cur = failed;
        self.cleanup(depth);
        self.goto(next);
        self.cur = ok;
        if changes_any {
            matched.stale = true;
            if let Some(writing) = &mut matched.writing {
                writing.changing = true;
            }
        }
        if let Some(rematch) = rematch {
            self.with_origin(guard, |this| this.match_again(&rematch));
        }
        (taken, unpacked)
    }

    /// Evaluates the condition `guard`. A view that a part of it needs ([`Self::view_in_guard`]) is held during an
    /// operand of `&&` and `||`, whose links end with it, or during the whole guard if it has temporaries to destroy:
    /// they live until its end.
    fn guard_condition(&mut self, guard: ExprId, taken: &[Bind], matched: &Matched) -> Operand {
        let split = !self.destroys_temporary(guard);
        let holds = Place::local(self.temp(self.tcx.typed.common.bool));
        self.guard_part_into(&holds, guard, split, taken, matched);
        Operand::Copy(holds)
    }

    fn guard_part_into(&mut self, dest: &Place, part: ExprId, split: bool, taken: &[Bind], matched: &Matched) {
        if let ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } = self.hir.expr(part).kind
            && split
        {
            let first = |this: &mut Self| {
                let holds = Place::local(this.temp(this.tcx.typed.common.bool));
                this.guard_part_into(&holds, lhs, split, taken, matched);
                Operand::Copy(holds)
            };
            let second = |this: &mut Self| this.guard_part_into(dest, rhs, split, taken, matched);
            return self.short_circuit_into(dest, op, first, second);
        }
        let linked = match self.guard_writes(part) {
            true => guard_links::of_expr(self.tcx.typed, self.hir, part),
            false => Default::default(),
        };
        let viewed = taken.iter().filter(|b| linked.contains_key(&b.local) && self.in_payload(&b.place));
        let viewed: Vec<&Bind> = viewed.collect();
        if viewed.is_empty() {
            return self.temp_scope(|this| this.expr_into(dest, part));
        }
        self.push_scope(ScopeKind::Block);
        let stale = self.view_in_guard(&viewed, &linked, matched);
        self.temp_scope(|this| this.expr_into(dest, part));
        self.guard_bindings.extend(stale);
        self.pop_scope();
    }

    /// Whether `place` lies in the payload of an optional or an enum that may change its variant while the storage
    /// stays.
    fn in_payload(&self, place: &Place) -> bool {
        let place = self.tcx.explicit_derefs(&self.body.locals, place);
        let steps = place.projection.iter().rev().take_while(|p| **p != Projection::Deref);
        steps.into_iter().any(|p| matches!(p, Projection::Payload | Projection::Downcast(_) | Projection::ErrorValue))
    }

    /// Lets the variables `viewed`, which the part of the guard that is evaluated next links to, refer to the matched
    /// parts through links, and holds a view of the matched value until the end of the innermost scope. Returns what
    /// the variables referred to. `linked`: the expressions that link to each variable.
    fn view_in_guard(
        &mut self,
        viewed: &[&Bind],
        linked: &HashMap<LocalId, Vec<Span>>,
        matched: &Matched,
    ) -> Vec<(LocalId, InPlace)> {
        let stale: Vec<_> = viewed.iter().map(|b| (b.local, self.guard_bindings[&b.local].clone())).collect();
        if let Some(rematch) = stale.iter().find_map(|(_, p)| p.rematch.clone()) {
            self.match_again(&rematch);
        }
        let around = self.viewable(&matched.place);
        let in_place = |b: &&Bind| Bind {
            local: b.local,
            place: around.project_all(&b.place.projection[matched.place.projection.len()..]),
            mode: BindingMode::Link { mutable: false, in_place: true },
        };
        let mut binds: Vec<Bind> = viewed.iter().map(in_place).collect();
        let registrations = self.hold_in_place_views(&mut binds, matched.expr, ViewHolder::Guard);
        for b in binds {
            let variable = self.hir.local(b.local);
            let link = self.shared_link(variable.ty);
            let l = self.new_local(link, Some(variable.name.clone()), false, variable.span);
            self.push(StatementKind::StorageLive(l));
            self.scopes.last_mut().expect("the scope of the view").locals.push(l);
            self.lock_bindings.insert(l);
            self.body.in_place.insert(l);
            self.body.guard_links.insert(l, linked[&b.local].clone());
            if let Some((_, id)) = registrations.iter().find(|(local, _)| *local == b.local) {
                self.body.lenders.insert(l, *id);
            }
            self.assign(Place::local(l), Rvalue::Link { mutable: false, place: b.place });
            self.guard_bindings.insert(b.local, InPlace::fixed(Place::local(l).project(Projection::Deref)));
        }
        stale
    }

    /// `place`, or if it is an element of a growable array or a slice, the target of a new link to it: there is no
    /// view of the elements themselves.
    fn viewable(&mut self, place: &Place) -> Place {
        let place = self.tcx.explicit_derefs(&self.body.locals, place);
        let root = place.projection.iter().rposition(|p| *p == Projection::Deref).map_or(0, |k| k + 1);
        let root = Place { projection: place.projection[..root].to_vec(), ..place.clone() };
        if matches!(self.place_ty(&root), PTy::Ty(_)) {
            return place;
        }
        let link = self.shared_link(self.place_ty_id(&place));
        let link = Place::local(self.temp(link));
        self.assign(link.clone(), Rvalue::Link { mutable: false, place });
        link.project(Projection::Deref)
    }

    /// The type of a link to a `target`, which the views of a guard need.
    fn shared_link(&self, target: TyId) -> TyId {
        let link = self.tcx.typed.types.find(&TyKind::Link { mutable: false, target });
        link.expect("the link type of what a guard links to (`view_links`)")
    }

    /// The place `p`, or for the temporary that holds the link of a matched `&x`, the place `x`.
    fn behind_new_link(&self, p: &Place) -> Place {
        let linked = |st: &Statement| match &st.kind {
            StatementKind::Assign(dest, Rvalue::Link { place, .. }) if dest == p => Some(place.clone()),
            _ => None,
        };
        if !self.in_temporary(p) {
            return p.clone();
        }
        let mut statements = self.body.blocks.iter().rev().flat_map(|bb| bb.statements.iter().rev());
        statements.find_map(linked).unwrap_or_else(|| p.clone())
    }

    /// Whether the guard `guard` of the arm with the pattern `pat` may change what this arm has tested.
    fn changes_value(&mut self, guard: ExprId, pat: PatId, matched: &Matched) -> bool {
        let mut tested = Vec::new();
        self.tested_places(pat, matched.place.clone(), &mut tested);
        tested.push(matched.place.clone());
        self.guard_may_change(guard, matched.expr, &tested)
    }

    /// The test of the pattern `pat`, to repeat it after the guard that is evaluated next.
    fn rematch(&mut self, pat: PatId, matched: &Matched) -> Rc<Rematch> {
        let mut tested = Vec::new();
        self.tested_places(pat, matched.place.clone(), &mut tested);
        let start = self.temp(self.tcx.typed.common.bool);
        Rc::new(Rematch { matched: matched.expr, pat, start, tested })
    }

    /// Finds the matched value again and tests the pattern again: if it does not match, the guard has changed the
    /// value.
    pub(super) fn match_again(&mut self, rematch: &Rematch) {
        let place = self.place(rematch.matched);
        if rematch.tested.is_empty() {
            return;
        }
        let changed = self.new_block();
        self.test_pat(rematch.pat, place, changed);
        let unchanged = std::mem::replace(&mut self.cur, changed);
        let claim = GuardClaim { start: rematch.start, tested: rematch.tested.clone(), exhausted: false };
        let operation = format!("the guard {GUARD_CLAIM}");
        self.fail_unreachable(Unreached::Guard(Box::new(claim)), operation);
        self.cur = unchanged;
    }

    /// The end of a `match` whose arms have all been tried: never reached, unless a guard changed the matched value.
    pub(super) fn no_arm_matches(&mut self, matched: Matched) {
        let Some(writing) = matched.writing else { return self.terminate(TerminatorKind::Unreachable) };
        self.unsettle(writing.settled);
        if !writing.changing {
            return self.terminate(TerminatorKind::Unreachable);
        }
        let claim = GuardClaim { start: writing.start, tested: writing.tested, exhausted: true };
        let operation = format!("the guards of this `match` {GUARD_CLAIM}");
        self.with_origin(matched.expr, |this| this.fail_unreachable(Unreached::Guard(Box::new(claim)), operation));
    }

    /// Reports `access` to `place` if it is (part of) a matched part that a binding denotes during a guard, or changes
    /// the matched value. Returns whether it is an error.
    pub(super) fn check_guard_access(&mut self, place: &Place, access: GuardAccess) -> bool {
        let binding = self.guard_bindings.iter().find(|(_, b)| place.starts_with(&b.place));
        let Some((local, whole)) = binding.map(|(l, b)| (*l, b.place == *place)) else {
            return self.check_matched_access(place, access);
        };
        let binding = self.hir.local(local);
        let what = match access {
            GuardAccess::Move => "move out of",
            GuardAccess::Assign => "assign to",
            GuardAccess::MutableLink => "link mutably to",
        };
        let part = if whole { "" } else { "a part of " };
        let name = &binding.name;
        let d = self
            .error_here(format!("cannot {what} {part}the binding `{name}` in a guard"))
            .local_label(binding.span, format!("`{name}` is bound here and denotes a part of the matched value"))
            .note(WHY_GUARD)
            .hint(HINT_GUARD);
        self.emit(d);
        true
    }

    /// Reports `access` to `place` if it changes the matched value of a guard that is being evaluated. (A mutable link
    /// need not change anything: where it matters, the pattern is tested again after the guard.)
    fn check_matched_access(&mut self, place: &Place, access: GuardAccess) -> bool {
        let what = match access {
            GuardAccess::Move => "move out of",
            GuardAccess::Assign => "assign to",
            GuardAccess::MutableLink => return false,
        };
        let Some(expr) = self.guarded.iter().find(|g| self.changes_matched(place, &g.place)).map(|g| g.expr) else {
            return false;
        };
        let (place, matched) = (self.desc(place), self.source_text(expr));
        let d = self
            .error_here(format!("cannot {what} `{place}` in a guard of the `match` on `{matched}`"))
            .local_label(self.hir.expr(expr).span, format!("the `match` tests the value of `{matched}` here"))
            .note(
                "a guard must not change the matched value: its pattern is tested before the guard, and the arm takes \
                 the parts of the value after it",
            )
            .hint(format!(
                "change `{place}` in the arm's body, or take the value out first and match on the variable holding it"
            ));
        self.emit(d);
        true
    }

    /// Whether a write to `place` certainly changes the value at `matched`, or which value `matched` names: one of the
    /// places lies in the other, for `place` in `matched` without a link on the way (the target of a link in the
    /// matched value is no part of it).
    fn changes_matched(&self, place: &Place, matched: &Place) -> bool {
        let explicit = |p: &Place| self.tcx.explicit_derefs(&self.body.locals, p);
        let (place, matched) = (explicit(place), explicit(matched));
        let inside = matched.projection.len();
        let owned = |k: usize| {
            let holder = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
            place.projection[k] != Projection::Deref
                || matches!(self.place_kind(&holder), Some(TyKind::Owner { .. } | TyKind::Buffer(_)))
        };
        matched.starts_with(&place) || (place.starts_with(&matched) && (inside..place.projection.len()).all(owned))
    }
}
