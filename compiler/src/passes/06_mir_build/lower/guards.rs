//! Pattern guards (book: `expr/match.md`, "Guards").
//!
//! The bindings of an arm are established only after its guard has succeeded, so a guard that fails has moved
//! nothing and matching continues with the next arm on the unchanged scrutinee. While the guard is evaluated, the
//! by-value bindings of the pattern denote the matched parts *in place*: a use of such a binding is lowered to the
//! scrutinee place it would be bound from. These places are read-only during the guard: moving out of them,
//! assigning to them and linking to them mutably are compile errors. Link bindings (patterns matched through a link
//! to an optional or enum) move nothing and are established before the guard.

use super::Builder;
use super::patterns::Bind;
use crate::datastructures::ir::hir::{BindingMode, ExprId};
use crate::datastructures::ir::mir::{BlockId, Place};

/// What a guard tries to do with the matched part a binding denotes.
#[derive(Debug, Clone, Copy)]
pub(super) enum GuardAccess {
    Move,
    Assign,
    MutableLink,
}

const WHY_GUARD: &str = "during a guard, the bindings refer to the matched value in place and can only be read: a \
                         guard that fails must leave the value unchanged for the next arm";
const HINT_GUARD: &str = "move, assign or link mutably in the arm's body, after the guard has succeeded";

impl Builder<'_, '_> {
    /// Evaluates the guard `guard` of an arm whose pattern has matched with the bindings `binds`: link bindings are
    /// established, by-value bindings refer to the matched parts in place. Continues in `self.cur` if the guard
    /// holds; otherwise exits the scopes from `depth` on and jumps to `next`. Returns the bindings to establish once
    /// the guard has succeeded. `matched`: the matched expression.
    pub(super) fn guard(
        &mut self,
        binds: Vec<Bind>,
        guard: ExprId,
        matched: ExprId,
        depth: usize,
        next: BlockId,
    ) -> Vec<Bind> {
        let (links, by_value): (Vec<Bind>, Vec<Bind>) =
            binds.into_iter().partition(|b| matches!(b.mode, BindingMode::Link { .. }));
        self.bind(links, matched, Vec::new());
        for b in &by_value {
            self.guard_bindings.insert(b.local, b.place.clone());
        }
        let cond = self.cond_value(guard);
        for b in &by_value {
            self.guard_bindings.remove(&b.local);
        }
        let ok = self.new_block();
        let failed = self.new_block();
        self.branch(cond, ok, failed);
        self.cur = failed;
        self.cleanup(depth);
        self.goto(next);
        self.cur = ok;
        by_value
    }

    /// Reports `access` to `place` if it is (part of) a matched part that a binding denotes during a guard.
    pub(super) fn check_guard_access(&mut self, place: &Place, access: GuardAccess) {
        let Some((local, whole)) =
            self.guard_bindings.iter().find(|(_, p)| place.starts_with(p)).map(|(l, p)| (*l, p == place))
        else {
            return;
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
    }
}
