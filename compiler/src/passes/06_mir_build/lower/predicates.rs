//! The memory predicates `unlinked(p)`, `owns(p, q)`, `unviewed(p)` and `unlocked` (D104; book: `hbc/assume.md`).
//!
//! Each predicate asks whether a check of hybrid borrow checking would succeed now, and is lowered to that check as a
//! *test* ([`RtOp::test`]): the operation stores whether the check succeeds instead of failing.
//!
//! | predicate | test of | succeeds iff |
//! |---|---|---|
//! | `unlinked(p)` | `L`: the lifetime check of destroying the value at `p` | no counted link points into a storage root the destruction would free or check (the heap objects and element storage the value owns, and the root containing `p`) |
//! | `owns(p, q)` | `O`: the ownership check of installing the value at `p` into `q`, negated | an object the value owns (transitively) is, or is an ancestor of, the root containing `q` |
//! | `unviewed(p)` | `A`: the access check of a write to `p` | no held view (`lock` block, context) conflicts with a write to the root containing `p` |
//! | `unlocked` | `D`: the deadlock check | the thread holds no lock on shared-mutable storage |
//!
//! The tests are instrumentation sites of the check's kind, so the analyses treat them like the checks: they read
//! the same metadata (which therefore stays maintained), and a test the analyses prove is replaced by `true`. In the
//! condition of an `assume`, the tests are part of the assumption's check ([`SiteRole::AssumedTest`]), whose report
//! category is that of the first predicate.

use super::Builder;
use crate::datastructures::instrumentation::{SiteRole, category};
use crate::datastructures::ir::ast::UnOp;
use crate::datastructures::ir::hir::{ExprId, Intrinsic};
use crate::datastructures::ir::mir::{Operand, Place, RtKind, RtOp, RtOpKind, Rvalue, StatementKind, Wait};

impl Builder<'_, '_> {
    /// `dest = kind(args)` for a memory predicate `kind` (see the module documentation).
    pub(super) fn predicate_into(&mut self, dest: &Place, kind: Intrinsic, args: &[ExprId]) {
        let places: Vec<Place> = args.iter().map(|a| self.place(*a)).collect();
        let place = |i: usize| places[i].clone();
        let (rt_kind, op) = match kind {
            Intrinsic::Unlinked => (RtKind::LifetimeCheck, RtOpKind::CheckUnlinked { place: place(0) }),
            Intrinsic::Owns => {
                (RtKind::OwnershipCheck, RtOpKind::CheckNotAncestor { owner: place(0), destination: place(1) })
            }
            Intrinsic::Unviewed => (RtKind::AccessCheck, RtOpKind::CheckAccess { place: place(0), write: true }),
            // a test waits for nothing; the kind of wait only names the wait in diagnostics of refuted checks
            _ => (RtKind::DeadlockCheck, RtOpKind::CheckNoLocksHeld { wait: Wait::Lock }),
        };
        let what: Vec<String> = places.iter().map(|p| format!("`{}`", self.desc(p))).collect();
        let id = self.site(rt_kind, format!("test: `{}` of {}", kind.name(), what.join(", ")));
        let role = match &mut self.assumed_categories {
            Some(categories) => {
                categories.push(category(rt_kind));
                SiteRole::AssumedTest
            }
            None => SiteRole::Test,
        };
        self.sites.set_role(id, role);
        // `owns` holds iff the ownership check would fail
        let result = match kind {
            Intrinsic::Owns => Place::local(self.temp(self.tcx.typed.common.bool)),
            _ => dest.clone(),
        };
        self.push(StatementKind::Rt(RtOp { id, kind: op, test: Some(result.clone()) }));
        if kind == Intrinsic::Owns {
            self.assign(dest.clone(), Rvalue::Unary(UnOp::Not, Operand::Copy(result)));
        }
    }
}
