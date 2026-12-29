//! The holders whose links stay outside an old value from its move to its destruction (book: `hbc/lifetime.md`, "Links
//! into owned storage").
//!
//! An overwrite whose old value has a destructor is `t = move (*h).f; (*h).f = v; ..; destroy t`: the value `t` is
//! destroyed after the writes of the (single or joint) assignment. At the move the link in `h`, and the links it is
//! derived from (`derived`), point to storage that contains or owned the place, so to nothing `t` owns: these holders
//! are *outside*, and the lifetime check of `t` ignores them. The statements in between may change that, although no
//! place names `t`: links into it may exist (`h.kid, p = none, k`, where `k` links to the old value of `h.kid`).
//!
//! [`LinkFlow::still_outside`] follows the statements from the move to the destruction, which lie in one block (if the
//! move is not found there, no holder is outside at all). By induction, two things can let a holder link into `t`:
//!
//! - **The link changes.** The holder is written, directly or through a link to it. It no longer counts as outside.
//! - **`t` grows.** An owning value that contains the target of the holder is stored into storage `t` owns. (A place
//!   reached by owners only from a local, or from a link that is still outside, lies elsewhere.) User code run in
//!   between, by the destruction of another old value, may do so as well.
//!
//! Whether such a store reaches `t` is a question for the regions: `regions` ignores the holders only if at every
//! statement of [`Outside::stores`] and [`Outside::user_code`] the region of `t` is tracked, and the place stored into
//! lies in no region of its class. A link into a tracked region is held by a holder labelled with the class, so the
//! place would be located there if a link into `t` were on the way to it. User code is given no variable of the body: it
//! is the destructor of another old value, and the links it finds lie in that value (or in what they lead to). For a
//! link of that value into a tracked region the destruction itself opens the region
//! (`region_flow::region_statement`), so that the check stays. (A link to a local that holds links would let user code
//! use those, so if there is one, nothing is known after user code.)

use std::collections::BTreeSet;

use super::link_flow::LinkFlow;
use crate::datastructures::ir::mir::{Local, Operand, Place, RtOpKind, Rvalue, Statement, StatementKind};
use crate::passes::hbc::summaries::runs_destructors;
use crate::passes::hbc::types::Crossing;

/// The holders that do not link into an old value when it is destroyed (module documentation).
#[derive(Debug, Default)]
pub(super) struct Outside {
    pub holders: BTreeSet<Local>,
    /// the positions, in the block, of the statements that store an owning value where a link or a global leads to
    /// (`Event::OwnerStored`): `holders` are outside only if no such place lies in the region of the old value
    pub stores: Vec<usize>,
    /// the positions of the statements that run user code: `holders` are outside only if no link that a holder doesn't
    /// account for leads into the region of the old value there
    pub user_code: Vec<usize>,
}

impl LinkFlow<'_> {
    /// Of the holders `outside` at the move of an old value, those that are outside at its destruction, after the
    /// statements `since`; the first of them is the statement `first` of its block.
    pub(super) fn still_outside(&self, outside: BTreeSet<Local>, since: &[Statement], first: usize) -> Outside {
        let mut out = Outside { holders: outside, ..Outside::default() };
        for (k, st) in since.iter().enumerate() {
            if out.holders.is_empty() || !self.step(&mut out, &st.kind, first + k) {
                return Outside::default();
            }
        }
        out
    }

    /// The effect of the statement `st`, the `k`-th of its block, on `out`; `false`: nothing is known after it.
    fn step(&self, out: &mut Outside, st: &StatementKind, k: usize) -> bool {
        match st {
            StatementKind::Assign(dest, rv) => {
                if self.stores_owner(rv) && self.owns(dest) && !self.stored_outside(dest, &out.holders) {
                    out.stores.push(k);
                }
                self.written(dest, out);
            }
            StatementKind::SetNone(p) => self.written(p, out),
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                out.holders.remove(l);
            }
            StatementKind::DestroyGroup { .. } if !runs_destructors(self.rel, self.body, st) => {}
            StatementKind::DestroyGroup { .. } if !self.lends_links() => out.user_code.push(k),
            StatementKind::Rt(op) if !waits_for_lock(&op.kind) => {}
            StatementKind::EmptyObligation(_) | StatementKind::CondObligation(_) | StatementKind::Nop => {}
            // (drop elaboration leaves neither a `Drop` nor an `OverwriteEnd`)
            StatementKind::Rt(_)
            | StatementKind::DestroyGroup { .. }
            | StatementKind::Drop(_)
            | StatementKind::OverwriteEnd(_)
            | StatementKind::ReleaseLocks { .. }
            | StatementKind::ReleaseInner { .. } => return false,
        }
        true
    }

    /// Whether the value of `rv` may contain an owning value read from a place (a fresh object owns nothing else).
    fn stores_owner(&self, rv: &Rvalue) -> bool {
        rv.operands().into_iter().filter_map(Operand::place).any(|p| self.owns(p))
    }

    /// Whether the place is reached by owners only from a local of the body or from a link in one of the holders
    /// `outside`.
    fn stored_outside(&self, p: &Place, outside: &BTreeSet<Local>) -> bool {
        self.owned_by_local(p) || self.via_holder(p).is_some_and(|h| outside.contains(&h))
    }

    /// Whether the place is reached by owners and growable arrays only from a local of the body.
    pub(super) fn owned_by_local(&self, p: &Place) -> bool {
        let crossings = self.rel.crossings(&self.body.locals, p);
        let by_owner = |c: &Crossing| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_));
        p.global.is_none() && crossings.iter().all(|(_, c)| by_owner(c))
    }

    /// Whether a link is taken of a local that may contain links: user code may change them, or store through them.
    fn lends_links(&self) -> bool {
        self.addressed().iter().any(|l| self.rel.carries_links(self.body.local(*l).ty))
    }

    /// Removes the holders whose link the write of `p` may change: the local it names, or the ones a link was taken of
    /// if it goes through a link (or into a global).
    fn written(&self, p: &Place, out: &mut Outside) {
        if p.global.is_none() && self.rel.first_crossing(&self.body.locals, p).1 == Crossing::None {
            out.holders.remove(&p.local);
        } else {
            out.holders.retain(|x| !self.addressed().contains(x));
        }
    }
}

/// Whether the operation may wait for other threads, which may change shared storage until it returns. (Every kind is
/// listed: a new one has to be decided here.)
fn waits_for_lock(op: &RtOpKind) -> bool {
    match op {
        RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => true,
        RtOpKind::Retain { .. }
        | RtOpKind::Release { .. }
        | RtOpKind::Replace { .. }
        | RtOpKind::Expose { .. }
        | RtOpKind::CheckUnlinked { .. }
        | RtOpKind::CheckIsolated { .. }
        | RtOpKind::CheckBufferUnlinked { .. }
        | RtOpKind::CheckNotFrozen { .. }
        | RtOpKind::EnterView { .. }
        | RtOpKind::ExitView { .. }
        | RtOpKind::CheckAccess { .. }
        | RtOpKind::SetParent { .. }
        | RtOpKind::CheckNotAncestor { .. }
        | RtOpKind::CheckBounds { .. }
        | RtOpKind::CheckNoLocksHeld
        | RtOpKind::CheckLockOrder { .. }
        | RtOpKind::CheckOpenedRoot { .. }
        | RtOpKind::CheckOpenedElement { .. }
        | RtOpKind::CheckDistinctLocks { .. }
        | RtOpKind::FailAssumption { .. }
        | RtOpKind::FailPrecondition { .. }
        | RtOpKind::FailUnreachable { .. }
        | RtOpKind::CheckMeasure { .. } => false,
    }
}
