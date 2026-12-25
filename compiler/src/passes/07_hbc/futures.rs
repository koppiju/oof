//! How futures move through a body (D149), for the analyses that attach facts to the future of a context start:
//! the views the context holds (`access::views`, `concurrency`) and the links it was given (`lifetime::link_flow`).
//! They follow the future from the start of its context to the join that ends it.
//!
//! The facts are kept per *future holder*: a local whose type holds futures — a future, an optional future, an
//! array or a growable array of them (nested) — and nothing else that could hold links. Statements and calls move
//! the facts ([`Step`]):
//!
//! - moving a whole holder into another one carries them along (`q := p`, `a := [p, q]`, `a.push(p)`); moving an
//!   element out (`x := move a[i]`, `a.pop()`, an optional's payload) copies them, the holder keeps them as well;
//! - `Future::join` / `Future::cancel` of a whole holder, or a call that passes it to a parameter its callee joins
//!   ([`joins_argument`]), ends them: the context has finished when the call returns (what such a callee does
//!   with the value of the join is a matter of its summaries, for the analysis that follows the value);
//! - the end of the storage of a holder that is never linked ends them too. Futures are linear, so a holder whose
//!   storage ends holds none (a growable array of futures is proven empty before it is destroyed, D100), and every
//!   future that left it did so by one of the moves above, which carried the facts along;
//! - any other use of a holder (it is linked, moved into other storage, given to an unknown or non-joining callee or
//!   to a context, returned) loses them: they hold for the rest of the body, as if the future was never joined.
//!
//! *Soundness.* Every future value of the body lies in a holder whose facts include those of its context, from the
//! start until a step ends them; such a step happens only when the context has finished, or when the holder can no
//! longer contain the future. Facts that are lost are kept for good by the analyses.

use super::concurrency::joins_argument;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashSet;

/// What a statement or call does with the facts of the futures in a holder.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// the futures (`keep`: some of them) in the holder `from` move into the holder `to`
    Move { from: Local, to: Local, keep: bool },
    /// the holder no longer holds the futures: their contexts have finished, or its storage has ended
    End(Local),
    /// the futures in the holder go where the analysis does not follow them
    Lost(Local),
}

/// The future holders of a body and the steps of its statements and calls.
pub(crate) struct Futures<'r> {
    rel: &'r TypeRel<'r>,
    /// the types of the locals
    types: Vec<TyId>,
    holders: Vec<bool>,
    /// whether any local is a holder: most bodies have none, and then no statement or call has a step
    any: bool,
    /// holders a link is created to: what is stored in them may move without a step
    linked: FxHashSet<Local>,
}

impl<'r> Futures<'r> {
    pub(crate) fn new(rel: &'r TypeRel<'r>, body: &Body) -> Futures<'r> {
        let holders: Vec<bool> = (0..body.locals.len())
            .map(|l| {
                let ty = body.locals[l].ty;
                l != RETURN_PLACE.0 as usize && holds_futures(rel, ty) && !rel.carries_links(ty)
            })
            .collect();
        let any = holders.contains(&true);
        // (only holders are looked up in it)
        let linked = if any { linked_locals(body) } else { FxHashSet::default() };
        let types = body.locals.iter().map(|l| l.ty).collect();
        Futures { rel, types, holders, any, linked }
    }

    fn ty(&self, l: Local) -> TyId {
        self.types[l.0 as usize]
    }

    /// Whether the body has a future holder.
    pub(crate) fn any(&self) -> bool {
        self.any
    }

    /// Whether the local is a future holder.
    pub(crate) fn holder(&self, l: Local) -> bool {
        self.holders[l.0 as usize]
    }

    /// Whether `p` is a destination of type `u0`, which keeps nothing.
    fn forgets(&self, p: &Place) -> bool {
        p.whole_local().is_some_and(|l| matches!(self.rel.kind(self.ty(l)), TyKind::Unit))
    }

    /// The holder that `p` names as a whole.
    fn whole_holder(&self, p: &Place) -> Option<Local> {
        p.whole_local().filter(|l| self.holder(*l))
    }

    /// The holder a moved operand comes from, and whether it is moved out as a whole.
    fn moved(&self, o: &Operand) -> Option<(Local, bool)> {
        match o {
            Operand::Move(p) if p.global.is_none() && self.holder(p.local) => Some((p.local, p.projection.is_empty())),
            _ => None,
        }
    }

    /// The steps of a statement.
    pub(crate) fn statement(&self, st: &StatementKind) -> Vec<Step> {
        if !self.any {
            return Vec::new();
        }
        match st {
            StatementKind::Assign(dest, rv) => {
                // the value is stored into `dest` as it is, as an element or as a payload
                let carried = matches!(rv, Rvalue::Use(_) | Rvalue::Aggregate(..) | Rvalue::Some(_));
                let to = self.whole_holder(dest).filter(|_| carried);
                let moved = rv.operands().into_iter().filter_map(|o| self.moved(o));
                moved
                    .map(|(from, whole)| match to {
                        Some(to) => Step::Move { from, to, keep: !whole },
                        None => Step::Lost(from),
                    })
                    .collect()
            }
            StatementKind::StorageDead(l) if self.holder(*l) => {
                vec![if self.linked.contains(l) { Step::Lost(*l) } else { Step::End(*l) }]
            }
            _ => Vec::new(),
        }
    }

    /// The steps of a terminator (the start of a context itself is up to the analyses: its facts are new).
    pub(crate) fn terminator(&self, t: &TerminatorKind) -> Vec<Step> {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return Vec::new() };
        if !self.any {
            return Vec::new();
        }
        let mut out = Vec::new();
        if let Callee::Intrinsic { kind: Intrinsic::Pop, .. } = callee
            && let Some(from) = args.first().and_then(|a| a.place()).and_then(|p| self.whole_holder(p))
        {
            match self.whole_holder(destination) {
                Some(to) => out.push(Step::Move { from, to, keep: true }),
                // popping into nothing forgets an element that has been moved out (after a consuming loop)
                None if self.forgets(destination) => {}
                None => out.push(Step::Lost(from)),
            }
        }
        let pushed_onto = match callee {
            Callee::Intrinsic { kind: Intrinsic::Push, .. } => {
                args.first().and_then(|a| a.place()).and_then(|p| self.whole_holder(p))
            }
            _ => None,
        };
        for (i, a) in args.iter().enumerate() {
            let Some((from, whole)) = self.moved(a) else { continue };
            out.push(match pushed_onto {
                Some(to) if i == 1 => Step::Move { from, to, keep: !whole },
                _ if whole && joins_argument(self.rel, callee, i) => Step::End(from),
                _ => Step::Lost(from),
            });
        }
        out
    }
}

/// The locals a link, slice or raw address is taken of.
fn linked_locals(body: &Body) -> FxHashSet<Local> {
    let mut linked = FxHashSet::default();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        if let StatementKind::Assign(_, rv) = &st.kind
            && let Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } | Rvalue::RawAddr { place, .. } = rv
            && place.global.is_none()
        {
            linked.insert(place.local);
        }
    }
    linked
}

/// Whether values of the type hold futures and nothing else that the link analyses track: a future, or an
/// optional, array or growable array of such values.
pub(crate) fn holds_futures(rel: &TypeRel, ty: TyId) -> bool {
    match rel.kind(ty) {
        TyKind::Future(_) => true,
        TyKind::Optional(t) | TyKind::Array { elem: t, .. } | TyKind::Buffer(t) => holds_futures(rel, *t),
        _ => false,
    }
}
