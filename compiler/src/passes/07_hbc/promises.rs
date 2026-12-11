//! How promises move through a body (D149), for the analyses that attach facts to the promise of a context start:
//! the views the context holds (`access::views`, `concurrency`) and the links it was given (`lifetime::link_flow`).
//! They follow the promise from the start of its context to the join that ends it.
//!
//! The facts are kept per *promise holder*: a local whose type holds promises — a promise, an optional promise, an
//! array or a growable array of them (nested) — and nothing else that could hold links. Statements and calls move
//! the facts ([`Step`]):
//!
//! - moving a whole holder into another one carries them along (`q := p`, `a := [p, q]`, `a.push(p)`); moving an
//!   element out (`x := move a[i]`, `a.pop()`, an optional's payload) copies them, the holder keeps them as well;
//! - `Promise::join` / `Promise::cancel` of a whole holder, or a call that passes it to a parameter its callee joins
//!   ([`joins_argument`]), ends them: the context has finished when the call returns;
//! - the end of the storage of a holder that is never linked ends them too. Promises are linear, so a holder whose
//!   storage ends holds none (a growable array of promises is proven empty before it is destroyed, D100), and every
//!   promise that left it did so by one of the moves above, which carried the facts along;
//! - any other use of a holder (it is linked, moved into other storage, given to an unknown or non-joining callee or
//!   to a context, returned) loses them: they hold for the rest of the body, as if the promise was never joined.
//!
//! *Soundness.* Every promise value of the body lies in a holder whose facts include those of its context, from the
//! start until a step ends them; such a step happens only when the context has finished, or when the holder can no
//! longer contain the promise. Facts that are lost are kept for good by the analyses.

use std::collections::HashSet;

use super::concurrency::joins_argument;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};

/// What a statement or call does with the facts of the promises in a holder.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// the promises (`keep`: some of them) in the holder `from` move into the holder `to`
    Move { from: Local, to: Local, keep: bool },
    /// the holder no longer holds the promises: their contexts have finished, or its storage has ended
    End(Local),
    /// the promises in the holder go where the analysis does not follow them
    Lost(Local),
}

/// The promise holders of a body and the steps of its statements and calls.
pub(crate) struct Promises<'r> {
    rel: &'r TypeRel<'r>,
    /// the types of the locals
    types: Vec<TyId>,
    holders: Vec<bool>,
    /// holders a link is created to: what is stored in them may move without a step
    linked: HashSet<Local>,
}

impl<'r> Promises<'r> {
    pub(crate) fn new(rel: &'r TypeRel<'r>, body: &Body) -> Promises<'r> {
        let holders = (0..body.locals.len())
            .map(|l| {
                let ty = body.locals[l].ty;
                l != RETURN_PLACE.0 as usize && holds_promises(rel, ty) && !rel.carries_links(ty)
            })
            .collect();
        let mut linked = HashSet::new();
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Assign(_, rv) = &st.kind
                && let Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } | Rvalue::RawAddr { place, .. } = rv
                && place.global.is_none()
            {
                linked.insert(place.local);
            }
        }
        let types = body.locals.iter().map(|l| l.ty).collect();
        Promises { rel, types, holders, linked }
    }

    fn ty(&self, l: Local) -> TyId {
        self.types[l.0 as usize]
    }

    /// Whether the local is a promise holder.
    pub(crate) fn holder(&self, l: Local) -> bool {
        self.holders[l.0 as usize]
    }

    /// Whether `p` is a destination of type `u0`, which keeps nothing.
    fn forgets(&self, p: &Place) -> bool {
        p.global.is_none() && p.projection.is_empty() && matches!(self.rel.kind(self.ty(p.local)), TyKind::Unit)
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

/// Whether values of the type hold promises and nothing else that the link analyses track: a promise, or an
/// optional, array or growable array of such values.
fn holds_promises(rel: &TypeRel, ty: TyId) -> bool {
    match rel.kind(ty) {
        TyKind::Promise(_) => true,
        TyKind::Optional(t) | TyKind::Array { elem: t, .. } | TyKind::Buffer(t) => holds_promises(rel, *t),
        _ => false,
    }
}
