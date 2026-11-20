//! *Origins* of owners held in locals, for the ownership rule "re-install into the place of origin" (analysis notes
//! §5, rule 4).
//!
//! A local `x` has the origin `p` at a program point if, on every path to the point, the value of `x` was moved out of
//! the heap place `p` and since then the forest has gained no edge:
//!
//! - `p` has the form `(*b).f.g…`: one dereference of the local `b` (a link or an owner), followed only by field,
//!   payload and variant projections, so `p`'s *container* (the object holding `p`) is the target of `b`;
//! - `b` has not been reassigned (it still denotes the same container `C`), and it is not *addressed* (no link to `b`
//!   itself exists through which it could be reassigned; checked by the rule, see `Ownership::classify`);
//! - no value holding owners has been stored into a place outside a local's own storage (no install into any heap
//!   object or through any link), and no function has been called (except the printing intrinsics and `len`),
//!   explicitly or as the user destructor of a destroyed value.
//!
//! *Soundness.* When `x`'s object `X` was moved out of `p`, `C` held the owner of `X`, so by the forest invariant `C`
//! is not in the subtree of `X`. Afterwards, edges of the ownership forest are only removed (moves out of heap objects,
//! destruction), never added: adding one takes an install into a heap object or a frame reached through a link
//! (excluded), or a call (excluded). Removing edges cannot move `C` into the subtree of `X`. Hence when `X` (still the
//! object in `x`: moves between locals carry the origin along, any other assignment to `x` drops it) is installed
//! into a place whose container is the target of `b` — the same `C` — the ownership check cannot fail.

use std::collections::BTreeMap;

use super::super::dataflow::{forward, same_on_all_edges};
use super::super::summaries::runs_destructors;
use super::super::types::{Crossing, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};

/// The origin place of the owners held by each local.
pub(super) type Origins = BTreeMap<Local, Place>;

/// The local whose target contains the place, if the place has the form `(*b).f.g…` (see the module docs).
pub(super) fn container_base(p: &Place) -> Option<Local> {
    let rest = match p.projection.split_first() {
        Some((Projection::Deref, rest)) if p.global.is_none() => rest,
        _ => return None,
    };
    let inside = |x: &Projection| matches!(x, Projection::Field(_) | Projection::Payload | Projection::Downcast(_));
    rest.iter().all(inside).then_some(p.local)
}

/// The origin analysis of one body.
pub(super) struct OriginFlow<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
}

impl OriginFlow<'_> {
    /// The in-state of every block (`None`: not reached).
    pub fn run(&self) -> Vec<Option<Origins>> {
        let join = |acc: &mut Origins, new: &Origins| {
            let before = acc.len();
            acc.retain(|l, p| new.get(l) == Some(p));
            acc.len() != before
        };
        let transfer = |b: usize, s: &Origins| {
            let mut s = s.clone();
            let bb = &self.body.blocks[b];
            for st in &bb.statements {
                self.statement(&mut s, &st.kind);
            }
            self.terminator(&mut s, &bb.terminator.kind);
            same_on_all_edges(self.body, b, Some(s))
        };
        forward(self.body, Origins::new(), &join, &transfer)
    }

    /// The origin of the value of `op` moved into a local: the origin of a local (or of its payload) moved as a whole,
    /// or the heap place it is moved out of.
    fn moved_origin(&self, s: &Origins, op: &Operand) -> Option<Place> {
        let Operand::Move(p) = op else { return None };
        if p.global.is_none() && p.projection.iter().all(|x| matches!(x, Projection::Payload)) {
            return s.get(&p.local).cloned();
        }
        let holds_owners = self.rel.place_ty(&self.body.locals, p).is_some_and(|t| self.rel.has_owners(t));
        (holds_owners && container_base(p).is_some()).then(|| p.clone())
    }

    /// Whether storing the value of an assignment to `dest` may add an edge to the ownership forest.
    fn may_install(&self, dest: &Place) -> bool {
        let leaves_local =
            dest.global.is_some() || self.rel.first_crossing(&self.body.locals, dest).1 != Crossing::None;
        leaves_local && self.rel.place_ty(&self.body.locals, dest).is_none_or(|t| self.rel.has_owners(t))
    }

    /// Forgets the origins held in `l` and those whose container is reached through `l`.
    fn forget_local(s: &mut Origins, l: Local) {
        s.remove(&l);
        s.retain(|_, p| p.local != l);
    }

    pub(super) fn statement(&self, s: &mut Origins, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                if self.may_install(dest) {
                    s.clear();
                    return;
                }
                let Some(d) = dest.whole_local() else { return };
                let origin = match rv {
                    Rvalue::Use(op) | Rvalue::Some(op) => self.moved_origin(s, op),
                    _ => None,
                };
                Self::forget_local(s, d);
                // `d = move (*d).f` changes the container: no origin
                if let Some(p) = origin.filter(|p| p.local != d) {
                    s.insert(d, p);
                }
            }
            StatementKind::StorageDead(l) => Self::forget_local(s, *l),
            // a user destructor is an implicit call: it may install owners
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. }
                if runs_destructors(self.rel, self.body, st) =>
            {
                s.clear();
            }
            StatementKind::Drop(p) => {
                if let Some(l) = p.whole_local() {
                    Self::forget_local(s, l);
                }
            }
            StatementKind::DestroyGroup { places, .. } => {
                for l in places.iter().filter_map(Place::whole_local) {
                    Self::forget_local(s, l);
                }
            }
            _ => {}
        }
    }

    fn terminator(&self, s: &mut Origins, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, destination, .. } = t else { return };
        let harmless = matches!(
            callee,
            Callee::Intrinsic { kind: Intrinsic::Println | Intrinsic::Print | Intrinsic::Len, .. }
        );
        if !harmless || self.may_install(destination) {
            s.clear();
        } else if let Some(d) = destination.whole_local() {
            Self::forget_local(s, d);
        }
    }
}
