//! Derived links (must analysis): pairs of holders `(h, g)` such that the storage root the link in `h` points
//! into is, in the ownership forest, the root the link in `g` points into or one that owns it (transitively).
//!
//! Such a pair arises when `g` is created from a place reached through `h` (`g = &(*h).f`, `g = &mut *(*h).next`:
//! the pattern `if some(g) = &mut x.next`, whose scrutinee is held in a temporary `h`), or when `g` is a copy of
//! `h`. While the pair holds, `h` does not point into storage owned by the target of `g`: a check on storage below
//! the target of `g` cannot fail because of `h`, and a callee given the link in `g` is not disturbed by `h`.
//!
//! **Kills.** A pair ends when one of its holders is assigned, moved out or dies, and all pairs end when the
//! ownership forest may change shape below a root: an owning value is stored into or moved out of a place behind an
//! owner, a growable array or a link, or of a global (assignments, `push`, `pop`, `replace`, `swap`), a destruction
//! runs a user destructor, or a function is called. Storing owning values into locals (`t = new(..)`, aggregates,
//! results) moves whole subtrees and keeps every ancestor relation; a subtree stored in a global is one that every
//! function reaches, whatever it is given.
//!
//! **Calls.** The pairs `(h, g)` survive a call to which a copy of the link in `g` is the only way into the storage
//! around its target (decided by the region analysis, [`Survivor`]: every other argument reaches other classes of
//! regions only, and none finds a link into those of the target in storage): the callee reaches the forest of the
//! target only at the target and below (the pairs are only used for closed regions, see `regions`, so there is no
//! other way in), and no owner of the target or of one of its ancestors lies there, so it can neither detach the
//! target from the root `h` points into nor move that root.
//!
//! **Holders whose address is taken** are in no pair: the link in them may be replaced through the link to the
//! holder, by this function or by any code that was given that link, without an assignment to the holder.
//!
//! The facts are *must* facts: the join of two paths is the intersection.

use std::collections::BTreeSet;

use super::link_flow::{LinkFlow, Location};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Callee, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::summaries::{Returned, runs_destructors};

/// The pairs `(h, g)`: the link in `h` points into the root of the link in `g` or into one that owns it.
type Pairs = BTreeSet<(Local, Local)>;

/// For the call that ends a block: the holder whose link is the callee's only way into the storage around the
/// target of that link (see the module documentation).
pub(crate) type Survivor<'s> = &'s dyn Fn(usize) -> Option<Local>;

/// The derived-link facts of one body.
pub(crate) struct Derived<'f, 'r> {
    flow: &'f LinkFlow<'r>,
    survivor: Survivor<'f>,
    /// the holders whose address is taken
    addressed: BTreeSet<Local>,
    /// the facts at the entry of every block (`None`: not reached)
    ins: Vec<Option<Pairs>>,
}

impl<'f, 'r> Derived<'f, 'r> {
    pub(crate) fn new(flow: &'f LinkFlow<'r>, survivor: Survivor<'f>) -> Derived<'f, 'r> {
        let addressed = super::link_flow::addressed_locals(flow.rel, flow.body);
        let mut out = Derived { flow, survivor, addressed, ins: Vec::new() };
        let join = |acc: &mut Pairs, new: &Pairs| {
            let before = acc.len();
            acc.retain(|p| new.contains(p));
            acc.len() != before
        };
        let transfer = |b: usize, s: &Pairs| {
            let mut s = s.clone();
            let bb = &flow.body.blocks[b];
            bb.statements.iter().for_each(|st| out.statement(&mut s, &st.kind));
            out.terminator(&mut s, b);
            same_on_all_edges(flow.body, b, Some(s))
        };
        out.ins = forward(flow.body, Pairs::new(), &join, &transfer);
        out
    }

    /// The holders whose links point into the root of the link in `g`, or into one that owns it, before the
    /// statement (or terminator) at `at`; `g` itself included.
    pub(crate) fn ancestors(&self, g: Local, at: Location) -> BTreeSet<Local> {
        let mut out: BTreeSet<Local> = [g].into();
        let Some(mut s) = self.ins[at.0].clone() else { return out };
        let bb = &self.flow.body.blocks[at.0];
        bb.statements[..at.1].iter().for_each(|st| self.statement(&mut s, &st.kind));
        out.extend(s.iter().filter(|(_, x)| *x == g).map(|(h, _)| *h));
        out
    }

    /// The holder a link to `place` is derived from: the place is reached through the link in it, and from there
    /// through owners and growable arrays only.
    fn base(&self, place: &Place) -> Option<Local> {
        self.flow.via_holder(place)
    }

    /// Whether the place lies in storage that others than the frame may reach: in a global, or behind an owner, a
    /// growable array or a link.
    fn crosses(&self, place: &Place) -> bool {
        place.global.is_some() || !self.flow.rel.crossings(&self.flow.body.locals, place).is_empty()
    }

    /// `g` now holds a link derived from the link in `h` (`same`: the very same root).
    fn derive(&self, s: &mut Pairs, h: Local, g: Local, same: bool) {
        if h == g || self.addressed.contains(&h) || self.addressed.contains(&g) {
            return;
        }
        let mut new: Pairs = s.iter().filter(|(_, x)| *x == h).map(|(a, _)| (*a, g)).collect();
        new.insert((h, g));
        if same {
            new.extend(s.iter().filter(|(a, _)| *a == h).map(|(_, x)| (g, *x)));
            new.insert((g, h));
        }
        s.extend(new.into_iter().filter(|(a, b)| a != b));
    }

    fn forget(s: &mut Pairs, l: Local) {
        s.retain(|(a, b)| *a != l && *b != l);
    }

    fn statement(&self, s: &mut Pairs, st: &StatementKind) {
        let flow = self.flow;
        match st {
            StatementKind::Assign(dest, rv) => {
                let moves_owner = |p: &Place| flow.owns(p) && self.crosses(p);
                let sources = rv.operands().into_iter().filter_map(Operand::place);
                if flow.owns(dest) && (self.crosses(dest) || sources.clone().any(moves_owner)) {
                    s.clear();
                }
                let holder = dest.whole_local().filter(|d| flow.holder(*d));
                // what the new link in `dest` is derived from, before the old one is forgotten
                let origin = match rv {
                    Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => self.base(place).map(|h| (h, false)),
                    Rvalue::Use(o) | Rvalue::Some(o) => o.place().and_then(|p| flow.held_link(p)).map(|h| (h, true)),
                    _ => None,
                };
                if let Some(g) = holder {
                    let derived: Option<(Local, bool)> = origin.filter(|(h, _)| *h != g);
                    let mut next = s.clone();
                    Self::forget(&mut next, g);
                    if let Some((h, same)) = derived {
                        self.derive(&mut next, h, g, same);
                    }
                    *s = next;
                }
                for p in rv.operands().into_iter().filter_map(|o| match o {
                    Operand::Move(p) => flow.held_link(p),
                    _ => None,
                }) {
                    Self::forget(s, p);
                }
            }
            StatementKind::StorageDead(l) => Self::forget(s, *l),
            StatementKind::DestroyGroup { places, .. } => {
                if runs_destructors(flow.rel, flow.body, st) {
                    s.clear();
                }
                places.iter().filter_map(Place::whole_local).for_each(|l| Self::forget(s, l));
            }
            StatementKind::Drop(_) => s.clear(),
            _ => {}
        }
    }

    fn terminator(&self, s: &mut Pairs, b: usize) {
        let block = &self.flow.body.blocks[b];
        let TerminatorKind::Call { callee, args, destination, .. } = &block.terminator.kind else { return };
        let survivor = (self.survivor)(b);
        // whether the result points at or below the target of the survivor (decided on the facts before the call)
        let descends = match callee {
            Callee::Fn(f) => survivor.filter(|h| self.returns_only_below(s, *f, args, *h)),
            _ => None,
        };
        match callee {
            Callee::Intrinsic { kind, .. } => {
                let passive = matches!(
                    kind,
                    Intrinsic::Println | Intrinsic::Print | Intrinsic::Len | Intrinsic::Cancelled | Intrinsic::Join
                );
                if !passive {
                    s.clear();
                }
            }
            Callee::Fn(_) => s.retain(|(_, g)| Some(*g) == survivor),
            Callee::Indirect(_) | Callee::Spawn(_) => s.clear(),
        }
        for h in args.iter().filter_map(|a| match a {
            Operand::Move(p) => self.flow.held_link(p),
            _ => None,
        }) {
            Self::forget(s, h);
        }
        if let Some(d) = destination.whole_local() {
            Self::forget(s, d);
            // the survivor itself is no argument (a copy of it is): its link and its pairs survive the call
            if let Some(h) = descends.filter(|h| self.flow.holder(d) && *h != d) {
                self.derive(s, h, d, false);
            }
        }
    }

    /// Whether every link `f` may return is derived from the argument that copies the link in `h` by projections
    /// (into the storage root that argument points into or into heap storage it owns), never read from storage
    /// (`Returned::read`), from another argument, or from elsewhere: then the result points at or below the
    /// target of `h` in the ownership forest. `h` is the call's sole access to that forest (the survivor), so the
    /// callee cannot have moved the target of `h` or one of its owners either. `s`: the facts before the call.
    fn returns_only_below(&self, s: &Pairs, f: DefId, args: &[Operand], h: Local) -> bool {
        let sums = self.flow.summaries;
        if sums.returns_foreign(f) != Some(false) || !sums.lodges(f).is_empty() {
            return false;
        }
        let copies_h = |o: &Operand| {
            let x = o.place().and_then(|p| self.flow.held_link(p));
            x.is_some_and(|x| x == h || (s.contains(&(h, x)) && s.contains(&(x, h))))
        };
        let mut found_h = false;
        let all = args.iter().enumerate().all(|(i, a)| {
            let r = sums.returns(f, i);
            if copies_h(a) {
                found_h = true;
                !r.read
            } else {
                r == Returned::default()
            }
        });
        all && found_h
    }
}
