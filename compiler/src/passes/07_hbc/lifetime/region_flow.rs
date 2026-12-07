//! The events of the region analysis (`regions`), generated from the states of the link-flow analysis: where values
//! that own heap storage move between regions, where regions are opened, which regions the checks that read link
//! counts of heap storage inspect, and the arguments of calls.

use std::collections::BTreeSet;

use super::link_flow::{Event, LinkFlow, Pts, Reach, RegionCheck, RegionPoint, Root};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Callee, InstrId, Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::passes::hbc::summaries::destroyed_places;

type Sink<'e> = &'e mut dyn FnMut(Event);

impl LinkFlow<'_> {
    /// Whether a value stored in the place may own heap storage (unknown types do).
    pub(super) fn owns(&self, p: &Place) -> bool {
        self.rel.place_ty(&self.body.locals, p).is_none_or(|t| self.rel.has_owners(t))
    }

    /// The regions an owning value read by the operand comes from (nothing for constants and plain data).
    fn owner_source(&self, s: &Pts, o: &Operand) -> Reach {
        match o.place() {
            Some(p) if self.owns(p) => self.place_reach(s, p),
            _ => Reach::default(),
        }
    }

    /// The regions a callee can reach through an argument: those of the targets of a link, or the region an owning
    /// value is moved out of.
    fn arg_reach(&self, s: &Pts, o: &Operand) -> Reach {
        let Some(p) = o.place() else { return Reach::default() };
        if let Some(h) = self.held_link(p) {
            return Reach::of_targets(&s.get(&h).cloned().unwrap_or_default());
        }
        if self.owns(p) { self.place_reach(s, p) } else { Reach::default() }
    }

    /// A value with the given sources is stored into `dest`.
    fn owners_into(&self, s: &Pts, dest: &Place, from: Reach, ev: Sink) {
        let into = self.place_reach(s, dest).roots;
        if !into.is_empty() && (!from.roots.is_empty() || from.foreign) {
            let labelled = Some(self.heap_holders(s).into_iter().map(|(_, root)| root).collect());
            ev(Event::Owners { into, from, labelled });
        }
    }

    /// The region events of a statement, in the state before it: moves of owning values, and the user destructors
    /// run by destructions (implicit calls that are given the destroyed value).
    pub(super) fn region_statement(&self, s: &Pts, st: &StatementKind, ev: Sink) {
        if let StatementKind::Assign(dest, rv) = st
            && self.owns(dest)
        {
            // the rvalues whose value contains the values of their operands
            let wraps = matches!(rv, Rvalue::New(_) | Rvalue::Repeat(..) | Rvalue::Aggregate(..));
            let carries = wraps || matches!(rv, Rvalue::Use(_) | Rvalue::Some(_) | Rvalue::Cast(..));
            let mut from = Reach::default();
            for o in rv.operands().into_iter().filter(|_| carries) {
                from.extend(&self.owner_source(s, o));
            }
            self.owners_into(s, dest, from, ev);
        }
        if let Some((places, _)) = destroyed_places(st) {
            for p in places {
                let opens = match self.rel.place_ty(&self.body.locals, p) {
                    Some(t) => !self.rel.destructors(t).is_empty(),
                    None => true,
                };
                let roots = self.place_reach(s, p).roots;
                if opens && !roots.is_empty() {
                    ev(Event::Opens(roots));
                }
            }
        }
    }

    /// The region checks of the statement at `point`, in the state after it (the holders of a destruction group are
    /// released before its check).
    pub(super) fn region_checks(&self, s: &Pts, point: &RegionPoint, ev: Sink) {
        // the check of a member reads the count of the root containing it as well: a member reached through a link
        // lies in the root the link itself points into
        let member = |p: &Place| if self.in_own_region(p) { self.place_reach(s, p) } else { Reach::foreign() };
        let k = point.at.1;
        match &point.block.statements[k].kind {
            StatementKind::DestroyGroup { places, check: Some(id), .. } => {
                // the holder the value was moved out through by the statement before
                let previous = k.checked_sub(1).map(|j| &point.block.statements[j].kind);
                let through = previous.and_then(|st| self.moved_out_through(st, places));
                let (places, holders) = (places.iter().map(member).collect(), self.heap_holders(s));
                ev(Event::RegionCheck(RegionCheck { check: *id, places, holders, through, after_effects: true }));
            }
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::CheckUnlinked { place } => self.region_check(s, op.id, member(place), None, ev),
                RtOpKind::CheckBufferUnlinked { buffer } => self.relocation_check(s, op.id, buffer, ev),
                _ => {}
            },
            StatementKind::StorageDead(l) if !self.holder(*l) => {
                let root = Root::Local(*l);
                let labelled = s.values().flatten().any(|t| t.root() == Some(root));
                if !labelled {
                    ev(Event::Fresh(root));
                }
            }
            _ => {}
        }
    }

    /// The holder `h` if `previous` moved the value of the only member of a destruction group out of a place reached
    /// through `h` (the old value of an overwritten place, `t = move (*h).f; destroy t`). The link in `h` points
    /// into the root containing that place or into one that owns it, so not into storage the moved value owns
    /// (ownership is acyclic): `h` cannot make the check of the value fail.
    fn moved_out_through(&self, previous: &StatementKind, places: &[Place]) -> Option<Local> {
        let [member] = places else { return None };
        match previous {
            StatementKind::Assign(dest, Rvalue::Use(Operand::Move(source)))
                if dest == member && member.whole_local().is_some() =>
            {
                self.via_holder(source)
            }
            _ => None,
        }
    }

    /// The check of the element buffer of the growable array at `buffer`. The holder the array is reached through
    /// points at the array's handle, which never lies in the array's own element buffer (ownership is acyclic).
    fn relocation_check(&self, s: &Pts, check: InstrId, buffer: &Place, ev: Sink) {
        self.region_check(s, check, self.place_reach(s, buffer), self.via_holder(buffer), ev)
    }

    /// A check of one place that runs before the other effects of its statement or call.
    fn region_check(&self, s: &Pts, check: InstrId, place: Reach, through: Option<Local>, ev: Sink) {
        let (places, holders) = (vec![place], self.heap_holders(s));
        ev(Event::RegionCheck(RegionCheck { check, places, holders, through, after_effects: false }));
    }

    /// The region events of the terminator at `point`, in the state before it.
    pub(super) fn region_terminator(&self, s: &Pts, point: &RegionPoint, ev: Sink) {
        let TerminatorKind::Call { callee, args, destination, .. } = &point.block.terminator.kind else { return };
        let dest = if self.owns(destination) { self.place_reach(s, destination).roots } else { BTreeSet::new() };
        match callee {
            Callee::Fn(_) | Callee::Indirect(_) => self.call(s, args, dest, ev),
            // a context start opens what it is given through the escapes of the link flow
            Callee::Spawn(_) => {}
            Callee::Intrinsic { kind, site } => self.intrinsic_events(s, *kind, *site, point, ev),
        }
    }

    /// A call of a function: the analysis does not know what the callee does with the regions it can reach through
    /// its arguments and its result, so they are opened.
    fn call(&self, s: &Pts, args: &[Operand], dest: BTreeSet<Root>, ev: Sink) {
        let mut roots = dest;
        for a in args {
            roots.extend(self.arg_reach(s, a).roots);
        }
        if !roots.is_empty() {
            ev(Event::Opens(roots));
        }
    }

    /// The region events of an intrinsic: its relocation check, and the owning values it moves.
    fn intrinsic_events(&self, s: &Pts, kind: Intrinsic, site: Option<InstrId>, point: &RegionPoint, ev: Sink) {
        let TerminatorKind::Call { args, destination, .. } = &point.block.terminator.kind else { return };
        let place = |i: usize| args.get(i).and_then(Operand::place);
        let source = |i: usize| args.get(i).map(|a| self.owner_source(s, a)).unwrap_or_default();
        // the place a link argument points at
        let target = |i: usize| place(i).map(|p| p.project(Projection::Deref));
        match kind {
            Intrinsic::Push | Intrinsic::Pop => {
                let Some(buffer) = place(0) else { return };
                if let Some(check) = site {
                    self.relocation_check(s, check, buffer, ev);
                }
                if kind == Intrinsic::Push {
                    self.owners_into(s, buffer, source(1), ev);
                } else if self.owns(destination) {
                    self.owners_into(s, destination, self.place_reach(s, buffer), ev);
                }
            }
            Intrinsic::Replace => {
                let Some(t) = target(0).filter(|t| self.owns(t)) else { return };
                self.owners_into(s, destination, self.place_reach(s, &t), ev);
                self.owners_into(s, &t, source(1), ev);
            }
            Intrinsic::Swap => {
                let (Some(a), Some(b)) = (target(0), target(1)) else { return };
                if self.owns(&a) {
                    self.owners_into(s, &a, self.place_reach(s, &b), ev);
                    self.owners_into(s, &b, self.place_reach(s, &a), ev);
                }
            }
            // the value of a context was produced by another thread
            Intrinsic::Join | Intrinsic::Cancel => {
                let dest = self.place_reach(s, destination).roots;
                if self.owns(destination) && !dest.is_empty() {
                    ev(Event::Opens(dest));
                }
            }
            // memory predicates are lowered to tests, never called
            Intrinsic::Println
            | Intrinsic::Print
            | Intrinsic::Len
            | Intrinsic::Cancelled
            | Intrinsic::Unlinked
            | Intrinsic::Owns
            | Intrinsic::Unviewed
            | Intrinsic::Unlocked => {}
        }
    }
}
