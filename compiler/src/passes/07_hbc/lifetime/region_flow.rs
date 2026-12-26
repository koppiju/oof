//! The events of the region analysis (`regions`), generated from the states of the link-flow analysis: where values
//! that own heap storage move between regions, where regions are opened, which regions the checks that read link
//! counts of heap storage inspect, and the arguments of calls.
//!
//! # Storage stays only if every place it may go to is known
//!
//! A link keeps its label when the storage it points into moves on, so storage that leaves the regions of the
//! function while a holder is labelled with them must be reported (`Event::Leaves`). The rule: a value that owns
//! heap storage *leaves* the places it comes from unless every place it may arrive in is known to lie in a region
//! of the function ([`LinkFlow::may_leave`]); storage found behind a parameter leaves in the same way, and then the
//! callers open the regions they find there. An owning value has three ways to move:
//!
//! - *A statement or an intrinsic* of the body stores it: the places are those a link to the destination may point
//!   to. Every assignment to a place that may own storage counts, whatever its right-hand side.
//! - *A callee* has it, was given it or finds it. Its summary names the slots it may move values between (a slot it
//!   may write into is a link argument or the result), the storage behind links it finds, and whether storage goes
//!   anywhere else (`RegionSummary::departs`). Each place on that list is resolved in the caller; one that is not
//!   known there is a way out for the storage of all the others. The summary is the converged result of the same
//!   rule for the body of the callee, so it covers recursion and callees of callees; a callee without a summary (a
//!   function pointer, a function without a body) opens everything it reaches. A context takes what it is given.
//! - *A destructor* has it: a callee that is given the destroyed value.
//!
//! A callee moves storage and makes links in an order its summary does not tell. So the labels are those of the
//! holders and carriers while it runs and after it returns, with the links it returns and stores.
//!
//! The events of a statement are derived from the state before it, those of a destruction from the state while its
//! destructors run ([`LinkFlow::during_destruction`]): a destructor acts on what the ones before it left. It may move
//! an object through a link that an outer destructor stored in its value just before, into storage that nothing in
//! the value led to when the destruction began.

use std::collections::BTreeSet;

use super::link_flow::{
    ArgReach, CallSite, Event, Install, LinkFlow, Location, Pts, Reach, RegionCheck, RegionPoint, Root, Tgt,
};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{
    Callee, InstrId, Local, Operand, Place, Projection, RtOpKind, Rvalue, Spawn, Statement, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use super::places::Pos;
use super::regions::{RegionSummary, disturbed_before, reaches_across};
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

    /// What the callee can reach through an argument: the regions of the targets of a link, or the region an
    /// owning value is moved out of; and what it finds through the links stored there (also in a plain value that
    /// carries links).
    fn arg_reach(&self, s: &Pts, o: &Operand) -> ArgReach {
        let Some(p) = o.place() else { return ArgReach::default() };
        let found = Reach::of_targets(&self.found_through(s, o));
        if let Some(h) = self.held_link(p) {
            let targets = s.get(&h).cloned().unwrap_or_default();
            let exact = !targets.iter().any(|t| t.in_heap());
            return ArgReach { reach: Reach::of_targets(&targets), exact, link: true, copied_from: None, found };
        }
        if self.owns(p) {
            let exact = self.in_own_region(p);
            return ArgReach { reach: self.place_reach(s, p), exact, link: false, copied_from: None, found };
        }
        ArgReach { found, ..ArgReach::default() }
    }

    /// A value with the given sources is stored into `dest`.
    fn owners_into(&self, s: &Pts, dest: &Place, from: Reach, ev: Sink) {
        if from.roots.is_empty() && !from.foreign {
            return;
        }
        let targets = self.link_root(s, dest);
        let to = Reach::of_targets(&targets);
        if !to.found.is_empty() {
            self.arrives_behind(&from, &to.found, ev);
        }
        self.may_leave(&self.labelled(s), &from, &to, ev);
        let into = to.roots;
        if into.is_empty() {
            if !from.roots.is_empty() {
                ev(Event::OwnersOut(from));
            }
        } else {
            ev(Event::Owners { into, from, labelled: Some(self.labelled(s)) });
        }
    }

    /// The regions that some holder or carrier is labelled with in the state `s`.
    fn labelled(&self, s: &Pts) -> BTreeSet<Root> {
        self.heap_holders(s).into_iter().map(|(_, root)| root).collect()
    }

    /// A value that owns heap storage may move from the places `from` to the places `to`: it leaves the former
    /// unless every one of the latter is known. `labelled`: the regions that the holders and carriers which may link
    /// into the value are labelled with.
    fn may_leave(&self, labelled: &BTreeSet<Root>, from: &Reach, to: &Reach, ev: Sink) {
        let nowhere = to.roots.is_empty() && to.found.is_empty();
        let roots = if to.foreign || nowhere { from.roots.clone() } else { BTreeSet::new() };
        // (what goes from behind one parameter to behind another is the callers' to connect, `arrives_behind`)
        let found = if to.unknown || nowhere { from.found.clone() } else { BTreeSet::new() };
        self.leaves(labelled, &Reach { roots, found, ..Reach::default() }, ev);
    }

    /// A value that owns heap storage may leave the places `from` for storage that is no region of the function:
    /// its regions (`Event::Leaves`), and storage found behind parameters, which the callers open.
    fn leaves(&self, labelled: &BTreeSet<Root>, from: &Reach, ev: Sink) {
        if !from.roots.is_empty() {
            ev(Event::Leaves { from: from.roots.clone(), labelled: labelled.clone() });
        }
        if !from.found.is_empty() {
            ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: from.found.clone() });
        }
    }

    /// A value with the sources `from` may arrive in storage found behind the parameters `behind`: the callers
    /// connect the regions they find there with the regions of the function the value comes from, with one another
    /// if it comes from storage found behind a parameter as well, and open them if it comes from storage that
    /// nobody follows.
    fn arrives_behind(&self, from: &Reach, behind: &BTreeSet<u32>, ev: Sink) {
        if !from.roots.is_empty() {
            ev(Event::Strays { from: from.roots.clone(), opened: false, behind: behind.clone() });
        }
        if !from.found.is_empty() {
            ev(Event::Shuffles(behind.union(&from.found).copied().collect()));
        }
        if from.unknown || (from.foreign && from.found.is_empty()) {
            ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: behind.clone() });
        }
    }

    /// What a callee can reach through the links stored in what argument `arg` gives access to (the links a value
    /// carries, or the links stored in what a link points into), transitively.
    pub(crate) fn found_through(&self, s: &Pts, arg: &Operand) -> BTreeSet<Tgt> {
        // (a callee that joins a future finds what its context yields)
        if let Some(yielded) = self.yielded(s, arg) {
            return self.reachable(s, &yielded);
        }
        let Some(targets) = self.operand_targets(s, arg) else { return BTreeSet::new() };
        let is_link = arg.place().is_some_and(|p| self.held_link(p).is_some());
        let found = if is_link { self.contents(s, &Pos::At(targets)) } else { targets };
        self.reachable(s, &found)
    }

    /// The callee may move owning values between the regions of its slots and storage it reaches through the links
    /// found behind its parameters (`RegionSummary::strays`, `stray_opens`): the regions that storage may lie in
    /// merge with the regions of the slots, or are opened if what arrives there may be linked from anywhere; what
    /// lies behind a parameter of this function is its callers' to follow.
    fn stray_events(&self, s: &Pts, call: &Call, summary: &RegionSummary, ev: Sink) {
        let result = summary.class.len() - 1;
        for (slot, behind) in &summary.strays {
            let Some(arg) = call.args.get(*behind) else { continue };
            let there = Reach::of_targets(&self.found_through(s, arg));
            // the regions of the slot, and whether the callee can move owning values into them
            let (here, writable) = match call.reaches.get(*slot) {
                Some(a) => (a.reach.clone(), a.link),
                None if *slot == result => match &call.arrival.dest {
                    Some(dest) => (dest.clone(), true),
                    None => continue,
                },
                None => continue,
            };
            if !there.found.is_empty() {
                self.arrives_behind(&here, &there.found, ev);
            }
            self.may_leave(&call.arrival.labelled, &here, &there, ev);
            if writable {
                self.may_leave(&call.arrival.labelled, &there, &here, ev);
            }
            if writable && !here.found.is_empty() {
                self.arrives_behind(&there, &here.found, ev);
            }
            if writable && !here.roots.is_empty() {
                ev(Event::Owners { into: here.roots.clone(), from: there.clone(), labelled: None });
            }
            if !there.roots.is_empty() {
                ev(Event::Owners { into: there.roots, from: here, labelled: None });
            }
        }
        // owning values the callee moves between places it finds behind these parameters: the regions found there
        // are one from here on, and what lies behind a parameter of this function is its callers' to connect
        let mut shuffled = Reach::default();
        for arg in summary.shuffles.iter().filter_map(|behind| call.args.get(*behind)) {
            shuffled.extend(&Reach::of_targets(&self.found_through(s, arg)));
        }
        self.may_leave(&call.arrival.labelled, &shuffled, &shuffled, ev);
        if !shuffled.found.is_empty() {
            self.arrives_behind(&shuffled, &shuffled.found, ev);
        }
        if !shuffled.roots.is_empty() {
            ev(Event::Owners { into: shuffled.roots.clone(), from: shuffled, labelled: None });
        }
        for arg in summary.stray_opens.iter().filter_map(|behind| call.args.get(*behind)) {
            let there = Reach::of_targets(&self.found_through(s, arg));
            if !there.found.is_empty() {
                ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: there.found });
            }
            if !there.roots.is_empty() {
                ev(Event::Opens(there.roots));
            }
        }
    }

    /// The region events of a statement, in the state `s` before it: moves of owning values, and the user destructors
    /// run by destructions ([`Self::region_destruction`]).
    pub(super) fn region_statement(&self, s: &Pts, st: &StatementKind, ev: Sink) {
        if let StatementKind::Assign(dest, rv) = st
            && self.owns(dest)
        {
            // (a value that owns storage has it from the operands that do; an owner made from a raw pointer comes from
            // anywhere)
            let made_from_raw = matches!(rv, Rvalue::Cast(o, _) if self.reads_raw(o));
            let mut from = if made_from_raw { Reach::foreign() } else { Reach::default() };
            for o in rv.operands() {
                from.extend(&self.owner_source(s, o));
            }
            self.owners_into(s, dest, from, ev);
        }
        if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = st
            && let Some(binding) = dest.whole_local()
            && self.body.sync_bindings.get(&binding) == Some(place)
        {
            ev(Event::LockTarget(self.place_reach(s, place).roots));
        }
        if let StatementKind::Rt(op) = st
            && let RtOpKind::EnterView { place, .. } | RtOpKind::CheckAccess { place, .. } = &op.kind
        {
            ev(Event::ViewPlace { op: op.id, targets: self.link_root(s, place) });
        }
        if destroyed_places(st).is_some() {
            self.region_destruction(&self.during_destruction(s, st), st, ev);
        }
    }

    /// The region events of the destruction `st`: its destructors are implicit calls that are given the destroyed
    /// value ([`Self::destructor_sites`]). `s` is the state while they run ([`Self::during_destruction`]).
    fn region_destruction(&self, s: &Pts, st: &StatementKind, ev: Sink) {
        let places = destroyed_places(st).map_or(&[][..], |(places, _)| places);
        let destructors: Vec<Option<BTreeSet<DefId>>> =
            places.iter().map(|p| self.rel.place_ty(&self.body.locals, p).map(|t| self.rel.destructors(t))).collect();
        let across = destructors.iter().any(|ds| ds.as_ref().is_none_or(|ds| reaches_across(self.rel, ds)));
        for (p, destructors) in places.iter().zip(destructors) {
            self.destructor_sites(s, p, destructors.as_ref(), across, ev);
            let opens = destructors.as_ref().is_none_or(|ds| ds.iter().any(|d| self.opens_parameter(*d, 0)));
            let reach = self.place_reach(s, p);
            if opens && !reach.roots.is_empty() {
                ev(Event::Opens(reach.roots.clone()));
            }
            if opens && !reach.found.is_empty() {
                ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: reach.found.clone() });
            }
            // a destructor that moves owning values through the links stored in the value, or out of it
            let moves = |d: &DefId| self.summaries.region(*d).is_none_or(|r| !r.keeps_found_storage());
            let departs = |d: &DefId| self.summaries.region(*d).is_none_or(|r| r.departs.first() != Some(&false));
            let any = |what: &dyn Fn(&DefId) -> bool| destructors.as_ref().is_none_or(|ds| ds.iter().any(what));
            if any(&moves) {
                self.opens_found(s, &Operand::Move(p.clone()), ev);
            }
            if any(&moves) || any(&departs) {
                self.leaves(&self.labelled(s), &reach, ev);
            }
        }
    }

    /// The destruction of the value at `p` is a call site of every `@implicit` destructor it may run
    /// (`destructors`; `None`: the type is not known, so any of them, given foreign storage). Each is given the
    /// destroyed value or a part of it, which lies in the regions of the value: the argument is the value moved out
    /// of `p`. The holders are those while the destructors run, so the links stored in the destroyed value count too.
    ///
    /// The destructors of one destruction run one after the other, each on what the ones before left: the receiver
    /// of a destructor is a copy of the value, whose parts are destroyed after it returns. A destructor that ran
    /// before on storage containing the part ([`disturbed_before`]) may have stored a link into it, which no holder
    /// accounts for; such a destructor is given foreign storage. So is every destructor of the statement if one of
    /// them may reach storage outside the value it is given (`across`, [`reaches_across`]): through a link in its
    /// receiver it may link into a value the statement destroys after it (a later field, another member of the
    /// group, another element).
    fn destructor_sites(&self, s: &Pts, p: &Place, destructors: Option<&BTreeSet<DefId>>, across: bool, ev: Sink) {
        let foreign = ArgReach { reach: Reach::foreign(), ..ArgReach::default() };
        let (callees, arg) = match destructors {
            Some(ds) if ds.is_empty() => return,
            Some(ds) => (ds.clone(), self.arg_reach(s, &Operand::Move(p.clone()))),
            None => (self.rel.implicit_destructors(), foreign.clone()),
        };
        let holders = self.heap_holders(s);
        for callee in &callees {
            let disturbed = across || disturbed_before(self.rel, self.summaries, *callee, &callees);
            let arg = if disturbed { foreign.clone() } else { arg.clone() };
            ev(Event::DestructorSite(CallSite { callee: *callee, args: vec![arg], holders: holders.clone() }));
        }
    }

    /// Code whose moves are not followed is given `arg`: the regions it reaches through the links stored in what
    /// the argument gives access to are opened, here and (behind the parameters of this function) for the callers.
    fn opens_found(&self, s: &Pts, arg: &Operand, ev: Sink) {
        let there = Reach::of_targets(&self.found_through(s, arg));
        if !there.found.is_empty() {
            ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: there.found });
        }
        if !there.roots.is_empty() {
            ev(Event::Opens(there.roots));
        }
    }

    /// Whether the function `f` may open the region of its parameter `i` (unknown functions do).
    fn opens_parameter(&self, f: DefId, i: usize) -> bool {
        self.summaries.region(f).is_none_or(|r| r.open.get(i).copied().unwrap_or(true))
    }

    /// The region checks of the statement at `point`, in the state after it (the holders of a destruction group are
    /// released before its check).
    pub(super) fn region_checks(&self, s: &Pts, point: &RegionPoint, ev: Sink) {
        // the check of a member reads the count of the root containing it as well: a member reached through a link
        // lies in the root the link itself points into
        let member = |p: &Place| if self.in_own_region(p) { self.place_reach(s, p) } else { Reach::foreign() };
        let (b, k) = point.at;
        match &point.block.statements[k].kind {
            StatementKind::DestroyGroup { places, check: Some(id), .. } => {
                let through = self.moved_out_through(&point.block.statements[..k], places).map(|(h, j)| (h, (b, j)));
                let (places, holders) = (places.iter().map(member).collect(), self.heap_holders(s));
                ev(Event::RegionCheck(RegionCheck { check: *id, places, holders, through, after_effects: true }));
            }
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::CheckUnlinked { place } => self.region_check(s, op.id, member(place), None, ev),
                // only what the value owns is inspected: a place behind a link lies in the regions of its targets
                RtOpKind::CheckIsolated { place } => self.region_check(s, op.id, self.place_reach(s, place), None, ev),
                RtOpKind::CheckBufferUnlinked { buffer } => self.relocation_check(s, op.id, buffer, point, ev),
                RtOpKind::CheckNotAncestor { owner, destination } => {
                    let (from, into) = (self.place_reach(s, owner), self.place_reach(s, destination));
                    let source = owner.global.is_none().then_some(owner.local);
                    ev(Event::Install(Install { check: op.id, from, into, source }));
                }
                _ => {}
            },
            StatementKind::StorageDead(l) if !self.holder(*l) => {
                let root = Root::Local(*l);
                if self.lock_values.contains(l) {
                    let labelled = self.heap_holders(s).into_iter().map(|(_, root)| root).collect();
                    ev(Event::LockEnd { value: *l, labelled });
                }
                let labelled = self.links_into(s, root);
                if !labelled {
                    ev(Event::Fresh(root));
                }
            }
            _ => {}
        }
    }

    /// The holder `h` if the value of the only member of a destruction group was moved out of a place reached through
    /// `h` by owners only (the old value of an overwritten place, `t = move (*h).f; destroy t`), with the index of that
    /// move in `before`, the statements of the block before the destruction. The link in `h` points into the root
    /// containing that place or into one that owns it, so not into storage the moved value owns (ownership is acyclic):
    /// `h` cannot make the check of the value fail. An overwrite whose old value has a destructor stores the new values
    /// between the move and the destruction (`t = move (*h).f; (*h).f = v; destroy t`, book: `ownership/lifecycle.md`,
    /// "Overwriting"): only the checks, writes and runtime operations of one assignment, no calls. None of them may
    /// change `h`: neither a write to `h` itself (not through its link), nor a write through a link if a link to `h`
    /// itself is taken anywhere in the body (it may lead to `h`).
    fn moved_out_through(&self, before: &[Statement], places: &[Place]) -> Option<(Local, usize)> {
        let [member] = places else { return None };
        member.whole_local()?;
        let j = before.iter().rposition(|st| matches!(&st.kind, StatementKind::Assign(dest, _) if dest == member))?;
        let StatementKind::Assign(_, Rvalue::Use(Operand::Move(source))) = &before[j].kind else { return None };
        let h = self.via_holder(source)?;
        let aliased = self.address_taken(h);
        let rebinds = |st: &Statement| match &st.kind {
            StatementKind::Assign(dest, _) => {
                let direct = dest.local == h && dest.global.is_none() && dest.projection.first() != Some(&Projection::Deref);
                direct || (aliased && dest.projection.contains(&Projection::Deref))
            }
            StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => *l == h,
            _ => false,
        };
        (!before[j + 1..].iter().any(rebinds)).then_some((h, j))
    }

    /// Whether the body takes a link, slice or raw address of the local `l` itself (not of what `l` links to).
    fn address_taken(&self, l: Local) -> bool {
        let of_l = |p: &Place| p.local == l && p.global.is_none() && p.projection.first() != Some(&Projection::Deref);
        self.body.blocks.iter().flat_map(|b| &b.statements).any(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. })
            | StatementKind::Assign(_, Rvalue::SliceOf { place, .. }) => of_l(place),
            _ => false,
        })
    }

    /// The check of the element buffer of the growable array at `buffer`. The holder the array is reached through (by
    /// owners only, [`LinkFlow::via_holder`]) points at the array's handle or at storage owning it, which never lies
    /// in the array's own element buffer (ownership is acyclic).
    fn relocation_check(&self, s: &Pts, check: InstrId, buffer: &Place, point: &RegionPoint, ev: Sink) {
        let through = self.via_holder(buffer).map(|h| (h, point.at));
        self.region_check(s, check, self.place_reach(s, buffer), through, ev)
    }

    /// A check of one place that runs before the other effects of its statement or call.
    fn region_check(&self, s: &Pts, check: InstrId, place: Reach, through: Option<(Local, Location)>, ev: Sink) {
        let (places, holders) = (vec![place], self.heap_holders(s));
        ev(Event::RegionCheck(RegionCheck { check, places, holders, through, after_effects: false }));
    }

    /// The holder the link in the argument `arg` of the call ending block `b` was copied from, if that holder still
    /// contains it at the call: `t = copy h; ..; f(move t)` with no assignment to `h` in between. The copy may lie in
    /// an earlier block of a straight path to the call (each block on it the only predecessor of the next), as
    /// where the other arguments are computed by calls (`h.add(Item(x).named(y))`).
    ///
    /// A reborrow of the holder's whole target (`t = &mut *h`, how a `mut` link is passed on) is such a copy too: it
    /// is a link to the very place the holder's link points at. A holder (or temporary) a link is taken of is none: it
    /// may be changed through that link (`*pp = ..`) without an assignment to it, and then points elsewhere than the
    /// argument.
    pub(super) fn copied_from(&self, b: usize, arg: &Operand) -> Option<Local> {
        let temp = arg.place()?.whole_local().filter(|t| !self.addressed().contains(t))?;
        let assigns = |st: &StatementKind, l: Local| matches!(st, StatementKind::Assign(d, _) if d.local == l && d.global.is_none());
        let blocks = &self.body.blocks;
        // the blocks of the path back to the assignment of `temp`, the call's block first
        let mut path = vec![b];
        let k = loop {
            let at = *path.last().expect("the path starts with the call's block");
            if let Some(k) = blocks[at].statements.iter().rposition(|st| assigns(&st.kind, temp)) {
                break k;
            }
            let &[p] = self.predecessors()[at].as_slice() else { return None };
            if !matches!(blocks[p].terminator.kind, TerminatorKind::Call { .. } | TerminatorKind::Goto(_)) {
                return None;
            }
            if path.contains(&p) || destination_is(&blocks[p].terminator.kind, temp) {
                return None;
            }
            path.push(p);
        };
        let first = *path.last().expect("the path is not empty");
        let source = match &blocks[first].statements[k].kind {
            StatementKind::Assign(_, Rvalue::Use(Operand::Copy(source))) => source.clone(),
            StatementKind::Assign(_, Rvalue::Link { place, .. })
                if place.global.is_none() && place.projection == [Projection::Deref] =>
            {
                Place::local(place.local)
            }
            _ => return None,
        };
        let holder = self.held_link(&source).filter(|h| !self.addressed().contains(h))?;
        let later = path.iter().map(|&q| (q, if q == first { k + 1 } else { 0 }));
        let unchanged = later.into_iter().all(|(q, from)| {
            let kept = blocks[q].statements[from..].iter().all(|st| !assigns(&st.kind, holder));
            kept && (q == b || !destination_is(&blocks[q].terminator.kind, holder))
        });
        unchanged.then_some(holder)
    }

    /// The region events of the terminator at `point`, in the state `s` before it; `after`: the state with all its
    /// effects.
    pub(super) fn region_terminator(&self, s: &Pts, after: &Pts, point: &RegionPoint, ev: Sink) {
        let TerminatorKind::Call { callee, args, destination, .. } = &point.block.terminator.kind else { return };
        // during the call the holders moved into it belong to the callee; the links in a carrier moved into it
        // still exist, and the callee does not track where they point
        let mut during = s.clone();
        for a in args {
            if let Operand::Move(p) = a
                && let Some(h) = p.whole_local().filter(|h| self.holder(*h))
            {
                during.remove(&h);
            }
        }
        // (a result without heap storage arrives in no region)
        let dest = self.owns(destination).then(|| self.place_reach(s, destination));
        let labelled = self.labelled(&during).into_iter().chain(self.labelled(after)).collect();
        let arrival = Arrival { dest, labelled };
        if !matches!(callee, Callee::Intrinsic { .. }) {
            // owning values moved into the callee leave the regions of the function
            for a in args.iter().filter(|a| matches!(a, Operand::Move(_))) {
                let from = self.owner_source(s, a);
                if !from.roots.is_empty() {
                    ev(Event::OwnersOut(from));
                }
            }
        }
        match callee {
            Callee::Fn(f) => self.call_events(s, &during, point, *f, &arrival, ev),
            Callee::Indirect(_) => self.unknown_call(s, args, &arrival, ev),
            Callee::Spawn(sp) => {
                // what is moved into a context lives on in another thread
                for a in args.iter().filter(|a| matches!(a, Operand::Move(_))) {
                    self.leaves(&arrival.labelled, &self.owner_source(s, a), ev);
                }
                self.spawn_checks(s, sp, args, point.at, ev)
            }
            Callee::Intrinsic { kind, site } => self.intrinsic_events(s, *kind, *site, point, ev),
        }
    }

    /// A call of a function: by its region summary, the regions of the arguments (and of the result) that the
    /// callee may connect merge, and the ones it may open are opened.
    fn call_events(&self, s: &Pts, during: &Pts, point: &RegionPoint, f: DefId, arrival: &Arrival, ev: Sink) {
        let TerminatorKind::Call { args, .. } = &point.block.terminator.kind else { return };
        let Some(summary) = self.summaries.region(f) else { return self.unknown_call(s, args, arrival, ev) };
        // the callee's effects are resolved in the state with the links it may park (`parked`)
        let with_parked = self.parked_state(s, f, args);
        let (before, s) = (s, with_parked.as_ref().unwrap_or(s));
        let mut reaches: Vec<ArgReach> = args.iter().map(|a| self.arg_reach(s, a)).collect();
        for (reach, arg) in reaches.iter_mut().zip(args).filter(|(r, _)| r.link) {
            reach.copied_from = self.copied_from(point.at.0, arg);
        }
        let result = summary.class.len() - 1;
        let mut classes: Vec<usize> = summary.class.clone();
        classes.sort();
        classes.dedup();
        for c in classes {
            let members = || (0..summary.class.len()).filter(|i| summary.class[*i] == c);
            // the storage the callee can write into: what its link parameters point into, and its result
            let mut into = BTreeSet::new();
            let opens = members().any(|i| summary.open[i]);
            let mut from = Reach { foreign: opens, unknown: opens, ..Reach::default() };
            for i in members() {
                if i == result {
                    into.extend(arrival.regions());
                } else if let Some(a) = reaches.get(i) {
                    from.extend(&a.reach);
                    if a.link {
                        into.extend(a.reach.roots.iter().copied());
                    }
                }
            }
            // a slot the callee connects with no other slot and does not open keeps its owning values where they
            // are: an argument that may lie in one of several regions (or in foreign storage) lies in one of them
            // when the call runs, and the callee moves owning values only inside that one
            if !into.is_empty() && (members().count() > 1 || opens) {
                ev(Event::Owners { into, from: from.clone(), labelled: None });
            }
            // the callee may also move the owning values of the class into storage that a link argument found
            // behind a parameter of this function points into
            for i in members().filter(|i| reaches.get(*i).is_some_and(|a| a.link && !a.reach.found.is_empty())) {
                let mut others = Reach { foreign: opens, unknown: opens, ..Reach::default() };
                for a in members().filter(|j| *j != i).filter_map(|j| reaches.get(j)) {
                    others.extend(&a.reach);
                }
                if members().any(|j| j == result) {
                    others.roots.extend(arrival.regions());
                }
                if members().count() > 1 || opens {
                    self.arrives_behind(&others, &reaches[i].reach.found, ev);
                }
            }
            // a member the callee can write into may be a place the caller does not know: the storage of the others
            // may be there now
            let written = |i: usize| match reaches.get(i) {
                Some(a) => a.link.then_some(&a.reach),
                None => arrival.dest.as_ref(),
            };
            for (i, to) in members().filter_map(|i| Some((i, written(i)?))) {
                for from in members().filter(|j| *j != i).filter_map(|j| reaches.get(j)) {
                    self.may_leave(&arrival.labelled, &from.reach, to, ev);
                }
            }
        }
        // links the callee may create into heap storage of the regions it is given links into
        let linked: BTreeSet<Root> = reaches
            .iter()
            .enumerate()
            .filter(|(i, a)| a.link && summary.links.get(*i).copied().unwrap_or(true))
            .flat_map(|(_, a)| a.reach.roots.iter().copied())
            .collect();
        if !linked.is_empty() {
            ev(Event::HeapLink(linked));
        }
        // storage the callee may move out of what it is given, into storage that is no region of its own or of
        // this function (`RegionSummary::departs`)
        for (a, _) in reaches.iter().zip(&summary.departs).filter(|(_, departs)| **departs) {
            self.leaves(&arrival.labelled, &a.reach, ev);
        }
        self.stray_events(s, &Call { args, reaches: &reaches, arrival }, summary, ev);
        // what the callee finds only through links it parked may be what it acts on, or not: no check on those
        // regions is proven from here on (`parked`)
        if with_parked.is_some() {
            let parked = self.parked_regions(before, args, &reaches, |j| self.reads_found(f, j, summary));
            if !parked.found.is_empty() {
                ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: parked.found });
            }
            if !parked.roots.is_empty() {
                ev(Event::Opens(parked.roots));
            }
            // the parameter facts are judged by what the callee finds when it starts (`parked`, "Parameter facts")
            for (reach, arg) in reaches.iter_mut().zip(args) {
                reach.found = Reach::of_targets(&self.found_through(before, arg));
            }
        }
        ev(Event::CallSite(CallSite { callee: f, args: reaches, holders: self.heap_holders(during) }));
    }

    /// A call whose effects are not known: everything the callee can reach is opened.
    fn unknown_call(&self, s: &Pts, args: &[Operand], arrival: &Arrival, ev: Sink) {
        let Reach { mut roots, mut found, .. } = arrival.dest.clone().unwrap_or_default();
        for a in args {
            let reach = self.arg_reach(s, a).reach;
            roots.extend(reach.roots);
            found.extend(reach.found);
            self.opens_found(s, a, ev);
        }
        if !found.is_empty() {
            ev(Event::Strays { from: BTreeSet::new(), opened: true, behind: found });
        }
        if !roots.is_empty() {
            ev(Event::HeapLink(roots.clone()));
            ev(Event::Opens(roots));
        }
    }

    /// The isolation checks of a context start: of the value moved into the context, or of the storage it uses by
    /// link. The links given to the context by its other arguments exist when the check runs; the link the checked
    /// storage is used by points at that storage, not into what it owns.
    fn spawn_checks(&self, s: &Pts, spawn: &Spawn, args: &[Operand], at: Location, ev: Sink) {
        for (a, op) in spawn.args.iter().zip(args) {
            if let Some(view) = a.view {
                let targets = self.operand_targets(s, op).unwrap_or_else(|| [Tgt::Other].into());
                ev(Event::ViewPlace { op: view, targets });
            }
            let (Some(check), Some(p)) = (a.isolation, op.place()) else { continue };
            let by_link = matches!(a.mode, CaptureMode::Read | CaptureMode::Write);
            match self.held_link(p).filter(|_| by_link) {
                Some(h) => {
                    let reach = Reach::of_targets(&s.get(&h).cloned().unwrap_or_default());
                    self.region_check(s, check, reach, Some((h, at)), ev)
                }
                None => self.region_check(s, check, self.place_reach(s, p), None, ev),
            }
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
            // growing relocates the element storage like `push`, but moves no value
            Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve => {
                let Some(buffer) = place(0) else { return };
                if let Some(check) = site {
                    self.relocation_check(s, check, buffer, point, ev);
                }
                if kind == Intrinsic::Push {
                    self.owners_into(s, buffer, source(1), ev);
                } else if kind == Intrinsic::Pop && self.owns(destination) {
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
            | Intrinsic::Ignore
            | Intrinsic::Unlinked
            | Intrinsic::Owns
            | Intrinsic::Unviewed
            | Intrinsic::Unlocked
            // the `cix` intrinsics take and return numbers and raw pointers, never links or owners
            | Intrinsic::Cix(_) => {}
        }
    }
}

/// Where the values that a callee moves arrive in the caller.
struct Arrival {
    /// the places the result is stored in, if it may own heap storage
    dest: Option<Reach>,
    /// the regions that some holder or carrier of the caller is labelled with while the callee runs or after it
    labelled: BTreeSet<Root>,
}

impl Arrival {
    /// The regions the result may arrive in.
    fn regions(&self) -> impl Iterator<Item = Root> + '_ {
        self.dest.iter().flat_map(|d| d.roots.iter().copied())
    }
}

/// A call for [`LinkFlow::stray_events`]: its arguments with what the callee reaches through them, and where the
/// values it moves arrive.
struct Call<'c> {
    args: &'c [Operand],
    reaches: &'c [ArgReach],
    arrival: &'c Arrival,
}

/// Whether the terminator is a call whose result is stored into the whole local `l`.
fn destination_is(t: &TerminatorKind, l: Local) -> bool {
    matches!(t, TerminatorKind::Call { destination, .. } if destination.local == l && destination.global.is_none())
}
