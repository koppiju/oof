//! The transfer functions of count fusion: what every statement and terminator does to the classes and tokens
//! (see the module documentation of `fusion` for the rules and why they are sound).

use std::collections::{BTreeSet, HashSet};

use super::observers::{Observed, Observers};
use super::slots::{Slot, Slots};
use super::state::{Class, Held, Item, Loc, State, Token};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    AggregateKind, BasicBlock, Body, Callee, Const, Local, Operand, PartialMember, Place, Projection, RETURN_PLACE,
    RtOp, RtOpKind, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::dataflow::Edges;
use crate::passes::hbc::lifetime::link_target_roots;
use crate::passes::hbc::types::{Crossing, TySet, TypeRel};
use crate::passes::mir_build::successors;
use crate::utils::fx_hash::FxHashMap;

/// What the analysis of a body found out about the items.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Event {
    /// the item left out its count update, or relies on a count update left out elsewhere
    Fused(Item),
    /// the items stand or fall together: they left out the count updates of one link
    Linked(BTreeSet<Item>),
    /// the items must keep their count updates: a check may observe the count in between, or the link was lost
    Invalid(BTreeSet<Item>),
    /// the member (by index) of the destruction group at the location releases this many links
    Paths(Loc, u32, u32),
}

/// What is known about the whole program.
pub(crate) struct Program<'a> {
    pub rel: &'a TypeRel<'a>,
    pub bodies: &'a FxHashMap<DefId, Body>,
    pub observers: &'a Observers,
    /// the types of the roots other threads may check at any time
    pub shared: &'a HashSet<TyId>,
    /// the parameters and results whose callers are all known
    pub eligible: &'a HashSet<Item>,
    /// the items found to need their count updates
    pub barred: &'a HashSet<Item>,
}

impl Program<'_> {
    /// Whether the item may still leave out its count update.
    pub fn open(&self, item: &Item) -> bool {
        !self.barred.contains(item) && (matches!(item, Item::Retain(_) | Item::Release(..)) || self.eligible.contains(item))
    }
}

/// One link of a value that an assignment or a call stores: the slot written, and the slot it comes from.
struct Flow {
    dest: Slot,
    source: Option<Slot>,
    moved: bool,
}

/// Runs the statements of one body over a state.
pub(crate) struct Walker<'a> {
    pub program: &'a Program<'a>,
    pub slots: &'a Slots<'a>,
    pub def: DefId,
    pub state: State,
    /// the events of the statements run (`None` while the dataflow is being solved)
    pub events: Option<Vec<Event>>,
}

impl<'a> Walker<'a> {
    fn body(&self) -> &'a Body {
        self.slots.body
    }

    fn rel(&self) -> &'a TypeRel<'a> {
        self.program.rel
    }

    fn emit(&mut self, event: Event) {
        if let Some(events) = &mut self.events {
            events.push(event);
        }
    }

    pub fn invalid(&mut self, token: Token) {
        self.emit(Event::Invalid(token.items));
    }

    fn invalid_item(&mut self, item: Item) {
        self.emit(Event::Invalid(BTreeSet::from([item])));
    }

    /// The token is settled by the count update `item`, which is left out as well.
    fn settle(&mut self, token: Token, item: Item) {
        let mut items = token.items;
        items.insert(item);
        self.emit(Event::Fused(item));
        self.emit(Event::Linked(items));
    }

    /// Ends the statement: tokens whose link is in no slot any more can never be settled.
    fn finish(&mut self) {
        for token in self.state.normalize() {
            self.invalid(token);
        }
        let counted = &self.state.counted;
        self.state.second.retain(|slot| counted.contains(slot));
    }

    /// Drops the tokens satisfying `pred`: their count updates stay.
    fn drop_tokens(&mut self, pred: impl Fn(&Token) -> bool) {
        for token in self.state.take_tokens(pred) {
            self.invalid(token);
        }
    }

    /// Operations may read the counts of roots of the given types. Where they need the exact count, the tokens of
    /// links into such roots are dropped. Where they only test whether the count is zero, covered tokens stay:
    /// their root has a counted link besides the carriers of all its deficits, so the count is not zero with or
    /// without the updates left out.
    fn observe(&mut self, observed: &Observed) {
        if !observed.exact.is_empty() {
            self.drop_tokens(|t| t.roots.intersects(&observed.exact));
        }
        if observed.tests.is_empty() {
            return;
        }
        for class in 0..self.state.classes.len() {
            if !self.state.covered(class) {
                let mut tested = self.state.take_class_tokens(class, |t| t.roots.intersects(&observed.tests));
                self.cover_by_one(class, &mut tested);
                for token in tested {
                    self.invalid(token);
                }
            }
        }
    }

    /// Several deficits of `class` meet a zero test that nothing covers. One of them is enough to give up: with
    /// its retain kept, the link of its carrier is counted and covers the others. That token is left in
    /// `tested` (to be dropped), the others go back to the class, and the carrier counts as counted from here
    /// on. This anticipates the next analysis of the body, which the dropped token makes necessary and in which
    /// the kept retain is what marks the slot.
    fn cover_by_one(&mut self, class: usize, tested: &mut Vec<Token>) {
        let members = &self.state.classes[class].members;
        let covers = |t: &Token| t.carriers.len() == 1 && t.carriers.is_subset(members);
        if tested.len() < 2 {
            return;
        }
        let Some(cover) = tested.iter().rposition(covers) else { return };
        let cover = tested.remove(cover);
        self.state.counted.extend(cover.carriers.iter().cloned());
        self.state.classes[class].tokens.append(tested);
        tested.push(cover);
    }

    /// Code outside the body is about to run: it may release the links in the slots it can reach.
    fn uncount_reachable(&mut self) {
        let slots = self.slots;
        self.state.counted.retain(|m| !slots.reachable_from_outside(m));
    }

    /// The link in the memory slot is read: it is counted, unless the slot may be the carrier of a token under
    /// another name. (Every link stored in memory has its count in the fully instrumented program, and a count is
    /// only left out for the carriers of tokens.)
    fn read_from_memory(&mut self, slot: &Slot) {
        if !Slots::in_memory(slot) || self.state.none.contains(slot) || !self.fusible(slot) {
            return;
        }
        let slots = self.slots;
        let same_storage = |c: &Slot| c == slot || slots.may_alias(slot, c) || slots.may_alias(c, slot);
        if !self.state.tokens().flat_map(|t| &t.carriers).any(same_storage) {
            self.state.counted.insert(slot.clone());
        }
    }

    /// The slots satisfying `changed` hold another link from now on (or lie elsewhere): they leave their classes,
    /// except those of the class `keep` (the stored link is the one they hold; only for slots that may be the
    /// written storage, see [`Self::write_around`]), and a token that may be carried by one of them is dropped.
    fn change(&mut self, changed: &dyn Fn(&Slot) -> bool, keep: Option<usize>) {
        self.drop_tokens(|t| t.carriers.iter().any(changed));
        for (i, class) in self.state.classes.iter_mut().enumerate() {
            if Some(i) != keep {
                class.members.retain(|m| !changed(m));
            }
        }
        self.state.none.retain(|m| !changed(m));
        self.state.counted.retain(|m| !changed(m));
        self.state.second.retain(|m| !changed(m));
        self.state.tests.retain(|_, m| !changed(m));
    }

    /// Code the analysis does not see runs (a callee, a destructor): it may write every slot it can reach.
    fn unknown_code(&mut self) {
        let slots = self.slots;
        self.change(&|m| slots.reachable_from_outside(m), None);
    }

    /// The storage of the local begins: whatever was named through its last value is something else now.
    fn storage_live(&mut self, l: Local) {
        self.change(&|m| Slots::depends_on(m, l), None);
        self.state.tests.remove(&l);
    }

    /// The storage of the local ends, with the slots in it.
    fn storage_dead(&mut self, l: Local) {
        let local = Place::local(l);
        self.change(&|m| Slots::lies_in(m, &local), None);
        self.state.tests.remove(&l);
    }

    // ---------------------------------------------------------------------------------------------------------
    // count updates
    // ---------------------------------------------------------------------------------------------------------

    /// Whether the counts of the roots a link in the slot points into can be fused at all.
    fn fusible(&self, slot: &Slot) -> bool {
        let target = self.slots.ty(slot).and_then(|t| self.slots.thin_link(t));
        target.is_some_and(|t| !self.program.shared.contains(&t))
    }

    fn roots(&self, slot: &Slot) -> TySet {
        link_target_roots(self.rel(), self.slots.ty(slot))
    }

    /// A new token for the link in the slot: a deficit carried by the slot, or a surplus.
    fn token(&self, deficit: bool, slot: &Slot, item: Item) -> Token {
        let carriers = if deficit { BTreeSet::from([slot.clone()]) } else { BTreeSet::new() };
        Token { deficit, carriers, items: BTreeSet::from([item]), roots: self.roots(slot) }
    }

    fn retain(&mut self, loc: Loc, link: &Place) {
        let Some(slot) = self.slots.slot(link) else { return };
        let item = Item::Retain(loc);
        if self.state.none.contains(&slot) || !self.fusible(&slot) {
            return;
        }
        if !self.program.open(&item) {
            // the retain stays: the slot holds a counted link
            self.state.counted.insert(slot);
            return;
        }
        if self.state.carried_by(&slot).is_some() {
            // a slot carries one deficit at most
            self.drop_tokens(|t| t.carriers.contains(&slot));
            self.invalid_item(item);
            return;
        }
        let class = self.state.class_for(&slot);
        let tokens = &mut self.state.classes[class].tokens;
        match tokens.iter().position(|t| !t.deficit) {
            // the retain makes up for a release left out before: the link in the slot has the count that release
            // did not take
            Some(surplus) => {
                let surplus = tokens.remove(surplus);
                self.settle(surplus, item);
                self.state.counted.insert(slot);
            }
            // deficits that nothing covers: the retain stays, and its link covers them
            None if !tokens.is_empty() && !self.state.covered(class) => {
                self.state.counted.insert(slot.clone());
                self.state.second.insert(slot);
            }
            // a deficit of the link (one more, if a counted link covers them all), carried by this slot
            None => {
                self.state.counted.remove(&slot);
                let token = self.token(true, &slot, item);
                self.state.classes[class].tokens.push(token);
                self.emit(Event::Fused(item));
            }
        }
    }

    /// The link in the slot is released (the slot is destroyed).
    fn release(&mut self, item: Item, slot: &Slot) {
        if self.state.none.contains(slot) {
            return;
        }
        let open = self.program.open(&item) && self.fusible(slot);
        // whatever happens to the count, the link of this slot is gone
        self.state.counted.remove(slot);
        let second = self.state.second.remove(slot);
        if let Some((class, index)) = self.state.carried_by(slot) {
            self.release_carrier(item, slot, open, class, index);
        } else if let Some(class) = self.state.class_of(slot).filter(|_| open) {
            self.release_counted(item, slot, class, second);
        }
    }

    /// The release of a slot that may carry the deficit `index` of `class`. It makes up for the retain left out
    /// if it is left out as well and the slot holds the link of the class: a carrier outside the class of its
    /// token holds another link on some paths (`State::meet`), where this release has nothing to do with the
    /// token. A release that stays may leave the token's link without a count.
    fn release_carrier(&mut self, item: Item, slot: &Slot, open: bool, class: usize, index: usize) {
        let token = self.state.classes[class].tokens.remove(index);
        match open && self.state.classes[class].members.contains(slot) {
            true => self.settle(token, item),
            false => self.invalid(token),
        }
    }

    /// The release of a slot of `class` that carries no deficit, where the release may be left out. It makes up
    /// for a deficit of the class: the link of its carrier has the count from here on that this release did not
    /// take. Without a deficit, the release leaves a surplus for a retain of another slot of the class — unless
    /// the retain of the slot stayed only as a cover (`second`): no retain is to come for it.
    fn release_counted(&mut self, item: Item, slot: &Slot, class: usize, second: bool) {
        let tokens = &mut self.state.classes[class].tokens;
        if tokens.first().is_some_and(|t| t.deficit) {
            let deficit = tokens.remove(0);
            if deficit.carriers.len() == 1 && deficit.carriers.is_subset(&self.state.classes[class].members) {
                self.state.counted.extend(deficit.carriers.iter().cloned());
            }
            self.settle(deficit, item);
        } else if tokens.is_empty() && !second && self.state.classes[class].members.len() > 1 {
            let token = self.token(false, slot, item);
            self.state.classes[class].tokens.push(token);
            self.emit(Event::Fused(item));
        }
    }

    // ---------------------------------------------------------------------------------------------------------
    // statements
    // ---------------------------------------------------------------------------------------------------------

    pub fn statement(&mut self, loc: Loc, st: &Statement) {
        match &st.kind {
            StatementKind::Assign(dest, rv) => self.assign(dest, rv),
            StatementKind::StorageLive(l) => self.storage_live(*l),
            StatementKind::StorageDead(l) => self.storage_dead(*l),
            StatementKind::SetNone(place) => {
                self.write(place, None);
                self.holds_none(place);
            }
            StatementKind::Drop(place) => {
                self.observe(&Observed { tests: TySet::default(), exact: TySet::all() });
                self.destroy_opaque(place);
                self.unknown_code();
            }
            StatementKind::DestroyGroup { places, partial, check } => self.destroy_group(loc, places, partial, check.is_some()),
            StatementKind::Rt(op) => self.runtime_op(loc, op),
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => self.observe(&Observed { tests: TySet::default(), exact: TySet::all() }),
            StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop
            | StatementKind::OverwriteEnd(_) => {}
        }
        self.state.owned.statement(self.slots, &st.kind);
        self.finish();
    }

    fn runtime_op(&mut self, loc: Loc, op: &RtOp) {
        let observed = self.program.observers.of_runtime_op(self.rel(), self.body(), &op.kind);
        self.observe(&observed);
        match &op.kind {
            RtOpKind::Retain { link } => self.retain(loc, link),
            // a release the analysis does not pair: if it releases a carrier, the token's link may have no count left
            RtOpKind::Release { link } | RtOpKind::Replace { old: link, .. } => {
                if let Some(slot) = self.slots.slot(link) {
                    self.drop_tokens(|t| t.carriers.contains(&slot));
                    self.state.counted.remove(&slot);
                }
            }
            _ => {}
        }
        if let Some(result) = &op.test {
            self.write(result, None);
        }
    }

    /// A write to `dest`: the slots it may change leave their classes, except those of `keep` that the write does
    /// not rename.
    fn write(&mut self, dest: &Place, keep: Option<usize>) {
        self.write_around(dest, keep, &BTreeSet::new());
    }

    /// A write to `dest` that completes a move: the slots in `arrived` carry the tokens of the links moved into
    /// them, which the write does not drop.
    fn write_around(&mut self, dest: &Place, keep: Option<usize>, arrived: &BTreeSet<Slot>) {
        let changed = self.slots.changed_by_write(dest);
        let changed = |m: &Slot| changed(m) && !arrived.contains(m);
        // a slot found through a pointer the write replaces names other storage now: it holds some other link,
        // also where the link stored is the one of its class
        let renamed = self.slots.renamed_by_write(dest);
        self.change(&|m| renamed(m) && !arrived.contains(m), None);
        self.change(&changed, keep);
        if let Some(l) = dest.whole_local() {
            self.state.tests.remove(&l);
        }
    }

    /// The links of the value `rv` evaluates to, as stored into `dest`.
    fn flows(&self, dest: &Place, rv: &Rvalue) -> Vec<Flow> {
        let paired = |dest: Place, op: &Operand| -> Vec<Flow> {
            let Some(source) = op.place() else { return Vec::new() };
            let paths = self.slots.ty(source).and_then(|t| self.slots.link_paths(t)).unwrap_or_default();
            let moved = matches!(op, Operand::Move(_));
            let flow = |path: &Vec<Projection>| {
                let dest = self.slots.slot(&dest.project_all(path))?;
                Some(Flow { dest, source: self.slots.slot(&source.project_all(path)), moved })
            };
            paths.iter().filter_map(flow).collect()
        };
        match rv {
            Rvalue::Use(op) => paired(dest.clone(), op),
            Rvalue::Some(op) => paired(dest.project(Projection::Payload), op),
            // the fields of the new object hold the links of the value it is initialized with
            Rvalue::New(op) => paired(dest.project(Projection::Deref), op),
            Rvalue::Aggregate(AggregateKind::Struct(_), ops) => {
                ops.iter().enumerate().flat_map(|(i, op)| paired(dest.project(Projection::Field(i as u32)), op)).collect()
            }
            // a link to the target of a link is that link again
            Rvalue::Link { place, .. } if place.projection.last() == Some(&Projection::Deref) => {
                let pointer = Place { projection: place.projection[..place.projection.len() - 1].to_vec(), ..place.clone() };
                match (self.slots.slot(dest), self.slots.slot(&pointer)) {
                    (Some(dest), Some(source)) => vec![Flow { dest, source: Some(source), moved: false }],
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    /// What moving a value out of `moved` does to the carriers of a token of `class`: the carriers that leave and
    /// the slots that become carriers. The links that `flows` follow take their tokens along. A carrier may also
    /// be the moved slot under another name: then the destination becomes a possible carrier if it holds the
    /// token's link. `None`: a carrier leaves to where the analysis does not follow it.
    fn moved_carriers(&self, class: usize, token: &Token, moved: &Place, flows: &[Flow]) -> Option<(Vec<Slot>, Vec<Slot>)> {
        let followed = |slot: &Slot| flows.iter().find(|f| f.moved && f.source.as_ref() == Some(slot));
        let holds_link = |f: &&Flow| f.moved && f.source.as_ref().is_some_and(|s| self.state.classes[class].members.contains(s));
        let (mut leaving, mut arriving) = (Vec::new(), Vec::new());
        for carrier in &token.carriers {
            if let Some(flow) = followed(carrier) {
                leaving.push(carrier.clone());
                arriving.push(flow.dest.clone());
            } else if Slots::lies_in(carrier, moved) {
                return None;
            } else if self.slots.may_alias(moved, carrier) {
                // the same storage under another name only if it holds the same link
                arriving.push(flows.iter().find(holds_link)?.dest.clone());
            }
        }
        Some((leaving, arriving))
    }

    /// A value is moved out of `place`: the carriers in it follow the value ([`Self::moved_carriers`]), and a
    /// token whose carrier is lost is dropped. Returns the slots that became carriers; the write that completes
    /// the move must leave their tokens alone.
    fn move_out(&mut self, place: &Place, flows: &[Flow]) -> BTreeSet<Slot> {
        let moved = self.slots.normal(place);
        let mut arrived = BTreeSet::new();
        for class in 0..self.state.classes.len() {
            for mut token in std::mem::take(&mut self.state.classes[class].tokens) {
                let Some((leaving, arriving)) = self.moved_carriers(class, &token, &moved, flows) else {
                    self.invalid(token);
                    continue;
                };
                token.carriers.retain(|c| !leaving.contains(c));
                token.carriers.extend(arriving.iter().cloned());
                arrived.extend(arriving);
                self.state.classes[class].tokens.push(token);
            }
        }
        // a slot that arrives at two tokens, or at a slot that carries another one, tells them apart no longer
        for token in self.state.take_overlapping() {
            self.invalid(token);
        }
        arrived
    }

    fn assign(&mut self, dest: &Place, rv: &Rvalue) {
        let flows = self.flows(dest, rv);
        let moved: Vec<&Place> = rv.operands().into_iter().filter_map(|op| match op {
            Operand::Move(place) => Some(place),
            _ => None,
        }).collect();
        let mut arrived: BTreeSet<Slot> = moved.iter().flat_map(|place| self.move_out(place, &flows)).collect();
        let named = self.slots.keeps_name(dest);
        if !named {
            // the links arrive in slots that have no known name after the write
            self.drop_tokens(|t| !t.carriers.is_disjoint(&arrived));
            arrived.clear();
        }
        // what the sources hold is looked up before the write, which may change what their names stand for
        let held: Vec<Option<Held>> = flows.iter().map(|f| f.source.as_ref().map(|s| self.state.held_by(s))).collect();
        // storing the link a slot already holds does not change the slot
        let keep = match held.as_slice() {
            [Some(Held::Class(class))] => Some(*class),
            _ => None,
        };
        for source in flows.iter().filter(|f| !f.moved).filter_map(|f| f.source.as_ref()) {
            self.read_from_memory(source);
        }
        // a counted link that is moved is counted where it arrives
        let counted = |f: &&Flow| f.moved && f.source.as_ref().is_some_and(|s| self.state.counted.contains(s));
        let arriving_counted: Vec<Slot> = flows.iter().filter(counted).map(|f| f.dest.clone()).collect();
        let second = |f: &&Flow| f.moved && f.source.as_ref().is_some_and(|s| self.state.second.contains(s));
        let arriving_second: Vec<Slot> = flows.iter().filter(second).map(|f| f.dest.clone()).collect();
        self.write_around(dest, keep, &arrived);
        if named {
            for (flow, held) in flows.iter().zip(held) {
                match held {
                    Some(held) => self.state.hold(&flow.dest, held),
                    None => self.state.forget(&flow.dest),
                }
            }
            self.state.counted.extend(arriving_counted);
            self.state.second.extend(arriving_second);
        }
        for place in moved {
            self.forget_under(place);
        }
        match rv {
            Rvalue::Use(Operand::Const(Const::None { .. })) => self.holds_none(dest),
            Rvalue::IsSome(tested) => {
                if let (Some(l), Some(slot)) = (dest.whole_local(), self.slots.slot(tested)) {
                    self.state.tests.insert(l, slot);
                }
            }
            _ if rv.linked_place().is_some_and(|place| self.in_header_free_local(place)) => self.holds_none(dest),
            _ => {}
        }
    }

    /// The slot of `dest` after a write to it, if it is one and the write leaves it its name
    /// ([`Slots::keeps_name`]).
    fn written_slot(&self, dest: &Place) -> Option<Slot> {
        self.slots.slot(dest).filter(|_| self.slots.keeps_name(dest))
    }

    /// A value without a count was written to `dest`.
    fn holds_none(&mut self, dest: &Place) {
        if let Some(slot) = self.written_slot(dest) {
            self.state.none.insert(slot);
        }
    }

    /// Whether the place lies in the frame storage of a local that carries no header (`Body::uncounted_roots`): a
    /// link created into it has a null root, so it has no count, like `none`.
    fn in_header_free_local(&self, place: &Place) -> bool {
        let body = self.body();
        place.global.is_none()
            && body.uncounted_roots.contains(&place.local)
            && self.rel().first_crossing(&body.locals, place).1 == Crossing::None
    }

    /// Forgets what the slots in `place` hold (its value was moved out or destroyed).
    fn forget_under(&mut self, place: &Place) {
        // the payload of an optional link is the slot of the optional
        if let Some(slot) = self.slots.slot(place) {
            self.state.forget(&slot);
        }
        let place = self.slots.normal(place);
        let under = |m: &Slot| Slots::lies_in(m, &place);
        for class in &mut self.state.classes {
            class.members.retain(|m| !under(m));
        }
        self.state.none.retain(|m| !under(m));
        self.state.counted.retain(|m| !under(m));
    }

    // ---------------------------------------------------------------------------------------------------------
    // destruction
    // ---------------------------------------------------------------------------------------------------------

    /// The slots of the links a member of a destruction group releases one by one: the member is a value in a
    /// local that stores nothing but links (and plain data), all of them in slots.
    fn released_slots(&self, place: &Place) -> Option<Vec<Slot>> {
        let ty = self.slots.ty(place)?;
        let in_local = place.global.is_none() && !self.rel().tcx.through_pointer(&self.body().locals, place);
        let plain = in_local && self.rel().tcx.destroys_only_links(ty);
        let counted = !place.whole_local().is_some_and(|l| self.body().uncounted_links.contains(&l));
        if !plain || !counted {
            return None;
        }
        self.slots.link_paths(ty)?.iter().map(|path| self.slots.slot(&place.project_all(path))).collect()
    }

    /// A value is destroyed by code the analysis does not follow link by link.
    fn destroy_opaque(&mut self, place: &Place) {
        let normalized = self.slots.normal(place);
        self.drop_tokens(|t| t.carriers.iter().any(|c| Slots::lies_in(c, &normalized)));
        self.state.counted.retain(|c| !Slots::lies_in(c, &normalized));
        // the objects the value owns are freed, and the links stored in them released
        let slots = self.slots;
        match self.slots.ty(place) {
            // a value in a local: the slots in the heap storage it owns, which the objects that other locals own
            // are no part of
            Some(ty) if !normalized.has_explicit_deref() => {
                if self.rel().has_owners(ty) {
                    let freed = self.rel().heap_roots_of_value(ty);
                    let owned = self.state.owned.clone();
                    self.change(&|m| slots.may_lie_in_roots(m, &freed) && !owned.keeps(m, normalized.local), None);
                }
            }
            _ => self.change(&Slots::in_memory, None),
        }
    }

    fn destroy_group(&mut self, loc: Loc, places: &[Place], partial: &[(usize, PartialMember)], checked: bool) {
        let rel = self.rel();
        let part = |i: usize| partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m);
        // 1. user destructors
        let destructors = self.program.observers.of_destructors(rel, self.body(), places);
        if let Some(observed) = destructors {
            self.uncount_reachable();
            self.observe(&observed);
            self.unknown_code();
        }
        // 2. releases
        for (i, place) in places.iter().enumerate() {
            match (part(i), self.released_slots(place)) {
                // only the storage root is checked
                (Some(member), _) if member.only_storage() => {}
                (None, Some(released)) => {
                    self.emit(Event::Paths(loc, i as u32, released.len() as u32));
                    for (path, slot) in released.iter().enumerate() {
                        self.release(Item::Release(loc, i as u32, path as u32), slot);
                    }
                }
                _ => self.destroy_opaque(place),
            }
        }
        // 3. the lifetime check
        if checked {
            self.observe(&self.program.observers.of_group(rel, self.body(), places));
        }
        // 4. the values are gone
        for (i, place) in places.iter().enumerate() {
            if !part(i).is_some_and(PartialMember::only_storage) {
                self.forget_under(place);
            }
        }
    }

    // ---------------------------------------------------------------------------------------------------------
    // terminators
    // ---------------------------------------------------------------------------------------------------------

    /// The token of the link moved out of `slot` into a parameter, if exactly this slot carries it and holds the
    /// token's link on every path.
    fn take_carried(&mut self, slot: &Slot) -> Option<Token> {
        let (class, index) = self.state.carried_by(slot)?;
        let token = self.state.classes[class].tokens.remove(index);
        if token.carriers.len() == 1 && self.state.classes[class].members.contains(slot) {
            return Some(token);
        }
        self.invalid(token);
        None
    }

    fn call(&mut self, callee: &Callee, args: &[Operand], destination: &Place) {
        let known = match callee {
            Callee::Fn(f) if self.program.bodies.contains_key(f) => Some(*f),
            _ => None,
        };
        for (i, arg) in args.iter().enumerate() {
            let param = known.map(|f| Item::Param(f, i as u32)).filter(|p| self.program.open(p));
            let moved = match arg {
                Operand::Move(place) => Some(place),
                _ => None,
            };
            let token = moved.and_then(|p| self.slots.slot(p)).and_then(|slot| self.take_carried(&slot));
            match (param, token) {
                // the callee takes over the count that was left out
                (Some(param), Some(token)) => self.settle(token, param),
                // `none` has no count, whoever would have counted it
                (Some(_), None) if moved.and_then(|p| self.slots.slot(p)).is_some_and(|s| self.state.none.contains(&s)) => {}
                (Some(param), None) => self.invalid_item(param),
                (None, Some(token)) => self.invalid(token),
                (None, None) => {}
            }
            if let Some(place) = moved {
                self.move_out(place, &[]);
                self.forget_under(place);
            }
        }
        let observed = self.program.observers.of_call(self.rel(), self.body(), callee, args);
        let quiet = matches!(
            callee,
            Callee::Intrinsic { kind: Intrinsic::Len | Intrinsic::Cancelled | Intrinsic::Print | Intrinsic::Println, .. }
        );
        if !quiet {
            // the callee may release what it reaches before it tests a count
            self.uncount_reachable();
        }
        self.observe(&observed);
        if !quiet {
            self.unknown_code();
        }
        self.write(destination, None);
        if let Some(result) = known.map(Item::Result).filter(|r| self.program.open(r)) {
            match self.written_slot(destination).filter(|slot| self.fusible(slot)) {
                // the caller owes the count of the returned link
                Some(slot) => {
                    let token = self.token(true, &slot, result);
                    self.state.forget(&slot);
                    self.state.classes.push(Class { members: BTreeSet::from([slot]), tokens: vec![token] });
                }
                None => self.invalid_item(result),
            }
        }
    }

    /// The function returns: its result may come without its count, every other token is an error.
    fn ret(&mut self) {
        let result = Item::Result(self.def);
        if self.program.open(&result) {
            let slot = self.slots.slot(&Place::local(RETURN_PLACE));
            let token = slot.as_ref().and_then(|slot| self.take_carried(slot));
            match (token, slot) {
                (Some(token), _) => self.settle(token, result),
                (None, Some(slot)) if self.state.none.contains(&slot) => {}
                _ => self.invalid_item(result),
            }
        }
        self.drop_tokens(|_| true);
    }

    /// The tokens of the parameters that arrive without their count.
    pub fn enter(&mut self) {
        for (i, param) in self.body().args().enumerate() {
            let item = Item::Param(self.def, i as u32);
            let slot = self.slots.slot(&Place::local(param)).filter(|slot| self.fusible(slot));
            match slot {
                Some(slot) if self.program.open(&item) => {
                    let token = self.token(true, &slot, item);
                    self.state.classes.push(Class { members: BTreeSet::from([slot]), tokens: vec![token] });
                }
                // every caller hands over a counted link
                Some(slot) if self.program.eligible.contains(&item) => _ = self.state.counted.insert(slot),
                _ => {}
            }
        }
        self.finish();
    }

    /// Runs a block and returns the states on its successor edges.
    pub fn block(&mut self, b: usize, block: &BasicBlock) -> Edges<State> {
        for (i, st) in block.statements.iter().enumerate() {
            self.statement(Loc { def: self.def, block: b as u32, stmt: i as u32 }, st);
        }
        self.state.owned.terminator(&block.terminator);
        match &block.terminator.kind {
            TerminatorKind::Call { callee, args, destination, .. } => self.call(callee, args, destination),
            TerminatorKind::Return => self.ret(),
            // a branch on `is_some`: on the `false` side the tested link is `none`, which has no count
            TerminatorKind::If { cond, then, else_ } => {
                let tested = cond.place().and_then(Place::whole_local).and_then(|l| self.state.tests.get(&l)).cloned();
                let mut none = self.state.clone();
                if let Some(slot) = tested {
                    let members = match none.class_of(&slot) {
                        Some(class) => none.classes.remove(class).members,
                        None => BTreeSet::from([slot]),
                    };
                    none.counted.retain(|m| !members.contains(m));
                    none.none.extend(members);
                }
                return vec![(*then, Some(self.state.clone())), (*else_, Some(none))];
            }
            _ => {}
        }
        self.finish();
        successors(&block.terminator.kind).map(|s| (s, Some(self.state.clone()))).collect()
    }
}
