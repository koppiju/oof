//! The transfer functions of count fusion: what every statement and terminator does to the classes and tokens
//! (see the module documentation of `fusion` for the rules and why they are sound).

use std::collections::{BTreeSet, HashMap, HashSet};

use super::observers::Observers;
use super::slots::{Slot, Slots};
use super::state::{Class, Item, Loc, State, Token};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    AggregateKind, BasicBlock, Body, Callee, Const, Local, Operand, PartialMember, Place, Projection, RETURN_PLACE,
    RtOp, RtOpKind, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::dataflow::Edges;
use crate::passes::hbc::lifetime::link_target_roots;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::passes::mir_build::successors;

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
    pub bodies: &'a HashMap<DefId, Body>,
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
    }

    /// Drops the tokens satisfying `pred`: their count updates stay.
    fn drop_tokens(&mut self, pred: impl Fn(&Token) -> bool) {
        for i in 0..self.state.classes.len() {
            if self.state.classes[i].token.as_ref().is_some_and(&pred) {
                let token = self.state.classes[i].token.take().expect("token");
                self.invalid(token);
            }
        }
    }

    /// A check may read the counts of roots of the given types: the counts must be exact.
    fn observe(&mut self, roots: &TySet) {
        if !roots.is_empty() {
            self.drop_tokens(|t| t.roots.intersects(roots));
        }
    }

    /// The slots satisfying `changed` hold another link from now on (or lie elsewhere): they leave their classes,
    /// except those of the class `keep` (the stored link is the one they hold), and a token that may be carried by
    /// one of them is dropped.
    fn change(&mut self, changed: &dyn Fn(&Slot) -> bool, keep: Option<usize>) {
        self.drop_tokens(|t| t.carriers.iter().any(changed));
        for (i, class) in self.state.classes.iter_mut().enumerate() {
            if Some(i) != keep {
                class.members.retain(|m| !changed(m));
            }
        }
        self.state.none.retain(|m| !changed(m));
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

    fn retain(&mut self, loc: Loc, link: &Place) {
        let Some(slot) = self.slots.slot(link) else { return };
        let item = Item::Retain(loc);
        if self.state.none.contains(&slot) || !self.program.open(&item) || !self.fusible(&slot) {
            return;
        }
        let class = self.state.class_for(&slot);
        match self.state.classes[class].token.take() {
            // the retain makes up for a release left out before
            Some(surplus) if !surplus.deficit => self.settle(surplus, item),
            Some(deficit) => self.state.classes[class].token = Some(deficit),
            None => {
                let token = Token {
                    deficit: true,
                    carriers: BTreeSet::from([slot.clone()]),
                    items: BTreeSet::from([item]),
                    roots: self.roots(&slot),
                };
                self.state.classes[class].token = Some(token);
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
        let carried = self.state.carried_by(slot);
        // a carrier outside the class of its token holds another link on some paths (see `State::meet`)
        let stray = carried.is_some_and(|c| !self.state.classes[c].members.contains(slot));
        let class = carried.or_else(|| self.state.class_of(slot));
        let token = class.and_then(|c| self.state.classes[c].token.take());
        match (token, class) {
            // on the paths where the slot holds another link, this release has nothing to do with the token
            (Some(token), _) if stray => self.invalid(token),
            // the release makes up for the retain left out before
            (Some(deficit), _) if deficit.deficit && open => self.settle(deficit, item),
            // a counted release of what may be the carrier: the token's link may have no count left
            (Some(token), _) if carried.is_some() => self.invalid(token),
            (Some(token), Some(c)) => self.state.classes[c].token = Some(token),
            (None, Some(c)) if open && self.state.classes[c].members.len() > 1 => {
                let token =
                    Token { deficit: false, carriers: BTreeSet::new(), items: BTreeSet::from([item]), roots: self.roots(slot) };
                self.state.classes[c].token = Some(token);
                self.emit(Event::Fused(item));
            }
            _ => {}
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
                if let Some(slot) = self.slots.slot(place) {
                    self.state.none.insert(slot);
                }
            }
            StatementKind::Drop(place) => {
                self.observe(&TySet::all());
                self.destroy_opaque(place);
                self.unknown_code();
            }
            StatementKind::DestroyGroup { places, partial, check } => self.destroy_group(loc, places, partial, check.is_some()),
            StatementKind::Rt(op) => self.runtime_op(loc, op),
            StatementKind::ReleaseLocks { .. } => self.observe(&TySet::all()),
            StatementKind::EmptyObligation(_) | StatementKind::CondObligation(_) | StatementKind::Nop => {}
        }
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
                }
            }
            _ => {}
        }
        if let Some(result) = &op.test {
            self.write(result, None);
        }
    }

    /// A write to `dest`: the slots it may change leave their classes, except those of `keep`.
    fn write(&mut self, dest: &Place, keep: Option<usize>) {
        let changed = self.slots.changed_by_write(dest);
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

    /// A value is moved out of `place`. The links that `flows` follow keep their tokens; a token whose carrier
    /// leaves otherwise is dropped. A token's carrier may also be the moved slot under another name: then the
    /// destination becomes a possible carrier if it holds the token's link, and the token is dropped if not.
    /// Returns the new carriers by class, to be added once the destination has been written
    /// ([`Self::add_carriers`]).
    fn move_out(&mut self, place: &Place, flows: &[Flow]) -> Vec<(usize, Slot)> {
        let slots = self.slots;
        let moved = self.rel().tcx.explicit_derefs(&self.body().locals, place);
        let followed = |slot: &Slot| flows.iter().find(|f| f.moved && f.source.as_ref() == Some(slot));
        let mut arriving = Vec::new();
        for i in 0..self.state.classes.len() {
            let Some(mut token) = self.state.classes[i].token.take() else { continue };
            let mut valid = true;
            for carrier in token.carriers.clone() {
                if let Some(flow) = followed(&carrier) {
                    token.carriers.remove(&carrier);
                    arriving.push((i, flow.dest.clone()));
                } else if Slots::lies_in(&carrier, &moved) {
                    valid = false;
                } else if slots.may_alias(&moved, &carrier) {
                    // the same storage under another name only if it holds the same link
                    let same = flows.iter().find(|f| {
                        f.moved && f.source.as_ref().is_some_and(|s| self.state.classes[i].members.contains(s))
                    });
                    match same {
                        Some(flow) => arriving.push((i, flow.dest.clone())),
                        None => valid = false,
                    }
                }
            }
            match valid {
                true => self.state.classes[i].token = Some(token),
                false => self.invalid(token),
            }
        }
        arriving
    }

    fn add_carriers(&mut self, arriving: Vec<(usize, Slot)>) {
        for (class, slot) in arriving {
            if let Some(token) = &mut self.state.classes[class].token {
                token.carriers.insert(slot);
            }
        }
    }

    fn assign(&mut self, dest: &Place, rv: &Rvalue) {
        let flows = self.flows(dest, rv);
        let moved: Vec<&Place> = rv.operands().into_iter().filter_map(|op| match op {
            Operand::Move(place) => Some(place),
            _ => None,
        }).collect();
        let arriving: Vec<(usize, Slot)> = moved.iter().flat_map(|place| self.move_out(place, &flows)).collect();
        // storing the link a slot already holds does not change the slot
        let keep = match flows.as_slice() {
            [Flow { source: Some(source), .. }] => self.state.class_of(source),
            _ => None,
        };
        self.write(dest, keep);
        self.add_carriers(arriving);
        for flow in &flows {
            // the slot written holds the stored link, whatever it was known to hold
            self.state.forget(&flow.dest);
            if let Some(source) = &flow.source {
                self.state.equate(&flow.dest, source);
                if flow.moved {
                    self.state.forget(source);
                }
            }
        }
        for place in moved {
            self.forget_under(place);
        }
        match rv {
            Rvalue::Use(Operand::Const(Const::None { .. })) => {
                if let Some(slot) = self.slots.slot(dest) {
                    self.state.none.insert(slot);
                }
            }
            Rvalue::IsSome(tested) => {
                if let (Some(l), Some(slot)) = (dest.whole_local(), self.slots.slot(tested)) {
                    self.state.tests.insert(l, slot);
                }
            }
            _ => {}
        }
    }

    /// Forgets what the slots in `place` hold (its value was moved out or destroyed).
    fn forget_under(&mut self, place: &Place) {
        // the payload of an optional link is the slot of the optional
        if let Some(slot) = self.slots.slot(place) {
            self.state.forget(&slot);
        }
        let place = self.rel().tcx.explicit_derefs(&self.body().locals, place);
        let under = |m: &Slot| Slots::lies_in(m, &place);
        for class in &mut self.state.classes {
            class.members.retain(|m| !under(m));
        }
        self.state.none.retain(|m| !under(m));
    }

    // ---------------------------------------------------------------------------------------------------------
    // destruction
    // ---------------------------------------------------------------------------------------------------------

    /// The slots of the links a member of a destruction group releases one by one: the member is a value in a
    /// local that stores nothing but links (and plain data), all of them in slots.
    fn released_slots(&self, place: &Place) -> Option<Vec<Slot>> {
        let ty = self.slots.ty(place)?;
        let in_local = place.global.is_none() && !self.rel().tcx.explicit_derefs(&self.body().locals, place).has_deref();
        let plain = in_local && self.rel().tcx.destroys_only_links(ty);
        let counted = !place.whole_local().is_some_and(|l| self.body().uncounted_links.contains(&l));
        if !plain || !counted {
            return None;
        }
        self.slots.link_paths(ty)?.iter().map(|path| self.slots.slot(&place.project_all(path))).collect()
    }

    /// A value is destroyed by code the analysis does not follow link by link.
    fn destroy_opaque(&mut self, place: &Place) {
        let normalized = self.rel().tcx.explicit_derefs(&self.body().locals, place);
        self.drop_tokens(|t| t.carriers.iter().any(|c| Slots::lies_in(c, &normalized)));
        // the objects the value owns are freed, and the links stored in them released
        if self.slots.ty(place).is_none_or(|t| self.rel().has_owners(t)) || normalized.has_deref() {
            self.change(&Slots::in_memory, None);
        }
    }

    fn destroy_group(&mut self, loc: Loc, places: &[Place], partial: &[(usize, PartialMember)], checked: bool) {
        let rel = self.rel();
        let part = |i: usize| partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m);
        // 1. user destructors
        let destructors = self.program.observers.of_destructors(rel, self.body(), places);
        if let Some(observed) = destructors {
            self.observe(&observed);
            self.unknown_code();
        }
        // 2. releases
        for (i, place) in places.iter().enumerate() {
            match (part(i), self.released_slots(place)) {
                // only the storage root is checked
                (Some(PartialMember::Storage), _) => {}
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
            if !matches!(part(i), Some(PartialMember::Storage)) {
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
        let class = self.state.carried_by(slot)?;
        let token = self.state.classes[class].token.take()?;
        if token.deficit && token.carriers.len() == 1 && self.state.classes[class].members.contains(slot) {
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
        self.observe(&observed);
        let quiet = matches!(
            callee,
            Callee::Intrinsic { kind: Intrinsic::Len | Intrinsic::Cancelled | Intrinsic::Print | Intrinsic::Println, .. }
        );
        if !quiet {
            self.unknown_code();
        }
        self.write(destination, None);
        if let Some(result) = known.map(Item::Result).filter(|r| self.program.open(r)) {
            match self.slots.slot(destination).filter(|slot| self.fusible(slot)) {
                // the caller owes the count of the returned link
                Some(slot) => {
                    let token = Token {
                        deficit: true,
                        carriers: BTreeSet::from([slot.clone()]),
                        items: BTreeSet::from([result]),
                        roots: self.roots(&slot),
                    };
                    self.state.forget(&slot);
                    self.state.classes.push(Class { members: BTreeSet::from([slot]), token: Some(token) });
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
                    let token = Token {
                        deficit: true,
                        carriers: BTreeSet::from([slot.clone()]),
                        items: BTreeSet::from([item]),
                        roots: self.roots(&slot),
                    };
                    self.state.classes.push(Class { members: BTreeSet::from([slot]), token: Some(token) });
                }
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
                    none.none.extend(members);
                }
                return vec![(*then, Some(self.state.clone())), (*else_, Some(none))];
            }
            _ => {}
        }
        self.finish();
        successors(&block.terminator.kind).into_iter().map(|s| (s, Some(self.state.clone()))).collect()
    }
}
