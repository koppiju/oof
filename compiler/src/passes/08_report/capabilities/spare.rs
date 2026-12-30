//! Pushes that cannot grow their array: a `push` onto a growable array that a successful `buffer_reserve` made room
//! for. `try_push` is written so (`if buffer_reserve(this, 1) { this.push(value) }`, D-2026-12-12d): its `push`
//! neither allocates nor panics, and only the fallible growth before it allocates.
//!
//! `try_append` makes the room for all elements at once (`if buffer_reserve(this, items.len) { for x in items {
//! this.push(x) } }`): as many slots as a slice has elements, of which every iteration takes one.
//!
//! A forward must-analysis over the body. Its facts are *room* (the array at a place has at least so many free slots,
//! [`Amount`]), *lengths* (a local holds the length of a slice), *positions* (a local is below the length of a slice)
//! and *flags* (a `u1` local that is true only if another fact holds: the result of `buffer_reserve`, or of the test of
//! a loop's counter). Branching on a flag gives the fact on the `true` edge. A `push` uses one slot of every array
//! (the places of two facts may name the same array); a `pop` or a test only adds room, which the facts may ignore.
//! Anything that may replace an array or run code the analysis does not see ends the facts it may concern: a call
//! (other than printing, a length or a pure `cix` operation), a destruction, a lock release (another thread may then
//! push), and a write to a place that may contain the array. Facts only shrink at a join, so the analysis is a
//! fixpoint over a finite domain.

use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::dataflow::{self, Edges};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashSet;

/// A number of free slots. The locals are ones whose address the body never takes.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Amount {
    Slots(u128),
    /// as many as the slice has elements
    Elements(Local),
    /// as many as the slice has elements from the index `from` on; one fewer if that one is `taken`
    Rest {
        slice: Local,
        from: Local,
        taken: bool,
    },
}

impl Amount {
    /// The larger of the amounts that both `self` and `other` guarantee, if they can be compared.
    fn common(self, other: Amount) -> Option<Amount> {
        match (self, other) {
            (Amount::Slots(a), Amount::Slots(b)) => Some(Amount::Slots(a.min(b))),
            (Amount::Elements(a), Amount::Elements(b)) => (a == b).then_some(self),
            (Amount::Elements(all), rest @ Amount::Rest { slice, .. })
            | (rest @ Amount::Rest { slice, .. }, Amount::Elements(all)) => (all == slice).then_some(rest),
            (Amount::Rest { slice, from, taken }, Amount::Rest { slice: s, from: f, taken: t }) => {
                (slice == s && from == f).then_some(Amount::Rest { slice, from, taken: taken || t })
            }
            _ => None,
        }
    }

    fn uses(self, l: Local) -> bool {
        match self {
            Amount::Slots(_) => false,
            Amount::Elements(slice) => slice == l,
            Amount::Rest { slice, from, .. } => slice == l || from == l,
        }
    }
}

/// What a flag says.
#[derive(Debug, Clone, PartialEq)]
enum Fact {
    /// the array at the place has at least this many free slots
    Room(Place, Amount),
    /// the first local is below the length of the slice in the second
    Below(Local, Local),
}

impl Fact {
    fn uses(&self, l: Local) -> bool {
        match self {
            Fact::Room(_, amount) => amount.uses(l),
            Fact::Below(index, slice) => *index == l || *slice == l,
        }
    }
}

/// What is known before a statement.
#[derive(Debug, Clone, Default, PartialEq)]
struct Spare {
    /// the array at the place has at least this many free slots
    room: Vec<(Place, Amount)>,
    /// the first local is below the length of the slice in the second
    below: Vec<(Local, Local)>,
    /// the first local holds the length of the slice in the second
    lengths: Vec<(Local, Local)>,
    /// the local is `true` only if the fact holds
    flags: Vec<(Local, Fact)>,
}

impl Spare {
    /// Whether the array at `buffer` has a free slot.
    fn has_room(&self, buffer: &Place) -> bool {
        self.room.iter().any(|(p, amount)| {
            p == buffer
                && match amount {
                    Amount::Slots(n) => *n > 0,
                    Amount::Elements(slice) => self.below.iter().any(|(_, s)| s == slice),
                    Amount::Rest { slice, from, taken } => !taken && self.below.contains(&(*from, *slice)),
                }
        })
    }

    /// Records a fact.
    fn learn(&mut self, fact: &Fact) {
        match fact {
            Fact::Room(place, amount) => push_new(&mut self.room, (place.clone(), *amount)),
            Fact::Below(index, slice) => push_new(&mut self.below, (*index, *slice)),
        }
    }

    /// A push takes a slot of every array.
    fn take_slots(&mut self) {
        let below = &self.below;
        let taken = |amount: Amount| match amount {
            Amount::Slots(n) => (n > 1).then(|| Amount::Slots(n - 1)),
            Amount::Elements(slice) => {
                let (from, _) = below.iter().find(|(_, s)| *s == slice)?;
                Some(Amount::Rest { slice, from: *from, taken: true })
            }
            Amount::Rest { taken: true, .. } => None,
            Amount::Rest { slice, from, .. } => Some(Amount::Rest { slice, from, taken: true }),
        };
        self.room = self.room.iter().filter_map(|(p, n)| Some((p.clone(), taken(*n)?))).collect();
        self.flags.retain(|(_, fact)| !matches!(fact, Fact::Room(..)));
    }

    /// The index `from` goes to the next element: it was at one that is taken, if any is.
    fn advance(&mut self, from: Local) {
        let next: Vec<_> = self
            .room
            .iter()
            .filter_map(|(p, amount)| match *amount {
                Amount::Rest { slice, from: f, .. } if f == from => {
                    Some((p.clone(), Amount::Rest { slice, from, taken: false }))
                }
                _ => None,
            })
            .collect();
        self.forget_local(from);
        self.room.extend(next);
    }

    /// Forgets the facts about the arrays at the places `concerned` holds for.
    fn forget(&mut self, concerned: impl Fn(&Place) -> bool) {
        self.room.retain(|(p, _)| !concerned(p));
        self.flags.retain(|(_, fact)| !matches!(fact, Fact::Room(p, _) if concerned(p)));
    }

    /// Forgets the facts about the value of the local `l`.
    fn forget_local(&mut self, l: Local) {
        self.room.retain(|(_, amount)| !amount.uses(l));
        self.below.retain(|(index, slice)| *index != l && *slice != l);
        self.lengths.retain(|(length, slice)| *length != l && *slice != l);
        self.flags.retain(|(flag, fact)| *flag != l && !fact.uses(l));
    }

    fn clear(&mut self) {
        *self = Spare::default();
    }

    /// The merge of two paths: what both of them guarantee.
    fn join(&mut self, other: &Spare) -> bool {
        let mut joined = Spare::default();
        for (p, a) in &self.room {
            for amount in other.room.iter().filter(|(q, _)| q == p).filter_map(|(_, b)| a.common(*b)) {
                push_new(&mut joined.room, (p.clone(), amount));
            }
        }
        joined.below = both(&self.below, &other.below);
        joined.lengths = both(&self.lengths, &other.lengths);
        joined.flags = both(&self.flags, &other.flags);
        // (the order of the room facts means nothing)
        let changed = joined.below != self.below
            || joined.lengths != self.lengths
            || joined.flags != self.flags
            || !joined.room.iter().all(|r| self.room.contains(r))
            || !self.room.iter().all(|r| joined.room.contains(r));
        if changed {
            *self = joined;
        }
        changed
    }
}

fn push_new<T: PartialEq>(facts: &mut Vec<T>, fact: T) {
    if !facts.contains(&fact) {
        facts.push(fact);
    }
}

/// The facts of `a` that `b` has as well.
fn both<T: PartialEq + Clone>(a: &[T], b: &[T]) -> Vec<T> {
    a.iter().filter(|fact| b.contains(fact)).cloned().collect()
}

/// The blocks of `body` whose terminator is a `push` that has room: it does not grow the array.
pub(crate) fn reserved_pushes(rel: &TypeRel, body: &Body) -> FxHashSet<usize> {
    let reserves = |t: &TerminatorKind| {
        matches!(t, TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Reserve, .. }, .. })
    };
    if !body.blocks.iter().any(|bb| reserves(&bb.terminator.kind)) {
        return FxHashSet::default();
    }
    let flow = SpareFlow { rel, body, linked: linked_locals(body) };
    let ins = dataflow::forward(body, Spare::default(), &|acc, new| acc.join(new), &|b, s| flow.transfer(b, s));
    let mut out = FxHashSet::default();
    for (b, s) in ins.into_iter().enumerate() {
        let Some(mut s) = s else { continue };
        flow.statements(b, &mut s);
        if let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, .. }, args, .. } =
            &body.blocks[b].terminator.kind
            && args.first().and_then(Operand::place).is_some_and(|p| s.has_room(p))
        {
            out.insert(b);
        }
    }
    out
}

struct SpareFlow<'a, 'r> {
    rel: &'a TypeRel<'r>,
    body: &'a Body,
    /// the locals whose address the body takes, about whose values there are no facts
    linked: FxHashSet<Local>,
}

/// The locals of `body` whose address (or that of a part of them) it takes; only a write to the local itself changes
/// any other one.
fn linked_locals(body: &Body) -> FxHashSet<Local> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    let linked = statements.filter_map(|st| match &st.kind {
        StatementKind::Assign(
            _,
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. },
        ) if place.global.is_none() => Some(place.local),
        _ => None,
    });
    linked.collect()
}

impl SpareFlow<'_, '_> {
    fn transfer(&self, b: usize, s: &Spare) -> Edges<Spare> {
        let mut s = s.clone();
        self.statements(b, &mut s);
        let t = &self.body.blocks[b].terminator.kind;
        match t {
            TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } => {
                let mut taken = s.clone();
                for (_, fact) in s.flags.iter().filter(|(l, _)| c.whole_local() == Some(*l)) {
                    taken.learn(fact);
                }
                vec![(*then, Some(taken)), (*else_, Some(s))]
            }
            TerminatorKind::Call { callee, args, destination, .. } => {
                self.call(&mut s, callee, args, destination);
                dataflow::on_all_edges(t, Some(s))
            }
            _ => dataflow::on_all_edges(t, Some(s)),
        }
    }

    /// The effect of the statements of block `b`.
    fn statements(&self, b: usize, s: &mut Spare) {
        for st in &self.body.blocks[b].statements {
            match &st.kind {
                StatementKind::Assign(dest, rv) => self.assign(s, dest, rv),
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => self.write(s, &Place::local(*l)),
                StatementKind::SetNone(p) | StatementKind::Drop(p) => self.write(s, p),
                StatementKind::Rt(_)
                | StatementKind::EmptyObligation(_)
                | StatementKind::CondObligation(_)
                | StatementKind::Nop
                | StatementKind::OverwriteEnd(_) => {}
                // destructors run code; after a release another thread may push
                StatementKind::DestroyGroup { .. }
                | StatementKind::ReleaseLocks { .. }
                | StatementKind::ReleaseInner { .. } => s.clear(),
            }
        }
    }

    /// The effect of the assignment of `rv` to `dest`.
    fn assign(&self, s: &mut Spare, dest: &Place, rv: &Rvalue) {
        let whole = |op: &Operand| op.place().and_then(Place::whole_local);
        let Some(d) = dest.whole_local() else { return self.write(s, dest) };
        let fact = match rv {
            Rvalue::Binary(BinOp::Add, i, Operand::Const(Const::Int { value: 1, .. }))
            | Rvalue::UncheckedBinary(BinOp::Add, i, Operand::Const(Const::Int { value: 1, .. }))
                if whole(i) == Some(d) && !self.linked.contains(&d) =>
            {
                return s.advance(d);
            }
            // a copy of a flag is a flag
            Rvalue::Use(op) => {
                s.flags.iter().filter(|(l, _)| whole(op) == Some(*l)).map(|(_, fact)| fact.clone()).collect()
            }
            Rvalue::Binary(BinOp::Lt, i, n) => match whole(i).filter(|i| !self.linked.contains(i)) {
                Some(i) => s
                    .lengths
                    .iter()
                    .filter(|(l, _)| whole(n) == Some(*l))
                    .map(|(_, slice)| Fact::Below(i, *slice))
                    .collect(),
                None => Vec::new(),
            },
            _ => Vec::new(),
        };
        self.write(s, dest);
        if self.linked.contains(&d) {
            return;
        }
        s.flags.extend(fact.into_iter().filter(|fact| !fact.uses(d)).map(|fact| (d, fact)));
        if let Rvalue::Len(slice) = rv
            && let Some(slice) = slice.whole_local().filter(|l| !self.linked.contains(l))
            && matches!(self.rel.kind(self.body.local(slice).ty), TyKind::Slice { .. })
        {
            s.lengths.push((d, slice));
        }
    }

    /// The effect of a call of `callee`.
    fn call(&self, s: &mut Spare, callee: &Callee, args: &[Operand], destination: &Place) {
        match callee {
            Callee::Intrinsic { kind: Intrinsic::Reserve, .. } => {
                self.write(s, destination);
                let (Some(d), Some(buffer), Some(count)) = (
                    destination.whole_local().filter(|d| !self.linked.contains(d)),
                    args.first().and_then(Operand::place),
                    args.get(1),
                ) else {
                    return;
                };
                let mut amounts = Vec::new();
                match count {
                    Operand::Const(Const::Int { value, .. }) => amounts.push(Amount::Slots(*value)),
                    Operand::Const(_) => {}
                    Operand::Copy(n) | Operand::Move(n) => {
                        let slices = s.lengths.iter().filter(|(l, _)| n.whole_local() == Some(*l));
                        amounts.extend(slices.map(|(_, slice)| Amount::Elements(*slice)));
                    }
                }
                s.flags.extend(amounts.into_iter().map(|n| (d, Fact::Room(buffer.clone(), n))));
            }
            // a push takes one slot of whatever array it is
            Callee::Intrinsic { kind: Intrinsic::Push, .. } => {
                s.take_slots();
                self.write(s, destination);
            }
            Callee::Intrinsic { kind: Intrinsic::Pop, .. } => self.write(s, destination),
            _ if callee.keeps_facts() => self.write(s, destination),
            _ => s.clear(),
        }
    }

    /// A write to `p`: forgets the facts about the arrays it may replace, and the flags in its local.
    fn write(&self, s: &mut Spare, p: &Place) {
        s.forget(|buffer| self.may_replace(p, buffer));
        if p.global.is_none() {
            s.forget_local(p.local);
        }
    }

    /// Whether a write to `p` may replace the growable array at `buffer` (or change its storage), or make the place
    /// name another one, as a write to `k` does with `arrays[k]`. A place is in the frame of its local if it is reached
    /// by fields and payloads only; a dereference or an element may lead anywhere.
    fn may_replace(&self, p: &Place, buffer: &Place) -> bool {
        let in_frame = |q: &Place| {
            q.global.is_none()
                && q.projection
                    .iter()
                    .all(|x| matches!(x, Projection::Field(_) | Projection::Payload | Projection::Downcast(_)))
        };
        if !in_frame(p) || buffer.uses_local(p.local) {
            return true;
        }
        if in_frame(buffer) {
            return false;
        }
        // the array lies outside the frame of its place's local: it may lie in the storage of `p`'s local
        let locals = &self.body.locals;
        match (self.rel.place_ty(locals, buffer), self.rel.place_ty(locals, &Place::local(p.local))) {
            (Some(array), Some(written)) => array == written || self.rel.may_lie_in(array, written),
            _ => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::datastructures::dependencies::Dependencies;
    use crate::datastructures::ir::mir::BlockId;
    use crate::driver::{Checked, Options, check};
    use crate::passes::mir_build::TyCx;
    use crate::passes::resolver::Overlay;

    fn calls(t: &TerminatorKind, intrinsic: Intrinsic) -> bool {
        matches!(t, TerminatorKind::Call { callee: Callee::Intrinsic { kind, .. }, .. } if *kind == intrinsic)
    }

    /// The number of pushes of `try_append` that have room, after `change` was made to its body.
    fn reserved_after(change: impl Fn(&mut Body)) -> usize {
        let path = PathBuf::from("test.oof");
        let mut sources = Overlay::default();
        let f = "pub u0 f(&mut [u32] v, []u32 s) !HeapErr { v.try_append(s)! }";
        sources.set(path.clone(), format!("use std.mem::{{ HeapErr }}\n{f}\nu8 main() {{ 0 }}\n"));
        let checked = check(&path, &Dependencies::default(), &sources, Options::default());
        let Checked { program, typed, mir, .. } = checked.unwrap_or_else(|_| panic!("the program has errors"));
        let body =
            mir.bodies.values().find(|b| b.blocks.iter().any(|bb| calls(&bb.terminator.kind, Intrinsic::Reserve)));
        let mut body = body.expect("`try_append`, which makes room").clone();
        change(&mut body);
        reserved_pushes(&TypeRel::new(&TyCx::new(&program, &typed)), &body).len()
    }

    /// Makes `change` to every value that the body assigns.
    fn values(body: &mut Body, change: impl Fn(&mut Rvalue)) {
        for statement in body.blocks.iter_mut().flat_map(|bb| &mut bb.statements) {
            if let StatementKind::Assign(_, value) = &mut statement.kind {
                change(value);
            }
        }
    }

    #[test]
    fn the_pushes_of_a_loop_have_the_room_made_for_all() {
        assert_eq!(reserved_after(|_| {}), 1);
    }

    #[test]
    fn a_loop_with_one_push_too_many_may_grow_the_array() {
        let one_more = |value: &mut Rvalue| {
            if let Rvalue::Binary(op @ BinOp::Lt, ..) = value {
                *op = BinOp::Le;
            }
        };
        assert_eq!(reserved_after(|body| values(body, one_more)), 0);
    }

    #[test]
    fn a_counter_that_stays_takes_more_slots_than_there_are() {
        let no_step = |value: &mut Rvalue| {
            if let Rvalue::UncheckedBinary(BinOp::Add, counter, _) = value {
                *value = Rvalue::Use(counter.clone());
            }
        };
        assert_eq!(reserved_after(|body| values(body, no_step)), 0);
    }

    #[test]
    fn a_place_with_another_index_is_another_array() {
        let indexed = |body: &mut Body| {
            let steps = |st: &StatementKind| match st {
                StatementKind::Assign(p, Rvalue::UncheckedBinary(BinOp::Add, ..)) => p.whole_local(),
                _ => None,
            };
            let counter = body.blocks.iter().flat_map(|bb| &bb.statements).find_map(|st| steps(&st.kind));
            let index = Projection::Index(counter.expect("the counter of the loop"));
            for bb in &mut body.blocks {
                if (calls(&bb.terminator.kind, Intrinsic::Reserve) || calls(&bb.terminator.kind, Intrinsic::Push))
                    && let TerminatorKind::Call { args, .. } = &mut bb.terminator.kind
                    && let Operand::Copy(array) | Operand::Move(array) = &mut args[0]
                {
                    array.projection.push(index.clone());
                }
            }
        };
        assert_eq!(reserved_after(indexed), 0);
    }

    #[test]
    fn a_second_push_in_the_iteration_may_grow_the_array() {
        let twice = |body: &mut Body| {
            let first = body.blocks.iter().position(|bb| calls(&bb.terminator.kind, Intrinsic::Push)).expect("a push");
            let mut second = body.blocks[first].clone();
            second.statements.clear();
            let id = BlockId(body.blocks.len() as u32);
            body.blocks.push(second);
            let TerminatorKind::Call { target, .. } = &mut body.blocks[first].terminator.kind else { unreachable!() };
            *target = id;
        };
        // (the second one takes the slot of the next iteration, whose first push then has none)
        assert_eq!(reserved_after(twice), 0);
    }
}
