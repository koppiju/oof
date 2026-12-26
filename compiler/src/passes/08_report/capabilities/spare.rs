//! Pushes that cannot grow their array: a `push` onto a growable array that a successful `buffer_reserve` made room
//! for. `try_push` is written so (`if buffer_reserve(this, 1) { this.push(value) }`, D-2026-12-12d): its `push`
//! neither allocates nor panics, and only the fallible growth before it allocates.
//!
//! A forward must-analysis over the body. Its facts are *room* (the array at a place has at least `n` free slots)
//! and *flags* (a `u1` local that is true only if the array at a place got at least `n` free slots: the result of
//! `buffer_reserve`). Branching on a flag gives the room on the `true` edge. A `push` uses one slot of every array
//! (the places of two facts may name the same array); a `pop` or a test only adds room, which the facts may ignore.
//! Anything that may replace an array or run code the analysis does not see ends the facts it may concern: a call
//! (other than printing, a length or a pure `cix` operation), a destruction, a lock release (another thread may then
//! push), and a write to a place that may contain the array. Facts only shrink at a join, so the analysis is a
//! fixpoint over a finite domain.

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::passes::hbc::dataflow::{self, Edges};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashSet;

/// What is known before a statement.
#[derive(Debug, Clone, Default, PartialEq)]
struct Spare {
    /// the array at the place has at least this many free slots
    room: Vec<(Place, u128)>,
    /// the local is `true` only if the array at the place got at least this many free slots
    flags: Vec<(Local, Place, u128)>,
}

impl Spare {
    fn room_of(&self, buffer: &Place) -> u128 {
        self.room.iter().find(|(p, _)| p == buffer).map_or(0, |(_, n)| *n)
    }

    /// Records that the array at `buffer` has at least `n` free slots.
    fn grant(&mut self, buffer: &Place, n: u128) {
        let n = n.max(self.room_of(buffer));
        self.room.retain(|(p, _)| p != buffer);
        self.room.push((buffer.clone(), n));
    }

    /// Forgets the facts about the arrays at the places `concerned` holds for, and the flags held in `local`.
    fn forget(&mut self, concerned: impl Fn(&Place) -> bool, local: Option<Local>) {
        self.room.retain(|(p, _)| !concerned(p));
        self.flags.retain(|(l, p, _)| !concerned(p) && Some(*l) != local);
    }

    fn clear(&mut self) {
        *self = Spare::default();
    }

    /// The merge of two paths: the facts both of them have, with the smaller room.
    fn join(&mut self, other: &Spare) -> bool {
        let room: Vec<(Place, u128)> = self
            .room
            .iter()
            .filter_map(|(p, n)| Some((p.clone(), (*n).min(other.room.iter().find(|(q, _)| q == p)?.1))))
            .collect();
        let flags: Vec<_> = self.flags.iter().filter(|f| other.flags.contains(f)).cloned().collect();
        let joined = Spare { room, flags };
        let changed = joined != *self;
        *self = joined;
        changed
    }
}

/// The blocks of `body` whose terminator is a `push` that has room: it does not grow the array.
pub(crate) fn reserved_pushes(rel: &TypeRel, body: &Body) -> FxHashSet<usize> {
    let reserves = |t: &TerminatorKind| matches!(t, TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Reserve, .. }, .. });
    if !body.blocks.iter().any(|bb| reserves(&bb.terminator.kind)) {
        return FxHashSet::default();
    }
    let flow = SpareFlow { rel, body };
    let ins = dataflow::forward(body, Spare::default(), &|acc, new| acc.join(new), &|b, s| flow.transfer(b, s));
    let mut out = FxHashSet::default();
    for (b, s) in ins.into_iter().enumerate() {
        let Some(mut s) = s else { continue };
        flow.statements(b, &mut s);
        if let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, .. }, args, .. } = &body.blocks[b].terminator.kind
            && args.first().and_then(Operand::place).is_some_and(|p| s.room_of(p) > 0)
        {
            out.insert(b);
        }
    }
    out
}

struct SpareFlow<'a, 'r> {
    rel: &'a TypeRel<'r>,
    body: &'a Body,
}

impl SpareFlow<'_, '_> {
    fn transfer(&self, b: usize, s: &Spare) -> Edges<Spare> {
        let mut s = s.clone();
        self.statements(b, &mut s);
        let t = &self.body.blocks[b].terminator.kind;
        match t {
            TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } => {
                let mut taken = s.clone();
                for (_, p, n) in s.flags.iter().filter(|(l, _, _)| c.whole_local() == Some(*l)) {
                    taken.grant(p, *n);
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
                StatementKind::Assign(dest, rv) => {
                    self.write(s, dest);
                    // a copy of a flag is a flag
                    if let (Some(d), Rvalue::Use(Operand::Copy(src) | Operand::Move(src))) = (dest.whole_local(), rv)
                        && let Some(l) = src.whole_local()
                    {
                        let copied: Vec<_> = s.flags.iter().filter(|(x, _, _)| *x == l).map(|(_, p, n)| (d, p.clone(), *n)).collect();
                        s.flags.extend(copied);
                    }
                }
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => self.write(s, &Place::local(*l)),
                StatementKind::SetNone(p) | StatementKind::Drop(p) => self.write(s, p),
                StatementKind::Rt(_)
                | StatementKind::EmptyObligation(_)
                | StatementKind::CondObligation(_)
                | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
                // destructors run code; after a release another thread may push
                StatementKind::DestroyGroup { .. } | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => {
                    s.clear()
                }
            }
        }
    }

    /// The effect of a call of `callee`.
    fn call(&self, s: &mut Spare, callee: &Callee, args: &[Operand], destination: &Place) {
        match callee {
            Callee::Intrinsic { kind: Intrinsic::Reserve, .. } => {
                self.write(s, destination);
                if let (Some(d), Some(buffer), Some(Operand::Const(Const::Int { value, .. }))) =
                    (destination.whole_local(), args.first().and_then(Operand::place), args.get(1))
                {
                    s.flags.push((d, buffer.clone(), *value));
                }
            }
            // a push takes one slot of whatever array it is
            Callee::Intrinsic { kind: Intrinsic::Push, .. } => {
                s.room = s.room.iter().filter(|(_, n)| *n > 1).map(|(p, n)| (p.clone(), n - 1)).collect();
                s.flags.clear();
                self.write(s, destination);
            }
            Callee::Intrinsic { kind: Intrinsic::Pop, .. } => self.write(s, destination),
            _ if callee.keeps_facts() => self.write(s, destination),
            _ => s.clear(),
        }
    }

    /// A write to `p`: forgets the facts about the arrays it may replace, and the flags in its local.
    fn write(&self, s: &mut Spare, p: &Place) {
        s.forget(|buffer| self.may_replace(p, buffer), p.global.is_none().then_some(p.local));
    }

    /// Whether a write to `p` may replace the growable array at `buffer` (or change its storage). A place is in the
    /// frame of its local if it is reached by fields and payloads only; a dereference or an element may lead anywhere.
    fn may_replace(&self, p: &Place, buffer: &Place) -> bool {
        let in_frame = |q: &Place| {
            q.global.is_none() && q.projection.iter().all(|x| matches!(x, Projection::Field(_) | Projection::Payload | Projection::Downcast(_)))
        };
        if !in_frame(p) || p.local == buffer.local && buffer.global.is_none() {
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
