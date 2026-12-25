//! Call-through execution: the body the window check ([`super::window`]) executes for a function is the function's
//! own body with a copy of each small callee behind the call, so that the state of the caller's window lives on
//! through the call instead of ending there.
//!
//! A call that is executed through stays a sync point: the invariants and the entry facts of the callee are checked
//! at the call as before (the callee's own check starts from them), and no proof is taken from the copy (its
//! destruction checks are judged in the callee's own windows). What changes is what the caller knows afterwards: not
//! "the invariants and the facts about the result", but the state the callee's statements leave. A copy is a part of
//! the caller's body like any other: its loop heads, calls and destructor runs are sync points of their own.
//!
//! The exception: a callee every call of which is executed through ([`super::inlined_callees`]) has no window of its
//! own. Its calls are no sync points, and its destruction checks are judged in its copies, each in the state of its
//! caller ([`Through::copied_from`]; a check is proven if it is proven in every copy).

use std::collections::{BTreeMap, HashMap};

use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, Operand, PartialMember, Place, Projection, RETURN_PLACE, RtOpKind, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::dataflow::loop_heads;

/// The blocks a callee may have to be executed through, and the blocks all copies in one body may add.
const MAX_CALLEE_BLOCKS: usize = 24;
const MAX_ADDED_BLOCKS: usize = 160;
/// How many calls deep callees are executed through.
const MAX_DEPTH: usize = 3;

/// A body as the window check executes it.
pub(super) struct Through {
    /// the function's body, followed by the copies of the callees (their locals behind its locals)
    pub body: Body,
    /// for the calls that are executed through, by their block: the block the copy starts with
    pub calls: BTreeMap<usize, usize>,
    /// for every block of a copy, the function it is a block of (the innermost callee); `None` for the body's own
    /// blocks
    pub copied_from: Vec<Option<DefId>>,
}

impl Through {
    /// The body as it is, with every call a window end.
    pub(super) fn plain(body: &Body) -> Through {
        Through { body: body.clone(), calls: BTreeMap::new(), copied_from: vec![None; body.blocks.len()] }
    }

    /// The body with a copy of every callee that can be executed through ([`fits`]); the copies are those of the
    /// callees' bodies as they are executed themselves, a few calls deep.
    pub(super) fn of(body: &Body, bodies: &HashMap<DefId, Body>) -> Through {
        Through::nested(body, bodies, &mut vec![body.owner])
    }

    /// [`Through::of`] for a body that is reached through the calls of `stack` (which ends with its function).
    fn nested(body: &Body, bodies: &HashMap<DefId, Body>, stack: &mut Vec<DefId>) -> Through {
        let mut out = Through::plain(body);
        let own_blocks = body.blocks.len();
        for b in 0..own_blocks {
            let TerminatorKind::Call { callee: Callee::Fn(f), args, destination, target, .. } = &body.blocks[b].terminator.kind
            else {
                continue;
            };
            let Some(callee) = bodies.get(f).filter(|c| !stack.contains(f) && stack.len() <= MAX_DEPTH && fits(c)) else {
                continue;
            };
            stack.push(*f);
            let callee = Through::nested(callee, bodies, stack);
            stack.pop();
            let added = out.body.blocks.len() - own_blocks + callee.body.blocks.len();
            if args.len() != callee.body.arg_count || added > MAX_ADDED_BLOCKS {
                continue;
            }
            let entry = out.splice(&callee, args, destination, *target, &body.blocks[b].terminator);
            out.calls.insert(b, entry);
        }
        out
    }

    /// Appends a copy of `callee` that starts by taking the arguments and ends by storing the result and going on
    /// at `target`. Returns its first block.
    fn splice(&mut self, callee: &Through, args: &[Operand], destination: &Place, target: BlockId, call: &Terminator) -> usize {
        let locals = self.body.locals.len() as u32;
        // the first block of the copy takes the arguments; the callee's blocks follow it
        let entry = self.body.blocks.len();
        let blocks = entry as u32 + 1;
        let map = Map { locals, blocks };
        self.calls.extend(callee.calls.iter().map(|(call, copy)| (call + blocks as usize, copy + blocks as usize)));
        let owner = callee.body.owner;
        self.copied_from.push(Some(owner));
        self.copied_from.extend(callee.copied_from.iter().map(|from| from.or(Some(owner))));
        let callee = &callee.body;
        self.body.locals.extend(callee.locals.iter().cloned());
        let statement = |kind: StatementKind| Statement { kind, origin: call.origin };
        let take = |(i, a): (usize, &Operand)| {
            statement(StatementKind::Assign(Place::local(Local(locals + i as u32 + 1)), Rvalue::Use(a.clone())))
        };
        self.body.blocks.push(BasicBlock {
            statements: args.iter().enumerate().map(take).collect(),
            terminator: Terminator { kind: TerminatorKind::Goto(BlockId(blocks)), origin: call.origin },
        });
        for bb in &callee.blocks {
            let mut statements: Vec<Statement> = bb.statements.iter().map(|st| map.statement(st)).collect();
            let kind = match &bb.terminator.kind {
                TerminatorKind::Return => {
                    let result = Place::local(map.local(RETURN_PLACE));
                    statements.push(statement(StatementKind::Assign(destination.clone(), Rvalue::Use(Operand::Move(result)))));
                    // the frame of the callee is gone
                    let dead = (0..callee.locals.len() as u32).map(|l| statement(StatementKind::StorageDead(map.local(Local(l)))));
                    statements.extend(dead);
                    TerminatorKind::Goto(target)
                }
                other => map.terminator(other),
            };
            self.body.blocks.push(BasicBlock { statements, terminator: Terminator { kind, origin: bb.terminator.origin } });
        }
        entry
    }
}

/// Whether the callee can be executed through: it is small, has no loop (a loop head ends the window anyway), and
/// uses nothing whose copy would not mean the same in the caller.
fn fits(callee: &Body) -> bool {
    let plain = |st: &Statement| match &st.kind {
        StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => false,
        StatementKind::DestroyGroup { partial, .. } => !partial.iter().any(|m| matches!(m.1, PartialMember::Destructor(_))),
        _ => true,
    };
    let known = |t: &TerminatorKind| !matches!(t, TerminatorKind::Call { callee: Callee::Spawn(_) | Callee::Indirect(_), .. });
    callee.blocks.len() <= MAX_CALLEE_BLOCKS
        && callee.lenders.is_empty()
        && callee.lending_flags.is_empty()
        && !loop_heads(callee).contains(&true)
        && callee.blocks.iter().all(|bb| bb.statements.iter().all(plain) && known(&bb.terminator.kind))
}

/// The renaming of the locals and blocks of a callee in its copy.
struct Map {
    locals: u32,
    blocks: u32,
}

impl Map {
    fn local(&self, l: Local) -> Local {
        Local(l.0 + self.locals)
    }

    fn block(&self, b: BlockId) -> BlockId {
        BlockId(b.0 + self.blocks)
    }

    fn place(&self, p: &Place) -> Place {
        let index = |x: &Projection| match x {
            Projection::Index(l) => Projection::Index(self.local(*l)),
            other => other.clone(),
        };
        match p.global {
            Some(_) => p.clone(),
            None => Place { local: self.local(p.local), projection: p.projection.iter().map(index).collect(), global: None },
        }
    }

    fn operand(&self, o: &Operand) -> Operand {
        match o {
            Operand::Copy(p) => Operand::Copy(self.place(p)),
            Operand::Move(p) => Operand::Move(self.place(p)),
            Operand::Const(c) => Operand::Const(c.clone()),
        }
    }

    fn rvalue(&self, rv: &Rvalue) -> Rvalue {
        let (o, p) = (|o: &Operand| self.operand(o), |p: &Place| self.place(p));
        match rv {
            Rvalue::Use(x) => Rvalue::Use(o(x)),
            Rvalue::Link { mutable, place } => Rvalue::Link { mutable: *mutable, place: p(place) },
            Rvalue::RawAddr { mutable, place } => Rvalue::RawAddr { mutable: *mutable, place: p(place) },
            Rvalue::Unary(op, x) => Rvalue::Unary(*op, o(x)),
            Rvalue::Binary(op, a, b) => Rvalue::Binary(*op, o(a), o(b)),
            Rvalue::UncheckedBinary(op, a, b) => Rvalue::UncheckedBinary(*op, o(a), o(b)),
            Rvalue::Overflows(op, a, b) => Rvalue::Overflows(*op, o(a), o(b)),
            Rvalue::Cast(x, t) => Rvalue::Cast(o(x), *t),
            Rvalue::Some(x) => Rvalue::Some(o(x)),
            Rvalue::Aggregate(kind, xs) => Rvalue::Aggregate(kind.clone(), xs.iter().map(o).collect()),
            Rvalue::Repeat(x, n) => Rvalue::Repeat(o(x), *n),
            Rvalue::New(x) => Rvalue::New(o(x)),
            Rvalue::NewBuffer => Rvalue::NewBuffer,
            Rvalue::Len(place) => Rvalue::Len(p(place)),
            Rvalue::IsSome(place) => Rvalue::IsSome(p(place)),
            Rvalue::Discriminant(place) => Rvalue::Discriminant(p(place)),
            Rvalue::Failure(x, exit) => Rvalue::Failure(o(x), *exit),
            Rvalue::SliceOf { mutable, place, lo, hi, checked } => {
                Rvalue::SliceOf { mutable: *mutable, place: p(place), lo: o(lo), hi: hi.as_ref().map(o), checked: *checked }
            }
            Rvalue::SizeOf(t) => Rvalue::SizeOf(*t),
        }
    }

    /// The statement in the copy. Instrumentation and obligations are those of the callee: the copy has none, and
    /// its destructions carry no check.
    fn statement(&self, st: &Statement) -> Statement {
        let kind = match &st.kind {
            StatementKind::Assign(dest, rv) => StatementKind::Assign(self.place(dest), self.rvalue(rv)),
            StatementKind::StorageLive(l) => StatementKind::StorageLive(self.local(*l)),
            StatementKind::StorageDead(l) => StatementKind::StorageDead(self.local(*l)),
            StatementKind::SetNone(p) => StatementKind::SetNone(self.place(p)),
            StatementKind::Drop(p) => StatementKind::Drop(self.place(p)),
            StatementKind::DestroyGroup { places, partial, check } => StatementKind::DestroyGroup {
                places: places.iter().map(|p| self.place(p)).collect(),
                partial: partial.clone(),
                // (judged in the copy if the callee has no window of its own, [`Through::copied_from`])
                check: *check,
            },
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckUnlinked { .. }) => StatementKind::Rt(op.clone()),
            StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. }
            | StatementKind::Nop => StatementKind::Nop,
        };
        Statement { kind, origin: st.origin }
    }

    fn terminator(&self, t: &TerminatorKind) -> TerminatorKind {
        match t {
            TerminatorKind::Goto(b) => TerminatorKind::Goto(self.block(*b)),
            TerminatorKind::If { cond, then, else_ } => {
                TerminatorKind::If { cond: self.operand(cond), then: self.block(*then), else_: self.block(*else_) }
            }
            TerminatorKind::Switch { value, targets, otherwise } => TerminatorKind::Switch {
                value: self.operand(value),
                targets: targets.iter().map(|(v, b)| (*v, self.block(*b))).collect(),
                otherwise: self.block(*otherwise),
            },
            TerminatorKind::Call { callee, args, destination, target, lent } => TerminatorKind::Call {
                callee: match callee {
                    Callee::Intrinsic { kind, .. } => Callee::Intrinsic { kind: *kind, site: None },
                    other => other.clone(),
                },
                args: args.iter().map(|a| self.operand(a)).collect(),
                destination: self.place(destination),
                target: self.block(*target),
                lent: lent.clone(),
            },
            TerminatorKind::PanicError { error, call, traced, text } => TerminatorKind::PanicError {
                error: self.operand(error),
                call: call.clone(),
                traced: *traced,
                text: text.as_ref().map(|t| self.operand(t)),
            },
            TerminatorKind::Return | TerminatorKind::Panic(_) | TerminatorKind::Unreachable => t.clone(),
        }
    }
}
