//! The function that evaluates conditions over constants: one case per precondition check, chosen by its parameter
//! (`Host(i)` returns whether the condition of the case `i` holds).
//!
//! A case is a copy of a part of the function with the call: the blocks between the obligation and the branches of its check
//! (`mir_build::lower::precondition_checks`), after the assignments of the values they read. A value is copied only if it
//! is the same in every run of the program ([`Assignments`]), so the case computes what the check would.

use super::super::continuation;
use super::is_fixed;
use crate::datastructures::instrumentation::InstrInfo;
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Const, InstrId, Local, LocalDecl, Operand, Origin, Place, Projection, RETURN_PLACE, RtOp,
    RtOpKind, Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::precondition_checks::checked_obligations;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::{MirOutput, successors};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A variable or constant global that a condition reads, with where it gets its value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct NamedInput {
    pub name: String,
    pub at: (ModuleId, Span),
}

/// Which locals of a body have one value while the program runs: those assigned once, as a whole, that nothing else
/// writes.
pub(super) struct Assignments<'b> {
    body: &'b Body,
    /// the value of the only assignment of a local; `None` for a local that is written in another way as well
    values: FxHashMap<Local, Option<&'b Rvalue>>,
    /// the locals that may change through a link
    linked: FxHashSet<Local>,
}

impl<'b> Assignments<'b> {
    pub(super) fn new(rel: &TypeRel, body: &'b Body) -> Assignments<'b> {
        let mut out = Assignments { body, values: FxHashMap::default(), linked: rel.writable_through_links(body) };
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(place, value) => out.write(place, Some(value)),
                    StatementKind::SetNone(place) => out.write(place, None),
                    StatementKind::Rt(RtOp { test: Some(result), .. }) => out.write(result, None),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
                out.write(destination, None);
            }
        }
        out
    }

    fn write(&mut self, place: &Place, value: Option<&'b Rvalue>) {
        if place.global.is_some() {
            return;
        }
        // (a write through a link in the local does not change the local, but it counts: what the link leads to is part of
        // the values that are copied)
        let value = value.filter(|_| place.projection.is_empty());
        self.values.entry(place.local).and_modify(|v| *v = None).or_insert(value);
    }

    /// The only value of the local `l`, if it has one.
    fn value(&self, l: Local) -> Option<&'b Rvalue> {
        let fixed = l != RETURN_PLACE && !self.body.args().any(|a| a == l) && !self.body.local(l).sync && !self.linked.contains(&l);
        self.values.get(&l).copied().flatten().filter(|_| fixed)
    }
}

/// The function under construction. Its parameter is the number of the case, block 0 branches on it, and the blocks
/// [`Host::HOLDS`] and [`Host::FAILS`] return the answer.
pub(super) struct Host {
    def: DefId,
    locals: Vec<LocalDecl>,
    blocks: Vec<BasicBlock>,
    /// the first block of each case
    cases: Vec<BlockId>,
    /// the instrumentation sites of the copied operations
    sites: Vec<InstrInfo>,
}

impl Host {
    const HOLDS: BlockId = BlockId(1);
    const FAILS: BlockId = BlockId(2);
    const CASE: Local = Local(1);

    pub(super) fn new(def: DefId, typed: &Typed) -> Host {
        let answer = |holds: bool| {
            let value = Rvalue::Use(Operand::Const(Const::Bool(holds)));
            block(vec![StatementKind::Assign(Place::local(RETURN_PLACE), value)], TerminatorKind::Return)
        };
        let locals = vec![temporary(typed.common.bool), temporary(typed.common.usize)];
        let blocks = vec![block(Vec::new(), TerminatorKind::Unreachable), answer(true), answer(false)];
        Host { def, locals, blocks, cases: Vec::new(), sites: Vec::new() }
    }

    /// Adds the condition of the precondition check `check` of the body of `values` as the next case and returns the
    /// variables and globals it reads; `None` if it reads a value that is not constant, or if the functions and globals
    /// it reaches do not run at compile time (`runs`).
    pub(super) fn add_case(
        &mut self,
        rel: &TypeRel,
        mir: &MirOutput,
        values: &Assignments,
        check: InstrId,
        runs: impl FnOnce(&[DefId]) -> bool,
    ) -> Option<Vec<NamedInput>> {
        let before = (self.locals.len(), self.blocks.len(), self.sites.len());
        let mut case = Case {
            host: self,
            rel,
            mir,
            values,
            own: FxHashSet::default(),
            copies: FxHashMap::default(),
            pending: FxHashSet::default(),
            setup: Vec::new(),
            roots: Vec::new(),
            inputs: Vec::new(),
        };
        let entry = case.copy(check).filter(|_| runs(&case.roots));
        let inputs = case.inputs;
        match entry {
            Some(entry) => self.cases.push(entry),
            None => {
                self.locals.truncate(before.0);
                self.blocks.truncate(before.1);
                self.sites.truncate(before.2);
            }
        }
        entry.map(|_| inputs)
    }

    /// The function with its instrumentation sites.
    pub(super) fn finish(mut self) -> (Body, Vec<InstrInfo>) {
        let targets = self.cases.iter().enumerate().map(|(i, b)| (i as u128, *b)).collect();
        let value = Operand::Copy(Place::local(Self::CASE));
        self.blocks[0].terminator.kind = TerminatorKind::Switch { value, targets, otherwise: Self::FAILS };
        (Body::new(self.def, self.locals, 1, self.blocks, NOWHERE), self.sites)
    }

    fn add_local(&mut self, ty: TyId) -> Local {
        self.locals.push(temporary(ty));
        Local(self.locals.len() as u32 - 1)
    }

    /// A site for a copy of the operation of the site `of`.
    fn add_site(&mut self, of: &InstrInfo) -> InstrId {
        let id = InstrId { item: self.def, kind: of.id.kind, ordinal: self.sites.len() as u32 };
        self.sites.push(InstrInfo { id, origin: ORIGIN, related: Vec::new(), ..of.clone() });
        id
    }
}

/// The copy of one check into a case. Every step returns `None` where the check reads something that is not constant or does
/// something that conditions do not.
struct Case<'c, 'b> {
    host: &'c mut Host,
    rel: &'c TypeRel<'c>,
    mir: &'c MirOutput,
    values: &'c Assignments<'b>,
    /// the locals that the blocks of the check write themselves
    own: FxHashSet<Local>,
    /// the copies of the locals
    copies: FxHashMap<Local, Local>,
    /// the locals whose values are being copied
    pending: FxHashSet<Local>,
    /// the assignments of the values that the check reads
    setup: Vec<StatementKind>,
    /// the functions and globals that the case names
    roots: Vec<DefId>,
    inputs: Vec<NamedInput>,
}

impl Case<'_, '_> {
    /// Copies the blocks of the check `check`; returns the first block of the case.
    fn copy(&mut self, check: InstrId) -> Option<BlockId> {
        let body = self.values.body;
        let (obligation, _) = checked_obligations(body).find(|(_, id)| *id == check)?;
        let TerminatorKind::Goto(start) = body.blocks[obligation].terminator.kind else { return None };
        let (holds, fails) = continuation(body, check)?;
        let mut blocks = FxHashMap::from_iter([(holds, Host::HOLDS), (fails, Host::FAILS)]);
        let mut order = Vec::new();
        let mut work = vec![start];
        while let Some(b) = work.pop() {
            if blocks.contains_key(&b) {
                continue;
            }
            blocks.insert(b, BlockId((self.host.blocks.len() + order.len()) as u32));
            order.push(b);
            work.extend(successors(&body.block(b).terminator.kind));
        }
        for b in &order {
            self.own.extend(written(body.block(*b)));
        }
        let mut copied = Vec::new();
        for b in &order {
            let bb = body.block(*b);
            let statements = bb.statements.iter().map(|st| self.statement(&st.kind)).collect::<Option<Vec<_>>>()?;
            copied.push(block(statements, self.terminator(&bb.terminator.kind, &blocks)?));
        }
        self.host.blocks.extend(copied);
        self.host.blocks.push(block(std::mem::take(&mut self.setup), TerminatorKind::Goto(blocks[&start])));
        Some(BlockId(self.host.blocks.len() as u32 - 1))
    }

    fn statement(&mut self, st: &StatementKind) -> Option<StatementKind> {
        Some(match st {
            StatementKind::Assign(place, value) => StatementKind::Assign(self.place(place)?, self.value(value)?),
            StatementKind::StorageLive(l) => StatementKind::StorageLive(self.local(*l)?),
            StatementKind::StorageDead(l) => StatementKind::StorageDead(self.local(*l)?),
            StatementKind::Rt(RtOp { id, kind, test: None }) => {
                let kind = match kind {
                    RtOpKind::Retain { link } => RtOpKind::Retain { link: self.place(link)? },
                    RtOpKind::Release { link } => RtOpKind::Release { link: self.place(link)? },
                    RtOpKind::CheckBounds { index, len } => {
                        RtOpKind::CheckBounds { index: self.operand(index)?, len: self.operand(len)? }
                    }
                    _ => return None,
                };
                let info = &self.mir.instrs[self.mir.instrs.binary_search_by_key(id, |i| i.id).ok()?];
                StatementKind::Rt(RtOp { id: self.host.add_site(info), kind, test: None })
            }
            StatementKind::Nop => StatementKind::Nop,
            _ => return None,
        })
    }

    fn terminator(&mut self, t: &TerminatorKind, blocks: &FxHashMap<BlockId, BlockId>) -> Option<TerminatorKind> {
        if !is_fixed(self.rel, self.values.body, t) {
            return None;
        }
        Some(match t {
            TerminatorKind::Goto(b) => TerminatorKind::Goto(blocks[b]),
            TerminatorKind::If { cond, then, else_ } => {
                TerminatorKind::If { cond: self.operand(cond)?, then: blocks[then], else_: blocks[else_] }
            }
            TerminatorKind::Call { callee, args, destination, target, lent } => {
                match callee {
                    Callee::Fn(f) => self.roots.push(*f),
                    c if c.is_pure_intrinsic() => {}
                    _ => return None,
                }
                TerminatorKind::Call {
                    callee: callee.clone(),
                    args: args.iter().map(|a| self.operand(a)).collect::<Option<_>>()?,
                    destination: self.place(destination)?,
                    target: blocks[target],
                    lent: lent.clone(),
                }
            }
            _ => return None,
        })
    }

    /// The copy of the local `l`: one that the check writes itself, or one with a constant value, which is assigned
    /// before the check.
    fn local(&mut self, l: Local) -> Option<Local> {
        if let Some(copy) = self.copies.get(&l) {
            return Some(*copy);
        }
        let decl = self.values.body.local(l);
        if !self.own.contains(&l) {
            let value = self.values.value(l).filter(|_| self.pending.insert(l))?;
            let value = self.value(value)?;
            let copy = self.host.add_local(decl.ty);
            self.setup.push(StatementKind::Assign(Place::local(copy), value));
            if let Some(name) = decl.written_name() {
                let module = self.rel.tcx.def_module(self.values.body.owner);
                self.inputs.push(NamedInput { name: name.to_string(), at: (module, decl.span) });
            }
            self.copies.insert(l, copy);
            return Some(copy);
        }
        let copy = self.host.add_local(decl.ty);
        self.copies.insert(l, copy);
        Some(copy)
    }

    fn place(&mut self, p: &Place) -> Option<Place> {
        let step = |case: &mut Self, x: &Projection| {
            Some(match x {
                Projection::Index(l) => Projection::Index(case.local(*l)?),
                other => other.clone(),
            })
        };
        let projection = p.projection.iter().map(|x| step(self, x)).collect::<Option<_>>()?;
        let local = match p.global {
            Some(g) => {
                self.global(g);
                p.local
            }
            None => self.local(p.local)?,
        };
        Some(Place { local, projection, global: p.global })
    }

    /// Records that the case reads the global `g`.
    fn global(&mut self, g: DefId) {
        if !self.roots.contains(&g) {
            let def = self.rel.tcx.program.def(g);
            self.roots.push(g);
            self.inputs.push(NamedInput { name: def.name.clone(), at: (def.module, def.span) });
        }
    }

    fn operand(&mut self, o: &Operand) -> Option<Operand> {
        Some(match o {
            Operand::Copy(p) => Operand::Copy(self.place(p)?),
            // (the copied value stays where it is)
            Operand::Move(p) => Operand::Move(self.place(p)?),
            Operand::Const(c) => {
                if let Const::Fn(f) = c {
                    self.roots.push(*f);
                }
                Operand::Const(c.clone())
            }
        })
    }

    fn value(&mut self, rv: &Rvalue) -> Option<Rvalue> {
        Some(match rv {
            Rvalue::Use(o) => Rvalue::Use(self.operand(o)?),
            Rvalue::Link { mutable: false, place } => Rvalue::Link { mutable: false, place: self.place(place)? },
            Rvalue::Unary(op, o) => Rvalue::Unary(*op, self.operand(o)?),
            Rvalue::Binary(op, a, b) => Rvalue::Binary(*op, self.operand(a)?, self.operand(b)?),
            // (the memory behind a raw pointer may be read as another type)
            Rvalue::Cast(_, ty) if matches!(self.rel.tcx.kind(*ty), TyKind::Raw { .. }) => return None,
            Rvalue::Cast(o, ty) => Rvalue::Cast(self.operand(o)?, *ty),
            Rvalue::Some(o) => Rvalue::Some(self.operand(o)?),
            Rvalue::Aggregate(kind, parts) => {
                Rvalue::Aggregate(kind.clone(), parts.iter().map(|o| self.operand(o)).collect::<Option<_>>()?)
            }
            Rvalue::Repeat(o, n) => Rvalue::Repeat(self.operand(o)?, *n),
            Rvalue::Len(place) => Rvalue::Len(self.place(place)?),
            Rvalue::IsSome(place) => Rvalue::IsSome(self.place(place)?),
            Rvalue::SliceOf { mutable: false, place, lo, hi, checked } => Rvalue::SliceOf {
                mutable: false,
                place: self.place(place)?,
                lo: self.operand(lo)?,
                hi: match hi {
                    Some(hi) => Some(self.operand(hi)?),
                    None => None,
                },
                checked: *checked,
            },
            _ => return None,
        })
    }
}

/// The locals that the block writes as a whole.
fn written(bb: &BasicBlock) -> impl Iterator<Item = Local> + '_ {
    let by_statements = bb.statements.iter().filter_map(|st| match &st.kind {
        StatementKind::Assign(p, _) => p.whole_local(),
        _ => None,
    });
    let by_call = match &bb.terminator.kind {
        TerminatorKind::Call { destination, .. } => destination.whole_local(),
        _ => None,
    };
    by_statements.chain(by_call)
}

/// The function stands nowhere in the program.
const NOWHERE: Span = Span { lo: 0, hi: 0 };
const ORIGIN: Origin = Origin { span: NOWHERE, node: NodeId(0), joint_assignment: false };

fn temporary(ty: TyId) -> LocalDecl {
    LocalDecl::temporary(ty, NOWHERE)
}

fn block(statements: Vec<StatementKind>, terminator: TerminatorKind) -> BasicBlock {
    BasicBlock {
        statements: statements.into_iter().map(|kind| Statement { kind, origin: ORIGIN }).collect(),
        terminator: Terminator { kind: terminator, origin: ORIGIN },
    }
}
