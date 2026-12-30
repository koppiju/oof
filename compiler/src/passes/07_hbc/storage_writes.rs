//! Which storage a statement or a call may write, by place.
//!
//! The write summaries ([`super::writes`]) tell the types of the values a function may overwrite. That is not enough
//! where one value has to stay as it is while others next to it change: `h.count += 1` may overwrite any `i64`. Here
//! a write is known by the part of the value it writes ([`Storage`]: *the field `count` of an `H`*). The question is
//! always whether something may write one of a few given places ([`Kept`]). It is answered on demand: nothing is
//! computed for functions no such question arrives at.
//!
//! **What keeps a place.** The value at a place changes if its storage is written, and the place names other storage
//! if a pointer on the way to it is written: an owner, a link, a slice, the handle of a growable array, or a variable
//! that is an index. [`Kept`] lists all of them. (If the object that a pointer on the way leads to is destroyed, then
//! its owner was written, or a link to it is left, which the lifetime check of the destruction finds.)
//!
//! **What writes.** The matches over statements, runtime operations, terminators and intrinsics list all cases, so a
//! new one has to be judged here. A write is
//! - an assignment, a move out of a place, `none`, and the destruction of a value, unless the value has only links to
//!   release;
//! - `push`, `pop` and making room in a growable array: they write its handle. (An element that `pop` removes is
//!   reached through the handle.)
//! - `replace` and `swap`: the targets of their links;
//! - a call: whatever the called function and all functions it calls write, the destructors a destruction runs included
//!   (those of everything the value owns), and the targets of a call through a function pointer that direct calls
//!   replace ([`super::targets::direct_targets`]). All of them are looked at, without a limit;
//! - a foreign function and a write through a raw pointer: every value whose address the program makes a raw pointer
//!   ([`foreign_effects`]).
//!
//! Everything else may write **all** storage that others reach: starting a task or waiting for one, taking and
//! releasing locks (after which the writes of other threads are visible), `cix` operations with effects, and other
//! calls through function pointers. Others reach a variable only if a link, a slice or a raw address is taken of it
//! anywhere in the body, or if it is `sync`; they reach globals and what lies behind pointers.

use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

use self::storage::{Base, Storage, similar};
use super::summaries::destroyed_values;
use super::targets::{DirectTargets, direct_targets};
use super::types::TypeRel;
use super::writes::{Writes, foreign_effects};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BlockId, Body, Callee, Local, Operand, Place, Projection, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::SingleAssignments;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

mod storage;

/// The writes of a program (see the module documentation).
pub(crate) struct StorageWrites<'r> {
    rel: &'r TypeRel<'r>,
    bodies: &'r FxHashMap<DefId, Body>,
    /// the types of the values that foreign code and writes through raw pointers may change
    foreign: OnceCell<Writes>,
    /// the functions that foreign code may call
    callbacks: OnceCell<Vec<DefId>>,
    targets: OnceCell<DirectTargets>,
    /// what each function does itself, without the functions it calls
    functions: RefCell<FxHashMap<DefId, Rc<Effects>>>,
}

/// What a statement, a terminator or a function does itself.
#[derive(Default)]
struct Effects {
    writes: Vec<Storage>,
    /// the variables it writes a part of that has no known type
    untyped: Vec<Local>,
    /// it writes through a raw pointer, or is a foreign function
    foreign: bool,
    /// it may write everything others reach
    everything: bool,
    calls: Vec<DefId>,
}

/// The places of a body that must not be written, with all that decides which storage they name.
pub(crate) struct Kept {
    parts: Vec<Storage>,
    /// the variables a place lies in whose type is not known
    untyped: Vec<Local>,
    /// a place is reached through a raw pointer, or its type is not known: it may be any storage others reach
    unknown: bool,
    /// the functions found to write none of the places
    harmless: RefCell<FxHashSet<DefId>>,
}

/// A body whose statements are asked about.
pub(crate) struct BodyWrites<'r> {
    program: &'r StorageWrites<'r>,
    def: DefId,
    body: &'r Body,
    links: SingleAssignments<'r>,
    /// the locals that are written or read through links too
    linked: FxHashSet<Local>,
}

impl<'r> StorageWrites<'r> {
    pub fn new(rel: &'r TypeRel<'r>, bodies: &'r FxHashMap<DefId, Body>) -> StorageWrites<'r> {
        StorageWrites {
            rel,
            bodies,
            foreign: OnceCell::new(),
            callbacks: OnceCell::new(),
            targets: OnceCell::new(),
            functions: RefCell::default(),
        }
    }

    pub fn body(&'r self, def: DefId) -> BodyWrites<'r> {
        let body = &self.bodies[&def];
        let sync = body.locals.iter().enumerate().filter(|(_, d)| d.sync).map(|(i, _)| Local(i as u32));
        let linked = self.rel.addressed_locals(body).into_iter().chain(sync).collect();
        BodyWrites { program: self, def, body, links: SingleAssignments::new(body), linked }
    }

    fn foreign(&self) -> &Writes {
        self.foreign.get_or_init(|| foreign_effects(self.rel, self.bodies))
    }

    /// What the function `f` does itself. Its own variables are none of its callers' storage; the storage behind
    /// pointers counts, also where it is the function's own.
    fn function(&self, f: DefId) -> Rc<Effects> {
        if let Some(known) = self.functions.borrow().get(&f) {
            return known.clone();
        }
        let mut out = Effects::default();
        if self.bodies.contains_key(&f) {
            let body = self.body(f);
            for (b, block) in body.body.blocks.iter().enumerate() {
                block.statements.iter().for_each(|st| body.statement(&st.kind, &mut out));
                body.terminator(BlockId(b as u32), &mut out);
            }
            out.writes.retain(|s| !matches!(s.base, Base::Local(_)));
            out.untyped.clear();
            let mut seen = FxHashSet::default();
            out.writes.retain(|s| seen.insert(s.clone()));
            out.calls.sort_unstable();
            out.calls.dedup();
        } else if self.rel.tcx.typed.fns.get(&f).is_some_and(|sig| sig.is_extern) {
            let callbacks = || self.rel.called_indirectly(self.bodies).into_iter().collect();
            out.foreign = true;
            out.calls.extend(self.callbacks.get_or_init(callbacks));
        } else {
            out.everything = true;
        }
        let out = Rc::new(out);
        self.functions.borrow_mut().insert(f, out.clone());
        out
    }
}

impl<'r> BodyWrites<'r> {
    /// The places `places` with all that decides which storage they name.
    pub fn kept(&self, places: &[Place]) -> Kept {
        let rel = self.program.rel;
        let locals = &self.body.locals;
        let mut kept = Kept { parts: Vec::new(), untyped: Vec::new(), unknown: false, harmless: RefCell::default() };
        let mut keep = |p: &Place| match Storage::of(rel, locals, p, Some(&self.links)) {
            Some(s) if !kept.parts.contains(&s) => kept.parts.push(s),
            Some(_) => {}
            None => {
                kept.untyped.extend(variable_of(p));
                kept.unknown = true;
            }
        };
        let mut raw = false;
        for place in places {
            let place = rel.tcx.explicit_derefs(locals, place);
            keep(&place);
            for (k, step) in place.projection.iter().enumerate() {
                match step {
                    // the pointer that is followed here
                    Projection::Deref => keep(&Place { projection: place.projection[..k].to_vec(), ..place.clone() }),
                    Projection::Index(index) => keep(&Place::local(*index)),
                    _ => {}
                }
            }
            // a test of a sequence reads its elements
            if let Some(TyKind::Slice { .. } | TyKind::Buffer(_)) = rel.place_ty(locals, &place).map(|t| rel.kind(t)) {
                keep(&place.project(Projection::Deref));
            }
            raw |= rel.through_raw_pointer(locals, &place);
        }
        kept.unknown |= raw;
        kept
    }

    /// Whether the statement may write one of the places.
    pub fn statement_writes(&self, st: &StatementKind, kept: &Kept) -> bool {
        let mut effects = Effects::default();
        self.statement(st, &mut effects);
        self.write(effects, kept)
    }

    /// Whether the terminator of `block` may write one of the places.
    pub fn terminator_writes(&self, block: BlockId, kept: &Kept) -> bool {
        let mut effects = Effects::default();
        self.terminator(block, &mut effects);
        self.write(effects, kept)
    }

    /// Whether the effects, with those of all functions called, write one of the places.
    fn write(&self, effects: Effects, kept: &Kept) -> bool {
        if self.hits(&effects, kept) {
            return true;
        }
        let mut work = effects.calls;
        while let Some(f) = work.pop() {
            if !kept.harmless.borrow_mut().insert(f) {
                continue;
            }
            let effects = self.program.function(f);
            if self.hits(&effects, kept) {
                // (the functions seen on the way call this one: none of them is known to be harmless)
                kept.harmless.borrow_mut().clear();
                return true;
            }
            work.extend(&effects.calls);
        }
        false
    }

    /// Whether the effects themselves write one of the places.
    fn hits(&self, effects: &Effects, kept: &Kept) -> bool {
        let others = |s: &Storage| self.reached_by_others(s);
        if effects.everything && (kept.unknown || kept.parts.iter().any(others)) {
            return true;
        }
        if effects.foreign {
            let foreign = self.program.foreign();
            let written = |s: &Storage| foreign.values.iter().any(|t| self.overlap(&Storage::behind(*t), s));
            if kept.unknown || kept.parts.iter().any(|s| others(s) && (foreign.values_any || written(s))) {
                return true;
            }
        }
        let within = |s: &Storage, locals: &[Local]| locals.iter().any(|l| s.base == Base::Local(*l));
        if effects.untyped.iter().any(|l| kept.untyped.contains(l))
            || kept.parts.iter().any(|s| within(s, &effects.untyped))
            || effects.writes.iter().any(|w| within(w, &kept.untyped))
        {
            return true;
        }
        let written = |w: &Storage| (kept.unknown && others(w)) || kept.parts.iter().any(|s| self.overlap(w, s));
        effects.writes.iter().any(written)
    }

    /// Whether the two may have storage in common, for places of this body and what the functions it calls write.
    fn overlap(&self, a: &Storage, b: &Storage) -> bool {
        let direct = a.base != Base::Behind && b.base != Base::Behind;
        (direct || (self.reached_by_others(a) && self.reached_by_others(b))) && a.may_overlap(self.program.rel, b)
    }

    /// Whether the storage is reached through pointers too, or by its name in other functions.
    fn reached_by_others(&self, s: &Storage) -> bool {
        match s.base {
            Base::Local(l) => self.linked.contains(&l),
            Base::Global(_) | Base::Behind => true,
        }
    }

    /// Adds what the statement does itself.
    fn statement(&self, st: &StatementKind, out: &mut Effects) {
        match st {
            StatementKind::Assign(dest, value) => {
                self.write_place(dest, out);
                // (evaluating an operation writes nothing else)
                value.operands().into_iter().for_each(|o| self.operand(o, out));
            }
            StatementKind::SetNone(place) => self.write_place(place, out),
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => {
                destroyed_values(st).into_iter().for_each(|place| self.destroy(place, out));
            }
            // the storage of a local begins or ends: it has no value before and after
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => self.write_place(&Place::local(*l), out),
            StatementKind::Rt(op) => self.runtime_operation(&op.kind, out),
            // other threads may write what the lock protected
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => out.everything = true,
            // (the values that an assignment replaced are destroyed by statements of their own)
            StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop
            | StatementKind::OverwriteEnd(_) => {}
        }
    }

    fn runtime_operation(&self, op: &RtOpKind, out: &mut Effects) {
        match op {
            // the writes of other threads become visible
            RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => {
                out.everything = true;
            }
            // they read and write only the metadata next to the values, or end the program
            RtOpKind::Retain { .. }
            | RtOpKind::Release { .. }
            | RtOpKind::Replace { .. }
            | RtOpKind::Expose { .. }
            | RtOpKind::CheckUnlinked { .. }
            | RtOpKind::CheckIsolated { .. }
            | RtOpKind::CheckBufferUnlinked { .. }
            | RtOpKind::CheckNotFrozen { .. }
            | RtOpKind::EnterView { .. }
            | RtOpKind::ExitView { .. }
            | RtOpKind::CheckAccess { .. }
            | RtOpKind::SetParent { .. }
            | RtOpKind::CheckNotAncestor { .. }
            | RtOpKind::CheckBounds { .. }
            | RtOpKind::CheckNoLocksHeld
            | RtOpKind::CheckLockOrder { .. }
            | RtOpKind::CheckOpenedRoot { .. }
            | RtOpKind::CheckOpenedElement { .. }
            | RtOpKind::CheckDistinctLocks { .. }
            | RtOpKind::FailAssumption { .. }
            | RtOpKind::FailPrecondition { .. }
            | RtOpKind::FailUnreachable { .. }
            | RtOpKind::CheckMeasure { .. } => {}
        }
    }

    /// Adds what the terminator of `block` does itself, and the functions it calls.
    fn terminator(&self, block: BlockId, out: &mut Effects) {
        match &self.body.blocks[block.0 as usize].terminator.kind {
            TerminatorKind::Goto(_)
            | TerminatorKind::Return
            | TerminatorKind::Panic(_)
            | TerminatorKind::PanicError { .. }
            | TerminatorKind::Unreachable => {}
            TerminatorKind::If { cond: value, .. } | TerminatorKind::Switch { value, .. } => self.operand(value, out),
            TerminatorKind::Call { callee, args, destination, target: _, lent: _ } => {
                args.iter().for_each(|a| self.operand(a, out));
                self.write_place(destination, out);
                match callee {
                    Callee::Fn(f) => out.calls.push(*f),
                    Callee::Indirect(_) => {
                        let program = self.program;
                        let targets = program.targets.get_or_init(|| direct_targets(program.rel, program.bodies));
                        match targets.get(&(self.def, block)) {
                            Some(known) => out.calls.extend(known),
                            None => out.everything = true,
                        }
                    }
                    Callee::Spawn(_) => out.everything = true,
                    Callee::Intrinsic { kind, .. } => self.intrinsic(*kind, args, out),
                }
            }
        }
    }

    fn intrinsic(&self, kind: Intrinsic, args: &[Operand], out: &mut Effects) {
        match kind {
            Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve | Intrinsic::Replace => {
                self.write_target(args.first(), out);
            }
            Intrinsic::Swap => args.iter().for_each(|a| self.write_target(Some(a), out)),
            Intrinsic::Cix(call) => out.everything |= !call.op.is_pure(),
            // the task has written what it could reach
            Intrinsic::Join | Intrinsic::Cancel => out.everything = true,
            Intrinsic::Println
            | Intrinsic::Print
            | Intrinsic::Ignore
            | Intrinsic::Len
            | Intrinsic::Cancelled
            | Intrinsic::Unlinked
            | Intrinsic::Owns
            | Intrinsic::Unviewed
            | Intrinsic::Unlocked
            // (lowering replaces it by statements)
            | Intrinsic::InPlace(_) => {}
        }
    }

    /// Adds the write of the place that the argument `link` of an intrinsic links to, or names itself.
    fn write_target(&self, link: Option<&Operand>, out: &mut Effects) {
        let Some(place) = link.and_then(Operand::place) else {
            out.everything = true;
            return;
        };
        match self.program.rel.place_ty(&self.body.locals, place).map(|t| self.program.rel.kind(t)) {
            Some(TyKind::Link { .. }) => self.write_place(&place.project(Projection::Deref), out),
            _ => self.write_place(place, out),
        }
    }

    /// A value moved out of its place leaves the place without it.
    fn operand(&self, o: &Operand, out: &mut Effects) {
        if let Operand::Move(place) = o {
            self.write_place(place, out);
        }
    }

    fn write_place(&self, place: &Place, out: &mut Effects) {
        out.foreign |= self.program.rel.through_raw_pointer(&self.body.locals, place);
        match Storage::of(self.program.rel, &self.body.locals, place, Some(&self.links)) {
            Some(s) => out.writes.push(s),
            None => {
                out.untyped.extend(variable_of(place));
                out.everything = true;
            }
        }
    }

    /// Adds the destruction of the value at `place`: it runs the destructors of the value and of everything it owns.
    /// The end of a value that has only links to release changes nothing.
    fn destroy(&self, place: &Place, out: &mut Effects) {
        let rel = self.program.rel;
        let Some(ty) = rel.place_ty(&self.body.locals, place) else {
            out.everything = true;
            return self.write_place(place, out);
        };
        out.calls.extend(rel.destructors(ty));
        if !rel.tcx.destroys_only_links(ty) {
            self.write_place(place, out);
        }
    }
}

/// The variable that `place` is a part of, if it is not reached through a pointer or a global.
fn variable_of(place: &Place) -> Option<Local> {
    (place.global.is_none() && !place.projection.contains(&Projection::Deref)).then_some(place.local)
}

impl TypeRel<'_> {
    /// Whether a value of type `t` stores one of a type like `part` inline, in a part of it.
    fn stores_similar(&self, t: TyId, part: TyId) -> bool {
        let mut seen = FxHashSet::default();
        let mut work = self.tcx.children(t, false);
        while let Some(t) = work.pop() {
            if similar(self, t, part) {
                return true;
            }
            if seen.insert(t) {
                work.extend(self.tcx.children(t, false));
            }
        }
        false
    }
}
