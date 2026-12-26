//! The definite-initialization analysis: four forward may-analyses over the move paths of a body.
//!
//! The state of every path is a triple of bits: maybe-initialized, maybe-uninitialized and maybe-moved. A path's
//! bits are its "own" state: assigning a path initializes it and all its descendants, moving or destroying it
//! uninitializes them; a path is fully initialized if its own bit and all tracked descendants are set (or, for
//! structs, if every field is tracked and fully initialized). A struct whose fields have all been assigned one by
//! one gets its own bit set when the last one is (it is *constructed*, see [`Analysis::complete`]).
//!
//! A fourth bit per path, maybe-some, records whether an optional may hold a payload: it is cleared by `SetNone`
//! (the payload was moved out), by assigning `none`, and on the `false` edge of a branch on `is_some(p)` — except for
//! optionals that a mutable link may reach (`MovePath::mutably_linked`): they can be filled through the link at any
//! later call, destruction or write through a dereference (e.g. by a callee storing into a `&mut ?*T` parameter, or
//! through a link it stored elsewhere), so they stay maybe-some while initialized. (Refilling them only at such
//! operations gains nearly nothing: one of them almost always follows before the scope exit.)
//!
//! A fifth bit per path, maybe-whole, records whether the path may be *intact*: on some path to the program point its
//! own bit and those of all its descendants are set, nothing has been moved out of it since it was last assigned as a
//! whole (or constructed field by field). Moving or destroying a path clears it for the path, its descendants and its
//! ancestors; initializing a path sets it for the subtree and for every ancestor that may be initialized and all of
//! whose tracked children may be whole (an over-approximation, the safe side for its only use: a linear value whose
//! fields are tracked separately, e.g. because one is read in a condition, must be reported if it may still be intact
//! at a drop site, see `plan`).
//!
//! A sixth bit per path, maybe-refilling, records that the path may be *partially re-initialized*: its value was moved
//! out as a whole, and some of its fields have been assigned since, but not yet all of them (D-2026-12-21f). Once the
//! last field is assigned the path is constructed again ([`Analysis::complete`]) and the bit is cleared; until then,
//! any use of the path (or of a part of it) is an error (`super::diagnostics`), so a value is never used, destroyed
//! or returned with only some of its fields refilled.
//!
//! A seventh bit per path, maybe-in-parts, records that a field of the path may hold a value while the path itself
//! holds none: a variable declared without a value whose fields are assigned one by one, before the last one is.
//!
//! Destroying an optional that is definitely `none` does nothing, so drop planning skips it; in particular an optional
//! of a linear type whose payload has been taken out by a pattern is not destroyed implicitly (book:
//! `ownership/lifecycle.md`, "Destructors"), unless a mutable link may reach it (see above).

use std::collections::{BTreeSet, HashMap};

use super::move_paths::Paths;
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Const, Local, LocalDecl, Operand, Place, Projection, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::{TyCx, successors};

#[derive(Debug, Clone, PartialEq, Eq)]
struct BitSet(Vec<u64>);

impl BitSet {
    fn new(n: usize) -> BitSet {
        BitSet(vec![0; n.div_ceil(64).max(1)])
    }

    fn get(&self, i: usize) -> bool {
        self.0[i / 64] & (1 << (i % 64)) != 0
    }

    fn set(&mut self, i: usize, v: bool) {
        if v {
            self.0[i / 64] |= 1 << (i % 64);
        } else {
            self.0[i / 64] &= !(1 << (i % 64));
        }
    }

    /// `self |= o`; returns whether `self` changed.
    fn union(&mut self, o: &BitSet) -> bool {
        let mut changed = false;
        for (a, b) in self.0.iter_mut().zip(&o.0) {
            let n = *a | *b;
            changed |= n != *a;
            *a = n;
        }
        changed
    }
}

/// The initialization state of all move paths at a program point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct State {
    init: BitSet,
    uninit: BitSet,
    moved: BitSet,
    /// maybe-some: the optional at the path may hold a payload (meaningless for other types)
    some: BitSet,
    /// maybe-whole: the path may be intact (see the module documentation)
    whole: BitSet,
    /// maybe-refilling: the path may be moved out with some of its fields assigned again (see the module
    /// documentation)
    refilling: BitSet,
    /// maybe-in-parts: the path may hold no value although some of its fields do (see the module documentation)
    in_parts: BitSet,
}

impl State {
    fn join(&mut self, o: &State) -> bool {
        let a = self.init.union(&o.init);
        let b = self.uninit.union(&o.uninit);
        let c = self.moved.union(&o.moved);
        let d = self.some.union(&o.some);
        let e = self.whole.union(&o.whole);
        let f = self.refilling.union(&o.refilling);
        let g = self.in_parts.union(&o.in_parts);
        a || b || c || d || e || f || g
    }

    /// Whether path `p` (itself, not its descendants) may be uninitialized.
    pub fn maybe_uninit(&self, p: usize) -> bool {
        self.uninit.get(p)
    }

    /// Whether path `p` (itself) may be initialized.
    pub fn maybe_init(&self, p: usize) -> bool {
        self.init.get(p)
    }

    /// Whether path `p` (itself) may have been moved out.
    pub fn maybe_moved_own(&self, p: usize) -> bool {
        self.moved.get(p)
    }

    /// Whether the optional at path `p` may hold a payload.
    pub fn maybe_some(&self, p: usize) -> bool {
        self.some.get(p)
    }

    /// Whether path `p` may be intact: on some path here, nothing of it has been moved out or destroyed since it was
    /// last initialized as a whole.
    pub fn maybe_whole(&self, p: usize) -> bool {
        self.whole.get(p)
    }

    /// Whether path `p` may have been moved out and then had only some of its fields assigned again.
    pub fn maybe_refilling(&self, p: usize) -> bool {
        self.refilling.get(p)
    }

    /// Whether path `p` may hold no value although some of its fields do.
    pub fn maybe_in_parts(&self, p: usize) -> bool {
        self.in_parts.get(p)
    }

    /// What this state says of the runs in which path `p` itself holds no value, although parts of it may.
    pub fn without_whole(&self, p: usize) -> State {
        let mut s = self.clone();
        s.init.set(p, false);
        s
    }
}

/// How an operation changes the own state of a move path (and of its whole subtree).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Effect {
    Init,
    /// moved out (`moved`), or destroyed / storage ended
    Uninit { moved: bool },
}

/// The move paths of a body with the facts the analysis and elaboration need.
pub(super) struct Analysis<'t, 'a> {
    pub tcx: &'t TyCx<'a>,
    pub paths: Paths,
    /// the locals carrying a header, with the places in their frame storage that links are created to (the
    /// operands of `&place`, slices and raw addresses)
    pub frame_links: HashMap<Local, Vec<Place>>,
    pub arg_count: usize,
    /// the struct or enum whose explicit destructor the body is (see [`super::linearity::explicit_destructor_of`])
    pub explicit_destructor_of: Option<DefId>,
    /// the structs whose implicit destructor may take its receiver apart
    pub unpacked: &'t BTreeSet<DefId>,
}

impl Analysis<'_, '_> {
    fn n(&self) -> usize {
        self.paths.paths.len()
    }

    /// The path of `place` if it is exactly a move path.
    pub fn exact(&self, locals: &[LocalDecl], place: &Place) -> Option<usize> {
        match self.paths.lookup(self.tcx, locals, place) {
            Some((i, true)) => Some(i),
            _ => None,
        }
    }

    /// Whether the local is a parameter.
    pub fn is_arg(&self, l: Local) -> bool {
        l.0 >= 1 && (l.0 as usize) <= self.arg_count
    }

    fn entry_state(&self) -> State {
        let n = self.n();
        let bits = || BitSet::new(n);
        let mut s = State {
            init: bits(),
            uninit: bits(),
            moved: bits(),
            some: bits(),
            whole: bits(),
            refilling: bits(),
            in_parts: bits(),
        };
        for (i, p) in self.paths.paths.iter().enumerate() {
            if self.is_arg(p.local) {
                s.init.set(i, true);
                s.some.set(i, true);
                s.whole.set(i, true);
            } else {
                s.uninit.set(i, true);
            }
        }
        s
    }

    /// Whether path `p` is definitely fully initialized.
    pub fn fully(&self, p: usize, s: &State) -> bool {
        let path = &self.paths.paths[p];
        if !path.children.iter().all(|c| self.fully(*c, s)) {
            return false;
        }
        if !s.uninit.get(p) {
            return true;
        }
        // a struct whose fields are all tracked and initialized is initialized
        if let TyKind::Struct { def, .. } = self.tcx.kind(path.ty)
            && let Some(sig) = self.tcx.typed.structs.get(def)
        {
            return !sig.fields.is_empty()
                && (0..sig.fields.len()).all(|i| self.paths.child(p, &Projection::Field(i as u32)).is_some());
        }
        false
    }

    /// Whether some part of path `p` may be initialized.
    pub fn maybe_any(&self, p: usize, s: &State) -> bool {
        self.paths.paths[p].subtree.iter().any(|q| s.init.get(*q))
    }

    /// Whether some part of path `p` may have been moved out.
    pub fn maybe_moved(&self, p: usize, s: &State) -> bool {
        self.paths.paths[p].subtree.iter().any(|q| s.moved.get(*q))
    }

    /// The effects of a statement on the own state of move paths, in order.
    pub fn statement_effects(&self, locals: &[LocalDecl], st: &StatementKind) -> Vec<(usize, Effect)> {
        let uninit = Effect::Uninit { moved: false };
        let mut out = Vec::new();
        match st {
            StatementKind::Assign(dest, rv) => {
                out.extend(self.moved_operands(locals, rv.operands()));
                out.extend(self.exact(locals, dest).map(|i| (i, Effect::Init)));
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => out.push((self.paths.root(*l), uninit)),
            StatementKind::SetNone(p) => out.extend(self.exact(locals, p).map(|i| (i, Effect::Init))),
            StatementKind::Drop(p) => out.extend(self.exact(locals, p).map(|i| (i, uninit))),
            StatementKind::DestroyGroup { places, .. } => {
                out.extend(places.iter().filter_map(|p| self.exact(locals, p)).map(|i| (i, uninit)))
            }
            // the test of a memory predicate stores its result
            StatementKind::Rt(op) => {
                out.extend(op.test.as_ref().and_then(|p| self.exact(locals, p)).map(|i| (i, Effect::Init)))
            }
            StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. }
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
        }
        out
    }

    /// The effects of the operands a call moves (arguments, then an indirect callee), which take effect before the
    /// call; the destination is initialized when the call returns.
    pub fn call_effects(&self, locals: &[LocalDecl], callee: &Callee, args: &[Operand]) -> Vec<(usize, Effect)> {
        let mut ops: Vec<&Operand> = args.iter().collect();
        if let Callee::Indirect(o) = callee {
            ops.push(o);
        }
        self.moved_operands(locals, ops)
    }

    /// Applies the move of the operand `op` to `s`, if it moves a move path out.
    pub fn apply_move(&self, locals: &[LocalDecl], s: &mut State, op: &Operand) {
        self.apply(s, &self.moved_operands(locals, [op]));
    }

    fn moved_operands<'o>(&self, locals: &[LocalDecl], ops: impl IntoIterator<Item = &'o Operand>) -> Vec<(usize, Effect)> {
        ops.into_iter()
            .filter_map(|o| match o {
                Operand::Move(p) => self.exact(locals, p),
                _ => None,
            })
            .map(|i| (i, Effect::Uninit { moved: true }))
            .collect()
    }

    /// Applies `effects` to `s`; returns the paths that became constructed (see [`Self::complete`]).
    fn apply(&self, s: &mut State, effects: &[(usize, Effect)]) -> Vec<usize> {
        let mut completed = Vec::new();
        for (p, e) in effects {
            for &q in &self.paths.paths[*p].subtree {
                let (init, moved) = match e {
                    Effect::Init => (true, false),
                    Effect::Uninit { moved } => (false, *moved),
                };
                s.init.set(q, init);
                s.uninit.set(q, !init);
                s.moved.set(q, moved);
                s.some.set(q, init);
                s.whole.set(q, init);
                s.refilling.set(q, false);
                s.in_parts.set(q, false);
            }
            match e {
                Effect::Init => {
                    self.refill(*p, s);
                    self.complete(*p, s, &mut completed);
                    self.rejoin(*p, s);
                }
                // whatever was moved out or destroyed was part of every ancestor
                Effect::Uninit { .. } => {
                    let mut ancestor = self.paths.paths[*p].parent;
                    while let Some(a) = ancestor {
                        s.whole.set(a, false);
                        ancestor = self.paths.paths[a].parent;
                    }
                }
            }
        }
        completed
    }

    /// Sets maybe-whole for every ancestor of the just initialized path `p` that may be intact again: it may be
    /// initialized itself and each of its tracked children may be whole (see the module documentation).
    fn rejoin(&self, p: usize, s: &mut State) {
        let mut ancestor = self.paths.paths[p].parent;
        while let Some(a) = ancestor {
            let path = &self.paths.paths[a];
            if !s.init.get(a) || !path.children.iter().all(|c| s.whole.get(*c)) {
                return;
            }
            s.whole.set(a, true);
            ancestor = path.parent;
        }
    }

    /// Marks every ancestor of the just initialized path `p` that may hold no value as being in parts, and one that may
    /// have been moved out as a whole as being refilled: one of its fields has a value (again), see the module
    /// documentation.
    fn refill(&self, p: usize, s: &mut State) {
        let mut ancestor = self.paths.paths[p].parent;
        while let Some(a) = ancestor {
            if s.moved.get(a) {
                s.refilling.set(a, true);
            }
            if s.uninit.get(a) {
                s.in_parts.set(a, true);
            }
            ancestor = self.paths.paths[a].parent;
        }
    }

    /// Sets the own state of every ancestor of the just initialized path `p` that is now definitely fully
    /// initialized although its own bit is not: a struct whose fields have all been assigned one by one. It is
    /// constructed like a struct assigned as a whole, so moving a field out of it later leaves a partially moved
    /// struct whose destructor still runs (book: `hbc/destruction.md`, "Partially moved objects"). The completed
    /// paths are pushed to `out` (their drop flags must be set too).
    fn complete(&self, p: usize, s: &mut State, out: &mut Vec<usize>) {
        let mut ancestor = self.paths.paths[p].parent;
        while let Some(q) = ancestor {
            if !self.fully(q, s) {
                return;
            }
            // one that only had a part moved out has a value itself, but its own ancestors may be waiting for that part
            if s.uninit.get(q) {
                s.init.set(q, true);
                s.uninit.set(q, false);
                s.moved.set(q, false);
                s.some.set(q, true);
                s.refilling.set(q, false);
                s.in_parts.set(q, false);
                out.push(q);
            }
            ancestor = self.paths.paths[q].parent;
        }
    }

    /// Transfer function of a statement; returns the paths that became constructed (see [`Self::complete`]).
    pub fn statement_effect(&self, locals: &[LocalDecl], s: &mut State, st: &StatementKind) -> Vec<usize> {
        let completed = self.apply(s, &self.statement_effects(locals, st));
        if let Some(p) = self.assigned_none(locals, st) {
            self.clear_some(s, p);
        }
        completed
    }

    /// Records that the optional at path `p` is `none`, unless a mutable link may fill it later.
    fn clear_some(&self, s: &mut State, p: usize) {
        if !self.paths.paths[p].mutably_linked {
            s.some.set(p, false);
        }
    }

    /// The path of the optional that `st` sets to `none` (`SetNone`, or an assignment of the constant `none`).
    fn assigned_none(&self, locals: &[LocalDecl], st: &StatementKind) -> Option<usize> {
        match st {
            StatementKind::SetNone(p) | StatementKind::Assign(p, Rvalue::Use(Operand::Const(Const::None { .. }))) => {
                self.exact(locals, p)
            }
            _ => None,
        }
    }

    /// The path of the optional that is `none` on the `false` edge of the branch ending `bb`: the branch is on a
    /// local last assigned `is_some(p)` in the block, and neither `p` nor a path containing it changes after that by
    /// name. A write through a link after the test (`*l = some(..)`) is not looked for here: [`Self::clear_some`] ignores
    /// every optional that a mutable link may reach. The tested local itself is a temporary nothing links to
    /// (`Builder::is_some`).
    fn none_on_false_edge(&self, locals: &[LocalDecl], bb: &BasicBlock) -> Option<usize> {
        let TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), .. } = &bb.terminator.kind else {
            return None;
        };
        let c = c.whole_local()?;
        let assigns_c = |st: &StatementKind| matches!(st, StatementKind::Assign(d, _) if d.whole_local() == Some(c));
        let k = bb.statements.iter().rposition(|st| assigns_c(&st.kind))?;
        let StatementKind::Assign(_, Rvalue::IsSome(tested)) = &bb.statements[k].kind else { return None };
        let p = self.exact(locals, tested)?;
        let changed = bb.statements[k + 1..]
            .iter()
            .flat_map(|st| self.statement_effects(locals, &st.kind))
            .any(|(q, _)| self.paths.paths[q].subtree.contains(&p));
        (!changed).then_some(p)
    }

    /// The states leaving block `bb` along its successor edges, given its out-state `s`.
    fn edge_states(&self, locals: &[LocalDecl], bb: &BasicBlock, s: State) -> Vec<(BlockId, State)> {
        if let TerminatorKind::If { then, else_, .. } = &bb.terminator.kind
            && let Some(p) = self.none_on_false_edge(locals, bb)
        {
            let mut none = s.clone();
            self.clear_some(&mut none, p);
            return vec![(*then, s), (*else_, none)];
        }
        successors(&bb.terminator.kind).map(|b| (b, s.clone())).collect()
    }

    /// Transfer function of a terminator; returns the paths that became constructed (see [`Self::complete`]).
    pub fn terminator_effect(&self, locals: &[LocalDecl], s: &mut State, t: &TerminatorKind) -> Vec<usize> {
        let TerminatorKind::Call { args, destination, callee, .. } = t else { return Vec::new() };
        let mut completed = self.apply(s, &self.call_effects(locals, callee, args));
        if let Some(i) = self.exact(locals, destination) {
            completed.extend(self.apply(s, &[(i, Effect::Init)]));
        }
        completed
    }

    /// The state at the end of block `bb` (after its terminator) whose in-state is `s`.
    pub fn block_exit(&self, locals: &[LocalDecl], bb: &BasicBlock, mut s: State) -> State {
        for st in &bb.statements {
            self.statement_effect(locals, &mut s, &st.kind);
        }
        self.terminator_effect(locals, &mut s, &bb.terminator.kind);
        s
    }

    /// The in-state of every block (`None` for unreachable blocks).
    pub fn fixpoint(&self, body: &Body) -> Vec<Option<State>> {
        let nb = body.blocks.len();
        let mut ins: Vec<Option<State>> = vec![None; nb];
        ins[0] = Some(self.entry_state());
        let mut work: Vec<usize> = vec![0];
        let mut queued = vec![false; nb];
        queued[0] = true;
        while let Some(b) = work.pop() {
            queued[b] = false;
            let bb = &body.blocks[b];
            let s = self.block_exit(&body.locals, bb, ins[b].clone().expect("state"));
            for (succ, out) in self.edge_states(&body.locals, bb, s) {
                let i = succ.0 as usize;
                let changed = match &mut ins[i] {
                    Some(old) => old.join(&out),
                    slot @ None => {
                        *slot = Some(out);
                        true
                    }
                };
                if changed && !queued[i] {
                    queued[i] = true;
                    work.push(i);
                }
            }
        }
        ins
    }
}
