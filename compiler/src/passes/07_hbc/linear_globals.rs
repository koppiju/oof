//! Linear globals (book: `items/globals.md`, "Linear globals"): a global of a linear type that can hold nothing
//! (`?T`, `[T]`) must be empty when its thread ends — a static obligation like the emptiness of arrays of linear
//! elements (`emptiness`), checked in every mode.
//!
//! **Obligation points.** The end of `main` for every linear global (all contexts have been joined there: futures
//! are linear and held along the spawn tree); for a `@tls` global also the end of every context body, where the
//! context's thread destroys its instance. Besides, no destructor of another global, which runs after `main`, may
//! write the global.
//!
//! **Facts** (a must analysis of the obligation body): `Empty(g)` holds after `g = none`, `g = new [T]`,
//! `replace(&mut g, none)`, on the `false` edge of a test `g != none` (`is_some`), of `pop` returning `none`, and of a
//! zero test of `g.len` — directly on the global or through a link to it, such as the binding of `lock g as mut v`.
//! It holds at the start if the global's initializer is `none` or `new [T]` and no other initializer may write it.
//! A merged test value (`b := g == none`, the condition of `assume g == none`) carries the fact to its branch
//! (conditional facts).
//!
//! **Invalidation.** Every statement and call that may write the global (`global_writes`: direct writes, mutable
//! links to it, `push`, calls of functions that may write it, also through destructors, started contexts and
//! function pointers) ends its facts. A context runs concurrently from its start until it is joined, so every
//! operation that may join a task — `Future::join`, `Future::cancel`, and calls of functions that may join one,
//! also through destructors and function pointers — counts as a write of every global that some context may write.
//!
//! *Soundness of the end of `main`.* A context writes a global only between its start and its join. Futures are
//! linear (they must be joined or cancelled) and are held only along the spawn tree (no global and no shared-mutable
//! storage holds one), so every context started by `main`, by a function it calls or by another context has been
//! joined, by a join that `main` executes or calls, before `main` ends — a context joins the contexts it starts before
//! it ends itself. After the last operation that may join, no context runs; a fact established there survives to
//! the end of `main` unless `main` itself writes the global. The same holds for an `assume`: it checks the condition
//! at run time, and the fact is ended by the next possible join like any other.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::dataflow::{Edges, forward, on_all_edges};
use super::emptiness::zero_test;
use super::foreign_calls::{ForeignCall, Run, runs};
use super::global_writes::{GlobalWrites, Globals, mutable_links, written_global};
use super::summaries::destroyed_places;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Fact {
    /// the global is `none` or empty
    Empty(DefId),
    /// the local holds a link to the global
    Alias(Local, DefId),
    /// the local holds the result of `pop` on the global
    PopOf(Local, DefId),
    /// the `u1` local holds whether the optional (the global, or a local) is `some`
    IsSome(Local, Holder),
    /// the local holds the length of the global
    LenOf(Local, DefId),
    /// the `u1` local holds whether the global is not empty (`true`) or is empty (`false`)
    LengthTest(Local, DefId, bool),
}

/// The optional an `is_some` test reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Holder {
    Global(DefId),
    Local(Local),
}

impl Fact {
    fn uses_local(&self, l: Local) -> bool {
        match self {
            Fact::Empty(_) => false,
            Fact::Alias(x, _) | Fact::PopOf(x, _) | Fact::LenOf(x, _) | Fact::LengthTest(x, _, _) => *x == l,
            Fact::IsSome(x, h) => *x == l || *h == Holder::Local(l),
        }
    }

    fn global(&self) -> Option<DefId> {
        match self {
            Fact::Empty(g) | Fact::Alias(_, g) | Fact::PopOf(_, g) | Fact::LenOf(_, g) | Fact::LengthTest(_, g, _) => {
                Some(*g)
            }
            Fact::IsSome(_, Holder::Global(g)) => Some(*g),
            Fact::IsSome(_, Holder::Local(_)) => None,
        }
    }
}

/// A site that may have refilled a global: its span, and whether it is a join (of a context that may have written
/// the global).
type Refill = (usize, usize, bool);

/// The state at a point: facts, `Empty` facts that hold if a `u1` local is `true`, the `u1` locals known to be
/// `false`, and — may information — the sites that may have refilled a global since it was last emptied (for the
/// error).
#[derive(Debug, Clone, Default, PartialEq)]
struct State {
    facts: HashSet<Fact>,
    cond: HashSet<(Local, DefId)>,
    falses: HashSet<Local>,
    refills: BTreeMap<DefId, BTreeSet<Refill>>,
}

impl State {
    /// Whether `Empty(g)` holds wherever the local `t` is `true`.
    fn implies(&self, t: Local, g: DefId) -> bool {
        self.facts.contains(&Fact::Empty(g)) || self.cond.contains(&(t, g)) || self.falses.contains(&t)
    }

    /// The local `l` changes.
    fn write_local(&mut self, l: Local) {
        self.facts.retain(|f| !f.uses_local(l));
        self.cond.retain(|(t, _)| *t != l);
        self.falses.remove(&l);
    }

    /// The global `g` may change at `span` (`joined`: a context that may write it may have run until there).
    fn refill(&mut self, g: DefId, span: Span, joined: bool) {
        self.facts.retain(|f| f.global() != Some(g) || matches!(f, Fact::Alias(..)));
        self.cond.retain(|(_, h)| *h != g);
        self.refills.insert(g, BTreeSet::from([(span.lo, span.hi, joined)]));
    }

    /// The global `g` is empty.
    fn empty(&mut self, g: DefId) {
        self.facts.insert(Fact::Empty(g));
        self.refills.remove(&g);
    }
}

/// The join of two states.
fn join(a: &State, b: &State) -> State {
    let mut out = State {
        facts: a.facts.intersection(&b.facts).cloned().collect(),
        falses: a.falses.intersection(&b.falses).copied().collect(),
        ..State::default()
    };
    let empties = |s: &State| -> Vec<DefId> {
        s.facts.iter().filter_map(|f| if let Fact::Empty(g) = f { Some(*g) } else { None }).collect()
    };
    let mut candidates: HashSet<(Local, DefId)> = a.cond.union(&b.cond).copied().collect();
    for (s, other) in [(a, b), (b, a)] {
        for t in &s.falses {
            candidates.extend(empties(other).into_iter().map(|g| (*t, g)));
        }
    }
    out.cond = candidates.into_iter().filter(|(t, g)| a.implies(*t, *g) && b.implies(*t, *g)).collect();
    for s in [a, b] {
        for (g, sites) in &s.refills {
            out.refills.entry(*g).or_default().extend(sites);
        }
    }
    out
}

/// The errors of the unmet obligations of the linear globals of the program.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>) -> Vec<Diag> {
    let typed = rel.tcx.typed;
    let globals: BTreeSet<DefId> = typed.linear_globals.iter().copied().collect();
    if globals.is_empty() {
        return Vec::new();
    }
    let writes = GlobalWrites::compute(rel, bodies);
    let mut diags = refilled_by_destructors(rel, program, bodies, &globals, &writes);
    let is_main = |d: &DefId| program.def(*d).name == "main" && program.def(*d).module == program.root;
    let main = bodies.keys().copied().find(is_main);
    let tls: BTreeSet<DefId> = globals.iter().copied().filter(|g| typed.tls_statics.contains(g)).collect();
    let mut points: Vec<(DefId, BTreeSet<DefId>)> = main.into_iter().map(|m| (m, globals.clone())).collect();
    let mut contexts: Vec<DefId> = typed.contexts.keys().copied().filter(|c| bodies.contains_key(c)).collect();
    contexts.sort();
    points.extend(contexts.into_iter().map(|c| (c, tls.clone())).filter(|(_, gs)| !gs.is_empty()));
    for (def, obligated) in points {
        let body = &bodies[&def];
        let links = mutable_links(rel.tcx, body, rel.shared_links_write_globals());
        let cx = Obligations { rel, program, bodies, writes: &writes, body, links };
        diags.extend(cx.run(def, &obligated, main == Some(def)));
    }
    diags.sort_by_key(|d| (d.module, d.span.lo));
    diags
}

/// The errors for destructors of other globals (which run after `main`) that may write a linear global.
fn refilled_by_destructors(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    globals: &BTreeSet<DefId>,
    writes: &GlobalWrites,
) -> Vec<Diag> {
    let mut out = Vec::new();
    let mut statics: Vec<DefId> = rel.tcx.typed.statics.keys().copied().collect();
    statics.sort();
    for h in statics {
        for dtor in rel.destructors(rel.tcx.static_ty(h)) {
            for g in globals.iter().filter(|g| **g != h && writes.writes_of(dtor).contains(**g)) {
                let (gd, hd, dd) = (program.def(*g), program.def(h), program.def(dtor));
                let msg = format!(
                    "the global `{}` holds linear values, but the destruction of the global `{}` may refill it after \
                     `main` has ended",
                    gd.name, hd.name
                );
                let d = Diag::error(gd.module, gd.span, msg)
                    .label(hd.module, hd.span, format!("`{}` is destroyed after `main` returns", hd.name))
                    .label(dd.module, dd.span, format!("this destructor may write `{}`", gd.name))
                    .note("a linear global must be empty when it is destroyed; nothing can empty it after `main`")
                    .hint(format!("do not write `{}` in destructors of values held by other globals", gd.name));
                let foreign = ForeignCall::below(rel, bodies, [dtor]).filter(|_| writes.writes_of(dtor).all);
                out.push(foreign.into_iter().fold(d, |d, call| call.explain(program, d)));
            }
        }
    }
    out
}

/// The obligation analysis of one body.
struct Obligations<'a> {
    rel: &'a TypeRel<'a>,
    program: &'a Program,
    bodies: &'a FxHashMap<DefId, Body>,
    writes: &'a GlobalWrites,
    body: &'a Body,
    /// the locals of the body that may hold a mutable link into a global (`global_writes::mutable_links`)
    links: HashMap<Local, BTreeSet<DefId>>,
}

impl Obligations<'_> {
    /// The errors for the globals in `obligated` that may not be empty at a return of the body (`main`: whether it is
    /// `main`, else a context body).
    fn run(&self, def: DefId, obligated: &BTreeSet<DefId>, main: bool) -> Vec<Diag> {
        let mut entry = State::default();
        for g in obligated.iter().filter(|g| self.initially_empty(**g)) {
            entry.facts.insert(Fact::Empty(*g));
        }
        let join_into = |acc: &mut State, new: &State| {
            let next = join(acc, new);
            let changed = next != *acc;
            *acc = next;
            changed
        };
        let transfer = |b: usize, s: &State| self.edges(b, s);
        let mut out = Vec::new();
        for (b, s) in forward(self.body, entry, &join_into, &transfer).into_iter().enumerate() {
            let Some(s) = s else { continue };
            if !matches!(self.body.blocks[b].terminator.kind, TerminatorKind::Return) {
                continue;
            }
            let mut end = s.clone();
            self.block(b, &mut end);
            for g in obligated.iter().filter(|g| !end.facts.contains(&Fact::Empty(**g))) {
                out.push(self.error(def, *g, &end, main));
            }
        }
        out
    }

    /// Whether the global starts empty: its initializer is `none` or `new [T]`, and no other initializer may write
    /// it.
    fn initially_empty(&self, g: DefId) -> bool {
        let Some(init) = self.bodies.get(&g) else { return false };
        let assigned: Vec<&Rvalue> = init
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .filter_map(|st| match &st.kind {
                StatementKind::Assign(p, rv) if *p == Place::local(RETURN_PLACE) => Some(rv),
                _ => None,
            })
            .collect();
        let empty = |rv: &&Rvalue| matches!(rv, Rvalue::Use(Operand::Const(Const::None { .. })) | Rvalue::NewBuffer);
        let others = self.rel.tcx.typed.statics.keys().filter(|h| **h != g);
        let written_by_others = others.into_iter().any(|h| self.writes.writes_of(*h).contains(g));
        !assigned.is_empty() && assigned.iter().all(empty) && !written_by_others
    }

    /// The global a place lies in: directly, or through a link to it held in a local.
    fn global_of(&self, s: &State, p: &Place) -> Option<DefId> {
        if let Some(g) = p.global {
            return Some(g);
        }
        let through_link = matches!(p.projection.first(), Some(Projection::Deref));
        // (the least of several, as the facts are not ordered)
        s.facts.iter().filter_map(|f| match f {
            Fact::Alias(l, g) if *l == p.local && through_link => Some(*g),
            _ => None,
        }).min()
    }

    /// The effect of block `b` (without its branch) on `s`.
    fn block(&self, b: usize, s: &mut State) {
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(s, &st.kind, st.origin.span);
        }
        self.terminator(s, &bb.terminator.kind, bb.terminator.origin.span);
    }

    /// The globals that a write to (or the use of a link at) `p` may change: through a mutable link held in its local,
    /// and, for a dereference, every global whose mutable links escape.
    fn reached_through_links(&self, p: &Place) -> BTreeSet<DefId> {
        let mut out = BTreeSet::new();
        if p.global.is_none() {
            out.extend(self.links.get(&p.local).into_iter().flatten().copied());
        }
        if p.has_explicit_deref() {
            out.extend(self.escaping_globals());
        }
        out
    }

    /// The linear globals whose mutable links may leave the body that created them.
    fn escaping_globals(&self) -> Vec<DefId> {
        self.rel.tcx.typed.linear_globals.iter().copied().filter(|g| self.writes.escapes(*g)).collect()
    }

    fn statement(&self, s: &mut State, st: &StatementKind, span: Span) {
        for g in written_global(st, self.rel.shared_links_write_globals()) {
            s.refill(g, span, false);
        }
        // writes through links
        let written = match st {
            StatementKind::Assign(p, _) | StatementKind::SetNone(p) | StatementKind::Drop(p) => Some(p),
            _ => None,
        };
        for g in written.filter(|p| p.has_explicit_deref()).map(|p| self.reached_through_links(p)).unwrap_or_default() {
            s.refill(g, span, false);
        }
        match st {
            StatementKind::Assign(dest, rv) => self.assign(s, dest, rv, span),
            StatementKind::SetNone(p) => {
                if let Some(g) = self.global_of(s, p) {
                    s.empty(g);
                } else if p.global.is_none() {
                    s.write_local(p.local);
                }
            }
            StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => s.write_local(*l),
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => self.destruction(s, st, span),
            _ => {}
        }
    }

    fn assign(&self, s: &mut State, dest: &Place, rv: &Rvalue, span: Span) {
        let dest_global = self.global_of(s, dest);
        // facts read from the operands before the destination changes
        let fact = match (rv, dest.whole_local()) {
            (Rvalue::Link { place, .. }, Some(l)) if place.global.is_some() && place.projection.is_empty() => {
                place.global.map(|g| Fact::Alias(l, g))
            }
            (Rvalue::IsSome(p), Some(c)) => match self.global_of(s, p) {
                Some(g) => Some(Fact::IsSome(c, Holder::Global(g))),
                None => p.whole_local().map(|o| Fact::IsSome(c, Holder::Local(o))),
            },
            (Rvalue::Len(p), Some(n)) => self.global_of(s, p).map(|g| Fact::LenOf(n, g)),
            (Rvalue::Binary(op, a, b), Some(c)) => zero_test(*op, a, b).and_then(|(n, nonzero)| {
                s.facts.iter().filter_map(|f| match f {
                    Fact::LenOf(m, g) if *m == n => Some(*g),
                    _ => None,
                }).min().map(|g| Fact::LengthTest(c, g, nonzero))
            }),
            _ => None,
        };
        if dest_global.is_some() || dest.has_explicit_deref() {
            if let Some(g) = dest_global {
                s.refill(g, span, false);
            }
        } else {
            s.write_local(dest.local);
        }
        if let Some(g) = dest_global
            && matches!(rv, Rvalue::Use(Operand::Const(Const::None { .. })) | Rvalue::NewBuffer)
        {
            s.empty(g);
        }
        if let Some(c) = dest.whole_local()
            && matches!(rv, Rvalue::Use(Operand::Const(Const::Bool(false))))
        {
            s.falses.insert(c);
        }
        s.facts.extend(fact);
    }

    /// A destruction: the destructors it runs may write globals.
    fn destruction(&self, s: &mut State, st: &StatementKind, span: Span) {
        let Some((places, _)) = destroyed_places(st) else { return };
        for p in places {
            if p.global.is_none() {
                s.write_local(p.local);
            }
            let destructors = self.rel.place_ty(&self.body.locals, p).map(|t| self.rel.destructors(t));
            for d in destructors.unwrap_or_default() {
                self.call_effects(s, &self.writes.writes_of(d), self.writes.may_join(d), span);
            }
        }
    }

    /// The effect of a call that may write the globals `writes` and, if `joins`, join a context (after which every
    /// global that a task may write may have been written).
    fn call_effects(&self, s: &mut State, writes: &Globals, joins: bool, span: Span) {
        let all: Vec<DefId> = self.rel.tcx.typed.linear_globals.iter().copied().collect();
        for g in all {
            if joins && self.writes.by_contexts().contains(g) {
                s.refill(g, span, true);
            } else if writes.contains(g) {
                s.refill(g, span, false);
            }
        }
    }

    fn terminator(&self, s: &mut State, t: &TerminatorKind, span: Span) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        // a call given a mutable link into a global may write it, and so may every call once such links escape
        let prints =
            matches!(callee, Callee::Intrinsic { kind: Intrinsic::Print | Intrinsic::Println | Intrinsic::Len, .. });
        if !prints {
            let arg_places = args.iter().filter_map(Operand::place);
            let mut reached: BTreeSet<DefId> = arg_places.flat_map(|p| self.reached_through_links(p)).collect();
            if !matches!(callee, Callee::Intrinsic { .. }) {
                reached.extend(self.escaping_globals());
            }
            for g in reached {
                s.refill(g, span, false);
            }
        }
        let arg_global = |i: usize, s: &State| {
            let p = args.get(i).and_then(Operand::place)?;
            self.global_of(s, p).or_else(|| {
                // a link argument (`replace(&mut g, ..)`)
                s.facts.iter().filter_map(|f| match f {
                    Fact::Alias(l, g) if p.whole_local() == Some(*l) => Some(*g),
                    _ => None,
                }).min()
            })
        };
        let mut emptied = None;
        let mut popped = None;
        match callee {
            Callee::Fn(_) | Callee::Indirect(_) => {
                for run in runs(self.rel, callee) {
                    match run.named() {
                        Some(f) => self.call_effects(s, &self.writes.writes_of(f), self.writes.may_join(f), span),
                        None => self.call_effects(s, &Globals { all: true, set: BTreeSet::new() }, true, span),
                    }
                }
            }
            Callee::Spawn(sp) => {
                let w = self.writes.spawn_writes(sp.func, &self.rel.tcx.typed.tls_statics);
                self.call_effects(s, &w, false, span);
            }
            Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => {
                self.call_effects(s, &Globals::default(), true, span)
            }
            Callee::Intrinsic { kind, .. } => {
                let target = arg_global(0, s);
                if let Some(g) = target
                    && matches!(kind, Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Swap)
                {
                    s.refill(g, span, false);
                    if *kind == Intrinsic::Replace && matches!(args.get(1), Some(Operand::Const(Const::None { .. }))) {
                        emptied = Some(g);
                    }
                    if *kind == Intrinsic::Pop {
                        popped = Some(g);
                    }
                }
                if *kind == Intrinsic::Swap
                    && let Some(g) = arg_global(1, s)
                {
                    s.refill(g, span, false);
                }
            }
        }
        if destination.global.is_none() {
            s.write_local(destination.local);
        }
        if let Some(g) = emptied {
            s.empty(g);
        }
        if let (Some(g), Some(o)) = (popped, destination.whole_local()) {
            s.facts.insert(Fact::PopOf(o, g));
        }
    }

    /// The globals that are empty on the `false` (and `true`) edge of a branch on `c`.
    fn tested(s: &State, c: Local) -> (Vec<DefId>, Vec<DefId>) {
        let (mut yes, mut no) = (Vec::new(), Vec::new());
        for f in &s.facts {
            match f {
                Fact::IsSome(x, Holder::Global(g)) if *x == c => no.push(*g),
                Fact::IsSome(x, Holder::Local(o)) if *x == c => {
                    no.extend(s.facts.iter().filter_map(|p| match p {
                        Fact::PopOf(y, g) if y == o => Some(*g),
                        _ => None,
                    }));
                }
                Fact::LengthTest(x, g, nonzero) if *x == c => {
                    if *nonzero { no.push(*g) } else { yes.push(*g) }
                }
                _ => {}
            }
        }
        yes.extend(s.cond.iter().filter(|(t, _)| *t == c).map(|(_, g)| *g));
        (yes, no)
    }

    fn edges(&self, b: usize, s: &State) -> Edges<State> {
        let mut s = s.clone();
        self.block(b, &mut s);
        let bb = &self.body.blocks[b];
        if let TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } = &bb.terminator.kind
            && let Some(c) = c.whole_local()
        {
            let (yes_empty, no_empty) = Self::tested(&s, c);
            let then_state = (!s.falses.contains(&c)).then(|| {
                let mut yes = s.clone();
                yes_empty.iter().for_each(|g| yes.empty(*g));
                yes
            });
            let mut no = s.clone();
            no_empty.iter().for_each(|g| no.empty(*g));
            return vec![(*then, then_state), (*else_, Some(no))];
        }
        on_all_edges(&bb.terminator.kind, Some(s))
    }

    /// The first call of a foreign function that may call back and that the body runs at one of the `spans`.
    fn foreign_call_at(&self, spans: &[Span]) -> Option<ForeignCall> {
        self.body.blocks.iter().find_map(|bb| {
            let at = bb.statements.iter().filter(|st| spans.contains(&st.origin.span));
            let places = at.filter_map(|st| destroyed_places(&st.kind)).flat_map(|(places, _)| places);
            let destructors = places.flat_map(|p| self.rel.place_destructors(&self.body.locals, p));
            let mut called: Vec<DefId> = destructors.collect();
            let (end, span) = (&bb.terminator.kind, bb.terminator.origin.span);
            if let TerminatorKind::Call { callee, .. } = end
                && spans.contains(&span)
            {
                for run in runs(self.rel, callee) {
                    match run {
                        Run::Foreign(callee) => return Some(ForeignCall { caller: self.body.owner, span, callee }),
                        Run::Fn(f) => called.push(f),
                        Run::Pointer => {}
                    }
                }
            }
            ForeignCall::below(self.rel, self.bodies, called)
        })
    }

    /// The error for the global `g` at the end of the body.
    fn error(&self, def: DefId, g: DefId, end: &State, main: bool) -> Diag {
        let module = def_module(self.program, def);
        let decl = self.program.def(g);
        let ty = self.rel.tcx.static_ty(g);
        let ts = self.rel.tcx.ty_str(ty);
        let at = self.body.span.last_byte();
        let (when, place) = match main {
            true => ("`main` ends", "the end of `main`"),
            false => {
                ("the task ends (it destroys its instance of the `@tls` global)", "the end of the task")
            }
        };
        let msg = format!("the global `{}` holds linear values and may not be empty when {when}", decl.name);
        let mut d = Diag::error(module, at, msg)
            .label(decl.module, decl.span, format!("`{}` is declared here with type `{ts}`", decl.name))
            .local_label(at, format!("`{}` must be empty at {place}", decl.name));
        let refills = end.refills.get(&g).into_iter().flatten();
        let mut joins = false;
        for (lo, hi, joined) in refills.clone() {
            let label = match joined {
                true => format!("a task may be joined here, which may have written `{}` until then", decl.name),
                false => format!("`{}` may be refilled here", decl.name),
            };
            joins |= *joined;
            d = d.local_label(Span::new(*lo, *hi), label);
        }
        if let Some(call) = self.foreign_call_at(&refills.map(|(lo, hi, _)| Span::new(*lo, *hi)).collect::<Vec<_>>()) {
            d = call.explain(self.program, d);
        }
        if joins {
            d = d.note(format!(
                "a task may write `{}` at any time until it is joined, so it must be emptied after the last \
                 operation that may join a task",
                decl.name
            ));
        }
        let typed = self.rel.tcx.typed;
        let (sync, tls) = (typed.sync_statics.contains(&g), typed.tls_statics.contains(&g));
        let name = &decl.name;
        let (take, assume) = match (self.rel.tcx.kind(ty), sync) {
            _ if !sync && !tls => {
                let d = d.note(format!("the immutable global `{name}` keeps the value of its initializer")).note(
                    "linear values cannot be destroyed implicitly, but a global is destroyed when its thread ends",
                );
                return d.hint(format!(
                    "an immutable global cannot be emptied: initialize `{name}` with `none` (or `new [T]`), or \
                     declare it `@tls mut` or `sync` and empty it before {place}"
                ));
            }
            (TyKind::Buffer(_), false) => {
                (format!("`while some(x) = {name}.pop() {{ .. }}`"), format!("`assume {name}.len == 0`"))
            }
            (TyKind::Buffer(_), true) => (
                format!("`lock {name} as mut v {{ while some(x) = v.pop() {{ .. }} }}`"),
                "`assume v.len == 0` in a `lock` block".to_string(),
            ),
            (_, false) => {
                (format!("`if some(x) = replace(&mut {name}, none) {{ .. }}`"), format!("`assume {name} == none`"))
            }
            (_, true) => (
                format!("`lock {name} as mut v {{ if some(x) = replace(v, none) {{ .. }} }}`"),
                "`assume v == none` in a `lock` block".to_string(),
            ),
        };
        d.note(
            "linear values cannot be destroyed implicitly, but a global is destroyed when its thread ends, so the \
             program must empty it before",
        )
        .hint(format!("consume its contents before {place}: {take}, or check it at run time with {assume}"))
    }
}
