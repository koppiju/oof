//! Which link creations of the program may produce a *stored* link (used by [`super::receiver_unpacking`]).
//!
//! A link value is *stored* if it may end up somewhere code other than the frame that holds it can read it:
//!
//! - in storage reached through a dereference (a heap object, the target of a link or raw pointer), or in a global;
//! - in a local whose type reaches (inline or through owners) a struct or enum with a destructor: destroying the
//!   local runs that destructor, which may read the link;
//! - in the result of a global's initializer;
//! - in an argument of a call that may do one of these with it (an unknown callee, a function without a body, a
//!   context start, an intrinsic that writes storage) — or of a function whose summary says it may;
//!   the link by which a context start passes a local is judged like the argument of a call of the task's function,
//!   since the task is joined while the local lives (`contexts/structured.rs`), but not the links stored in the local;
//! - in the result of a context.
//!
//! Links kept only in locals of other types (link variables, temporaries, method receivers, optionals and plain
//! structs of links), passed to parameters the callee never stores, and returned to a caller that does not store them
//! are not stored.
//!
//! The analysis is a flow-insensitive taint analysis over the MIR, with summaries per function computed to a fixpoint
//! over the whole program (monomorphized: generic code is analyzed per instance). Every local whose type may carry
//! links has a set of [`Label`]s: the link creations whose links it may contain or give access to, and the parameters
//! it may be derived from. A value computed from a labelled local carries its labels (a link derived from a link, a
//! field read from a carrier, an owner of a struct holding a link); values whose type cannot carry links (numbers,
//! raw pointers) carry none. A function's summary says, per parameter, whether a value derived from it may be stored,
//! whether it may be returned, and which of the function's own link creations may be returned. Raw pointers are
//! outside the analysis (as raw addresses are outside the rule that uses it): code that turns a link into a raw
//! pointer and stores it is `unsafe`.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;

/// A link creation: the index of its body, block and statement.
pub(super) type Creation = (usize, usize, usize);

/// What a value may contain or give access to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Label {
    /// a value derived from the parameter with this index (of the analyzed function)
    Param(usize),
    /// a link made by the link creation with this index (into [`Program::creations`])
    Made(usize),
}

type Labels = BTreeSet<Label>;

/// What a function may do with what it is given and with the links it makes.
#[derive(Debug, Clone, Default, PartialEq)]
struct Summary {
    /// per parameter: a value derived from it may be stored
    stores: Vec<bool>,
    /// per parameter: a value derived from it may be returned
    returns: Vec<bool>,
    /// the link creations (indices into [`Program::creations`]) whose links may be returned
    returned: BTreeSet<usize>,
}

/// The analyzed program: the bodies, the link creations of interest and the current summaries.
struct Program<'a, 'b> {
    tcx: &'a TyCx<'a>,
    bodies: &'a [&'b Body],
    by_def: HashMap<DefId, usize>,
    creations: Vec<Creation>,
    index: HashMap<Creation, usize>,
    summaries: Vec<Summary>,
}

/// The link creations among those for which `of_interest` holds whose link may be stored (see the module
/// documentation). `of_interest` is given a body and the place a link creation of it points into.
pub(super) fn stored_link_creations(
    tcx: &TyCx,
    bodies: &[&Body],
    of_interest: &dyn Fn(&Body, &Place) -> bool,
) -> HashSet<Creation> {
    let mut creations = Vec::new();
    for (b, body) in bodies.iter().enumerate() {
        for (bb, block) in body.blocks.iter().enumerate() {
            for (s, st) in block.statements.iter().enumerate() {
                let StatementKind::Assign(_, rv) = &st.kind else {
                    continue;
                };
                if rv.linked_place().is_some_and(|p| of_interest(body, p)) {
                    creations.push((b, bb, s));
                }
            }
        }
    }
    if creations.is_empty() {
        return HashSet::new();
    }
    let index = creations.iter().enumerate().map(|(i, c)| (*c, i)).collect();
    let by_def = bodies.iter().enumerate().map(|(b, body)| (body.owner, b)).collect();
    let summaries = vec![Summary::default(); bodies.len()];
    let mut prog = Program { tcx, bodies, by_def, creations, index, summaries };
    loop {
        let mut changed = false;
        let mut stored = BTreeSet::new();
        for b in 0..bodies.len() {
            let (summary, made) = prog.analyze(b);
            stored.extend(made);
            if summary != prog.summaries[b] {
                prog.summaries[b] = summary;
                changed = true;
            }
        }
        if !changed {
            return stored.into_iter().map(|i| prog.creations[i]).collect();
        }
    }
}

/// The labels of the locals of one body and what it stores and returns.
struct Flow<'p, 'a, 'b> {
    prog: &'p Program<'a, 'b>,
    body: &'b Body,
    /// the body is the initializer of a global: its result is stored in the global
    initializer: bool,
    labels: Vec<Labels>,
    stored: Labels,
    returned: Labels,
    changed: bool,
}

impl Program<'_, '_> {
    /// The summary of body `b` under the current summaries, and the link creations (indices) whose links it may store.
    fn analyze(&self, b: usize) -> (Summary, BTreeSet<usize>) {
        let body = self.bodies[b];
        let mut labels = vec![Labels::new(); body.locals.len()];
        for i in 0..body.arg_count {
            if self.carries_links(body.local(Local(i as u32 + 1)).ty) {
                labels[i + 1].insert(Label::Param(i));
            }
        }
        let initializer = self.tcx.typed.statics.contains_key(&body.owner);
        let mut flow = Flow {
            prog: self,
            body,
            initializer,
            labels,
            stored: Labels::new(),
            returned: Labels::new(),
            changed: true,
        };
        while flow.changed {
            flow.changed = false;
            flow.pass(b);
        }
        let params = |set: &Labels| (0..body.arg_count).map(|i| set.contains(&Label::Param(i))).collect();
        let made =
            |set: &Labels| set.iter().filter_map(|l| if let Label::Made(i) = l { Some(*i) } else { None }).collect();
        let summary =
            Summary { stores: params(&flow.stored), returns: params(&flow.returned), returned: made(&flow.returned) };
        (summary, made(&flow.stored))
    }

    /// Whether a value of the type may contain links: links, slices or futures, inline or through owners.
    fn carries_links(&self, ty: TyId) -> bool {
        self.tcx.reaches(ty, true, &|k| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Future(_)))
    }

    /// Whether destroying a value of the type may run a destructor (which may read the links stored in it).
    fn runs_destructor(&self, ty: TyId) -> bool {
        self.tcx.reaches(ty, true, &|k| match k {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.tcx.typed.destructor(*def).is_some(),
            _ => false,
        })
    }
}

impl Flow<'_, '_, '_> {
    /// One pass over every statement and call of the body.
    fn pass(&mut self, b: usize) {
        let body = self.body;
        for (bb, block) in body.blocks.iter().enumerate() {
            for (s, st) in block.statements.iter().enumerate() {
                let StatementKind::Assign(dest, rv) = &st.kind else {
                    continue;
                };
                let mut labels = self.rvalue(rv);
                if let Some(i) = self.prog.index.get(&(b, bb, s)) {
                    labels.insert(Label::Made(*i));
                }
                self.write(dest, labels);
            }
            if let TerminatorKind::Call { callee, args, destination, .. } = &block.terminator.kind {
                let result = self.call(callee, args);
                self.write(destination, result);
            }
        }
    }

    /// The labels of the value read from a place: those of its local (a value read from a global is a link that was
    /// stored there already).
    fn place(&self, p: &Place) -> Labels {
        if p.global.is_some() { Labels::new() } else { self.labels[p.local.0 as usize].clone() }
    }

    fn operand(&self, o: &Operand) -> Labels {
        o.place().map(|p| self.place(p)).unwrap_or_default()
    }

    /// The labels of the value of an rvalue: those of every place it reads or links into.
    fn rvalue(&self, rv: &Rvalue) -> Labels {
        let mut out: Labels = rv.operands().into_iter().flat_map(|o| self.operand(o)).collect();
        if let Some(p) = rv.place() {
            out.extend(self.place(p));
        }
        out
    }

    /// The labels of the result of a call, recording what the callee may store.
    fn call(&mut self, callee: &Callee, args: &[Operand]) -> Labels {
        let given: Vec<Labels> = args.iter().map(|a| self.operand(a)).collect();
        let all: Labels = given.iter().flatten().copied().collect();
        match callee {
            Callee::Fn(def) => match self.prog.by_def.get(def).map(|b| &self.prog.summaries[*b]) {
                Some(summary) => {
                    let mut result: Labels = summary.returned.iter().map(|i| Label::Made(*i)).collect();
                    for (i, labels) in given.iter().enumerate() {
                        // arguments beyond the summary's parameters (none are expected) count as stored
                        if summary.stores.get(i).copied().unwrap_or(true) {
                            self.store(labels.clone());
                        }
                        if summary.returns.get(i).copied().unwrap_or(true) {
                            result.extend(labels.iter().copied());
                        }
                    }
                    result
                }
                None => self.store_all(all),
            },
            Callee::Intrinsic { kind, .. } => match kind {
                // they write nothing but text, or only inspect
                Intrinsic::Println
                | Intrinsic::Print
                | Intrinsic::Len
                | Intrinsic::Cancelled
                | Intrinsic::Unlinked
                | Intrinsic::Owns
                | Intrinsic::Unviewed
                | Intrinsic::Unlocked
                | Intrinsic::Pop
                | Intrinsic::Reserve
                | Intrinsic::Join
                | Intrinsic::Cancel => all,
                // the value is stored into the growable array; the link to the array is not
                Intrinsic::Push => {
                    given.iter().skip(1).for_each(|l| self.store(l.clone()));
                    all
                }
                // `replace(&mut place, value)` stores the new value through the link, not the link itself; the old
                // value it returns is read through the link and carries the link's labels
                Intrinsic::Replace => {
                    given.iter().skip(1).for_each(|l| self.store(l.clone()));
                    all
                }
                Intrinsic::Swap | Intrinsic::Ignore | Intrinsic::InPlace(_) | Intrinsic::Cix(_) => self.store_all(all),
            },
            Callee::Indirect(f) => {
                let mut all = all;
                all.extend(self.operand(f));
                self.store_all(all)
            }
            // the result of the task is a value in the future, which any code may take out
            Callee::Spawn(spawn) => {
                let summary = self.prog.by_def.get(&spawn.func).map(|b| &self.prog.summaries[*b]);
                let kept = |i: usize| {
                    let by_link = spawn.args.get(i).is_some_and(|a| a.mode.by_link());
                    let keeps = |of: &[bool]| of.get(i).copied().unwrap_or(true);
                    !by_link || summary.is_none_or(|s| keeps(&s.stores) || keeps(&s.returns))
                };
                let mut labels: Labels = summary.into_iter().flat_map(|s| &s.returned).map(|i| Label::Made(*i)).collect();
                for (i, given) in given.into_iter().enumerate() {
                    let kept = kept(i);
                    labels.extend(given.into_iter().filter(|label| kept || !self.passes_local(*label, &args[i])));
                }
                self.store_all(labels)
            }
        }
    }

    /// Whether `label` is the link to a local that was made to be the argument `arg` of a context start.
    fn passes_local(&self, label: Label, arg: &Operand) -> bool {
        let Label::Made(i) = label else { return false };
        let (b, bb, s) = self.prog.creations[i];
        let body = self.prog.bodies[b];
        match &body.blocks[bb].statements[s].kind {
            StatementKind::Assign(dest, rv) if body.owner == self.body.owner => {
                arg.place() == Some(dest) && rv.linked_place().is_some_and(|p| p.whole_local().is_some())
            }
            _ => false,
        }
    }

    /// Records the labels as stored and gives them back as the result of an unknown call.
    fn store_all(&mut self, labels: Labels) -> Labels {
        self.store(labels.clone());
        labels
    }

    fn store(&mut self, labels: Labels) {
        let before = self.stored.len();
        self.stored.extend(labels);
        self.changed |= self.stored.len() != before;
    }

    /// Writes a value with the given labels into a place.
    fn write(&mut self, dest: &Place, labels: Labels) {
        if labels.is_empty() {
            return;
        }
        let Some(ty) = self.prog.tcx.place_ty_id(&self.body.locals, dest) else {
            return self.store(labels);
        };
        if !self.prog.carries_links(ty) {
            return;
        }
        if dest.global.is_some() || dest.has_explicit_deref() {
            return self.store(labels);
        }
        if dest.local == RETURN_PLACE {
            if self.initializer {
                self.store(labels.clone());
            }
            let before = self.returned.len();
            self.returned.extend(labels.iter().copied());
            self.changed |= self.returned.len() != before;
        }
        if self.prog.runs_destructor(self.body.local(dest.local).ty) {
            self.store(labels.clone());
        }
        let local = &mut self.labels[dest.local.0 as usize];
        let before = local.len();
        local.extend(labels);
        self.changed |= local.len() != before;
    }
}
