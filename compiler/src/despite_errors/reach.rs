//! Which functions the broken ones have an influence on: through calls, destructors, conditions, functions passed as
//! values and the globals they initialize.

use crate::datastructures::ir::mir::{Body, Callee, Const, Operand, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::call_summaries::known_calls;
use crate::passes::hbc::shared_writes::{each_place, used_globals};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// What the bodies of a program (functions and the initializers of globals) refer to.
pub struct References {
    of: FxHashMap<DefId, FxHashSet<DefId>>,
    /// the bodies that call functions through pointers
    indirect: FxHashSet<DefId>,
    /// the functions used as values, which calls through pointers may run
    values: FxHashSet<DefId>,
    /// the bodies that access something through a link or an owner, or a global
    memory: FxHashSet<DefId>,
    /// for each body, the structs and enums that its variables hold or refer to
    data: FxHashMap<DefId, FxHashSet<DefId>>,
}

impl References {
    /// The references of `bodies`.
    pub fn new(program: &Program, typed: &Typed, bodies: &FxHashMap<DefId, Body>) -> References {
        let tcx = TyCx::new(program, typed);
        let rel = TypeRel::new(&tcx);
        let mut out = References {
            of: FxHashMap::default(),
            indirect: FxHashSet::default(),
            values: FxHashSet::default(),
            memory: FxHashSet::default(),
            data: FxHashMap::default(),
        };
        for (f, body) in bodies {
            let mut refs: FxHashSet<DefId> = known_calls(&rel, body).into_iter().map(|(_, g)| g).collect();
            refs.extend(used_globals(body));
            out.add_calls_and_values(*f, body, &mut refs);
            out.of.insert(*f, refs);
            out.data.insert(*f, data(&tcx, body));
            each_place(body, |p| {
                if p.has_explicit_deref() || p.global.is_some() {
                    out.memory.insert(*f);
                }
            });
        }
        // whoever calls a function depends on its conditions, and so on the functions these call
        let conditions = |f: &DefId| typed.fns.get(f).map(|s| s.condition_calls()).unwrap_or_default();
        for f in typed.fns.keys() {
            out.of.entry(*f).or_default().extend(conditions(f));
        }
        out
    }

    fn add_calls_and_values(&mut self, f: DefId, body: &Body, refs: &mut FxHashSet<DefId>) {
        let mut value = |o: &Operand| {
            if let Operand::Const(Const::Fn(g)) = o {
                refs.insert(*g);
                self.values.insert(*g);
            }
        };
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(_, rv) = &st.kind {
                    rv.operands().into_iter().for_each(&mut value);
                }
            }
            if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
                args.iter().for_each(&mut value);
                match callee {
                    Callee::Indirect(_) => drop(self.indirect.insert(f)),
                    Callee::Spawn(s) => value(&Operand::Const(Const::Fn(s.func))),
                    Callee::Fn(_) | Callee::Intrinsic { .. } => {}
                }
            }
        }
    }

    /// The functions and the globals with initializers.
    pub fn all(&self) -> impl Iterator<Item = DefId> {
        self.of.keys().copied()
    }

    /// The functions `from` and every function that depends on one of them.
    pub fn dependents(&self, from: impl IntoIterator<Item = DefId>) -> FxHashSet<DefId> {
        let mut users: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        for (f, refs) in &self.of {
            refs.iter().for_each(|g| users.entry(*g).or_default().push(*f));
        }
        let next = |f: DefId| {
            let through_pointers = self.values.contains(&f).then_some(&self.indirect).into_iter().flatten();
            users.get(&f).into_iter().flatten().chain(through_pointers).copied().collect()
        };
        closure(from, next)
    }

    /// The functions `from` and every function they may run.
    pub fn dependencies(&self, from: impl IntoIterator<Item = DefId>) -> FxHashSet<DefId> {
        let next = |f: DefId| {
            let through_pointers = self.indirect.contains(&f).then_some(&self.values).into_iter().flatten();
            self.of.get(&f).into_iter().flatten().chain(through_pointers).copied().collect()
        };
        closure(from, next)
    }

    /// The bodies about which more seems to be proven while code is missing: those that call through pointers (the
    /// missing code may choose the functions) and those that access memory (the missing code may hold views on it).
    pub fn open(&self) -> impl Iterator<Item = DefId> {
        self.indirect.iter().chain(&self.memory).copied()
    }

    /// The bodies that work with the same structs and enums as one of the functions `fns`, or with one of `more`.
    pub fn sharing_data(&self, fns: impl Iterator<Item = DefId>, more: impl Iterator<Item = DefId>) -> Vec<DefId> {
        let mut shared: FxHashSet<DefId> = fns.filter_map(|f| self.data.get(&f)).flatten().copied().collect();
        shared.extend(more);
        self.data.iter().filter(|(_, data)| !data.is_disjoint(&shared)).map(|(f, _)| *f).collect()
    }

    /// Whether something refers to `f` besides itself.
    pub fn is_used(&self, f: DefId) -> bool {
        self.of.iter().any(|(user, refs)| *user != f && refs.contains(&f))
    }
}

/// The structs and enums that the variables of `body` hold, own or link to, directly or through others.
fn data(tcx: &TyCx, body: &Body) -> FxHashSet<DefId> {
    let globals = used_globals(body).into_iter().map(|g| tcx.static_ty(g));
    let mut pending: Vec<TyId> = body.locals.iter().map(|l| l.ty).chain(globals).collect();
    let mut seen: FxHashSet<TyId> = FxHashSet::default();
    let mut out = FxHashSet::default();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        pending.extend(tcx.children(ty, true));
        match tcx.typed.types.kind(ty) {
            TyKind::Link { target, .. } | TyKind::Slice { elem: target, .. } | TyKind::Raw { target, .. } => {
                pending.push(*target);
            }
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => drop(out.insert(*def)),
            _ => {}
        }
    }
    out
}

/// `from` and everything reached from it by `next`.
fn closure(from: impl IntoIterator<Item = DefId>, next: impl Fn(DefId) -> Vec<DefId>) -> FxHashSet<DefId> {
    let mut pending: Vec<DefId> = from.into_iter().collect();
    let mut out: FxHashSet<DefId> = pending.iter().copied().collect();
    while let Some(f) = pending.pop() {
        pending.extend(next(f).into_iter().filter(|g| out.insert(*g)));
    }
    out
}
