//! What the functions that may be calling a function hold while it runs: the premises of a destruction proof
//! about the variables of calling functions ([`super::Candidates::proven_checks`]).
//!
//! The call graph backwards and the holders at the calls of every body are computed once for the program
//! ([`Callers`]); each function with a destruction check then asks for the functions it is reached from and what
//! their variables hold at the calls on the way.

use std::cell::OnceCell;
use std::collections::BTreeSet;

use super::link_target;
use crate::datastructures::ir::mir::{Body, Callee, Local, Operand, Place, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::foreign_calls::may_call_back;
use crate::passes::hbc::summaries::{callees, destroyed_values, ended_locals};
use crate::passes::hbc::task_code::task_code;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// The holders at the calls of a body: for every call (and destructor run), the function called and the locals
/// that may hold a value meanwhile ([`holders_across_calls`]).
type CallHolders = Vec<(Option<DefId>, Held)>;

/// The locals of a body that may hold a value.
type Held = BTreeSet<Local>;

/// The call graph backwards.
struct CallGraph {
    /// the bodies that call each function directly, run it as a destructor or start a task with it
    direct: FxHashMap<DefId, Vec<DefId>>,
    /// the functions that call something that is not known: bodies that call through a pointer or destroy a value of
    /// unknown type, and foreign functions that may call back
    unknown: Vec<DefId>,
    /// the functions that such a call may run
    behind_unknown: BTreeSet<DefId>,
}

impl CallGraph {
    fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> CallGraph {
        let destructors = rel.tcx.typed.destructors().map(|(_, d)| d.def);
        let behind_unknown = rel.called_indirectly(bodies).into_iter().chain(destructors).collect();
        let mut out = CallGraph { direct: FxHashMap::default(), unknown: Vec::new(), behind_unknown };
        for (d, body) in bodies {
            for callee in callees(rel, body) {
                match callee {
                    Some(f) => out.direct.entry(f).or_default().push(*d),
                    None => out.unknown.push(*d),
                }
            }
            // (what runs on the thread of a task runs while the functions that wait for it still hold their links)
            for bb in &body.blocks {
                if let TerminatorKind::Call { callee: Callee::Spawn(spawn), .. } = &bb.terminator.kind {
                    for f in task_code(rel, spawn.func) {
                        out.direct.entry(f).or_default().push(*d);
                    }
                }
            }
        }
        let foreign = out.direct.keys().filter(|f| !bodies.contains_key(*f) && may_call_back(rel, **f)).copied();
        out.unknown.extend(foreign.collect::<Vec<_>>());
        out
    }

    /// The functions that may call `f`.
    fn callers(&self, f: DefId) -> impl Iterator<Item = DefId> + '_ {
        let unknown = if self.behind_unknown.contains(&f) { &self.unknown[..] } else { &[] };
        self.direct.get(&f).into_iter().flatten().chain(unknown).copied()
    }
}

/// The callers of every function and the holders at the calls of every body, built on first use.
pub(super) struct Callers<'a> {
    rel: &'a TypeRel<'a>,
    bodies: &'a FxHashMap<DefId, Body>,
    /// which functions may call each function
    callers: OnceCell<CallGraph>,
    /// the holders of every body, of any type
    held: OnceCell<FxHashMap<DefId, CallHolders>>,
    /// the holders of every body that are links
    linked: OnceCell<FxHashMap<DefId, CallHolders>>,
    /// the types of arrays of links that are counted as links held by the variable that holds the array (bags,
    /// [`super::index`])
    bags: &'a BTreeSet<TyId>,
}

impl<'a> Callers<'a> {
    pub(super) fn new(rel: &'a TypeRel<'a>, bodies: &'a FxHashMap<DefId, Body>, bags: &'a BTreeSet<TyId>) -> Callers<'a> {
        Callers { rel, bodies, callers: OnceCell::new(), held: OnceCell::new(), linked: OnceCell::new(), bags }
    }

    /// The functions from which `f` is reached by calls, also through pointers and by foreign code, by the destructors
    /// that destructions run, and by the tasks they start (`f` itself: it may be running further up).
    fn reaching(&self, f: DefId) -> BTreeSet<DefId> {
        let graph = self.callers.get_or_init(|| CallGraph::of(self.rel, self.bodies));
        let mut reaching: BTreeSet<DefId> = [f].into_iter().collect();
        let mut pending = vec![f];
        while let Some(g) = pending.pop() {
            for c in graph.callers(g) {
                if reaching.insert(c) {
                    pending.push(c);
                }
            }
        }
        reaching
    }

    /// The holders at the calls of every body, of the locals `wanted` says.
    fn holders(
        &self,
        cell: &'a OnceCell<FxHashMap<DefId, CallHolders>>,
        wanted: &dyn Fn(&Body, Local) -> bool,
    ) -> &'a FxHashMap<DefId, CallHolders> {
        cell.get_or_init(|| {
            let of = |body: &Body| holders_across_calls(self.rel, body, &|l| wanted(body, l));
            self.bodies.iter().map(|(d, body)| (*d, of(body))).collect()
        })
    }

    /// The types of the locals of functions that may be *calling* `f` (directly or through other functions; `f`
    /// itself may be running further up) which may hold a value at a call from which `f` can be reached.
    pub(super) fn held_by_callers(&'a self, f: DefId) -> Vec<TyId> {
        let reaching = self.reaching(f);
        let mut out = BTreeSet::new();
        for (d, holders) in self.holders(&self.held, &|_, _| true) {
            let body = &self.bodies[d];
            for (callee, held) in holders {
                if callee.is_none_or(|c| reaching.contains(&c)) {
                    out.extend(held.iter().map(|l| body.locals[l.0 as usize].ty));
                }
            }
        }
        out.into_iter().collect()
    }

    /// The heap root types that a counted link held by a local of a function that may be *calling* `f` (directly
    /// or through other functions) may point into: the possible roots (by the link's target type) of every counted
    /// holder that may hold a link at a call from which `f` can be reached (a call through a pointer, or a
    /// destructor run, may reach every function). A destruction check of `f` on other roots reads counts to which
    /// only stored links and the locals of `f` contribute; the window check accounts for both. (A bag is such a
    /// holder too; its links may point anywhere.)
    pub(super) fn unbound_roots(&'a self, f: DefId) -> TySet {
        let reaching = self.reaching(f);
        let rel = self.rel;
        let linkish = |body: &Body, l: Local| {
            let ty = body.locals[l.0 as usize].ty;
            rel.is_linkish(ty) || self.bags.contains(&ty)
        };
        let mut out = TySet::default();
        for (d, holders) in self.holders(&self.linked, &linkish) {
            let body = &self.bodies[d];
            for (callee, held) in holders {
                if callee.is_some_and(|c| !reaching.contains(&c)) {
                    continue;
                }
                for l in held.iter().filter(|l| !body.uncounted_links.contains(l)) {
                    match link_target(rel, body.locals[l.0 as usize].ty) {
                        Some(target) => out.extend(&rel.heap_containers(target)),
                        None => out.all = true,
                    }
                }
            }
        }
        out
    }
}

/// For every call of the body and every destructor that a destruction runs: the function that is called (`None`
/// if it is not known: a call through a pointer, the destruction of a value of unknown type) and the locals of the
/// wanted kind (`wanted`: of link type, for the callers) that may hold a value meanwhile.
fn holders_across_calls(
    rel: &TypeRel,
    body: &Body,
    wanted: &dyn Fn(Local) -> bool,
) -> CallHolders {
    let linkish = wanted;
    let read = |held: &mut Held, o: &Operand| {
        if let Operand::Move(p) = o
            && let Some(l) = p.whole_local()
        {
            held.remove(&l);
        }
    };
    // (a write to a part of the variable fills it too; a write behind a pointer or to an element does not)
    let write = |held: &mut Held, dest: &Place| {
        let inline = dest.global.is_none()
            && matches!(rel.first_crossing(&body.locals, dest), (_, crate::passes::hbc::types::Crossing::None));
        if inline && linkish(dest.local) {
            held.insert(dest.local);
        }
    };
    let statement = |held: &mut Held, st: &StatementKind| {
        match st {
            StatementKind::Assign(dest, rv) => {
                rv.operands().into_iter().for_each(|o| read(held, o));
                write(held, dest);
            }
            StatementKind::SetNone(p) => {
                if let Some(l) = p.whole_local() {
                    held.remove(&l);
                }
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                held.remove(l);
            }
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => {
                // (a local of which a part outlives the group still holds it)
                for l in ended_locals(body, st) {
                    held.remove(&l);
                }
            }
            _ => {}
        }
    };
    // (intrinsics that run no code of the program: no function is called from them)
    let quiet = |callee: &Callee| {
        use crate::datastructures::ir::hir::Intrinsic;
        crate::passes::hbc::facts::is_transparent(callee)
            || matches!(callee, Callee::Intrinsic { kind, .. } if kind.is_memory_predicate())
            || matches!(callee, Callee::Intrinsic {
                kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve | Intrinsic::Replace | Intrinsic::Swap, ..
            })
    };
    // the holders at the call that ends the block (after its arguments are moved), and after it
    let terminator = |held: &mut Held, t: &TerminatorKind| -> Option<(Option<DefId>, Held)> {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return None };
        args.iter().for_each(|o| read(held, o));
        let known = match callee {
            Callee::Fn(f) => Some(*f),
            _ => None,
        };
        let during = (!quiet(callee)).then(|| (known, held.clone()));
        write(held, destination);
        during
    };
    let transfer = |b: usize, s: &Held| {
        let mut held = s.clone();
        let bb = &body.blocks[b];
        for st in &bb.statements {
            statement(&mut held, &st.kind);
        }
        terminator(&mut held, &bb.terminator.kind);
        crate::passes::hbc::dataflow::same_on_all_edges(body, b, Some(held))
    };
    let join = |acc: &mut Held, new: &Held| {
        let before = acc.len();
        acc.extend(new.iter().copied());
        acc.len() != before
    };
    let params: Held = (1..=body.arg_count).map(|i| Local(i as u32)).filter(|l| linkish(*l)).collect();
    let mut out = Vec::new();
    for (b, s) in crate::passes::hbc::dataflow::forward(body, params, &join, &transfer).into_iter().enumerate() {
        let Some(mut held) = s else { continue };
        let bb = &body.blocks[b];
        for st in &bb.statements {
            out.extend(holders_across_destructors(rel, body, &st.kind, &held));
            statement(&mut held, &st.kind);
        }
        out.extend(terminator(&mut held, &bb.terminator.kind));
    }
    out
}

/// The destructors that the statement `st` runs, with the holders meanwhile, where `held` are those before it.
///
/// The destructors of a destruction group run one after the other before anything of the group is freed. So while
/// one of them runs, all members still hold their values, also the other parts of its own member: with
/// `struct Pair(Tree t, ?*mut Node n)`, the destructor of `t` can meet links that are stored in what `n` owns.
fn holders_across_destructors(rel: &TypeRel, body: &Body, st: &StatementKind, held: &Held) -> CallHolders {
    let mut out = CallHolders::new();
    for p in destroyed_values(st) {
        match rel.place_ty(&body.locals, p) {
            Some(t) => out.extend(rel.destructors(t).into_iter().map(|d| (Some(d), held.clone()))),
            None => out.push((None, held.clone())),
        }
    }
    out
}
