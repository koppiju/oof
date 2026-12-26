//! What the functions that may be calling a function hold while it runs: the premises of a destruction proof
//! about the variables of calling functions ([`super::Candidates::proven_checks`]).
//!
//! The call graph is built once for the program ([`CallGraph`]). What is held at a call counts for the function called
//! and for everything that runs below it: one pass over the strongly connected components, callers first, gathers it
//! for all functions ([`CallGraph::gather`]).
//!
//! A call through a pointer or of a foreign function that may call back runs one of the functions that are called
//! indirectly ([`Target::Unknown`]). It runs a destructor only through one of them: the function called has its own
//! edges to the destructors of what it destroys. Where the destroyed value has no known type, these are the destructors
//! of all types ([`TypeRel::place_destructors`]).

use std::cell::OnceCell;
use std::collections::BTreeSet;

use super::link_target;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Remedy};
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::foreign_calls::{noescape_hint, runs};
use crate::passes::hbc::summaries::{destroyed_values, ended_locals};
use crate::passes::hbc::task_code::task_code;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::{graph, items};

/// What a call runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Target {
    Fn(DefId),
    /// one of the functions that calls of unknown functions may run ([`TypeRel::called_indirectly`])
    Unknown,
    /// code that no call names, on this thread or on another (a task that runs meanwhile): what is held at such a call
    /// counts for every function. What the functions above the call hold does not need to: the task has an edge from
    /// its starter, and other tasks reach only storage that is isolated or `sync`, into which none of them holds a link
    Anywhere,
}

/// What a call runs. (What runs on the thread of a task runs while the functions that wait for it still hold their
/// links.)
fn targets(rel: &TypeRel, callee: &Callee) -> Vec<Target> {
    match callee {
        Callee::Fn(_) | Callee::Indirect(_) => {
            runs(rel, callee).into_iter().map(|run| run.named().map_or(Target::Unknown, Target::Fn)).collect()
        }
        Callee::Spawn(spawn) => {
            task_code(rel, spawn.func).into_iter().map(Target::Fn).chain([Target::Anywhere]).collect()
        }
        Callee::Intrinsic { .. } => vec![Target::Anywhere],
    }
}

/// The call graph of the program, backwards.
struct CallGraph {
    /// the node of every target
    nodes: FxHashMap<Target, usize>,
    /// the nodes that call each node
    callers: Vec<Vec<usize>>,
    /// the strongly connected components, callers first
    components: Vec<Vec<usize>>,
    /// the component of each node
    component: Vec<usize>,
}

impl CallGraph {
    /// The calls of the program. `unknown`: with those that calls of unknown functions run.
    fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, unknown: bool) -> CallGraph {
        let mut calls: BTreeSet<(Target, Target)> = BTreeSet::new();
        for (d, body) in bodies {
            for bb in &body.blocks {
                let destroyed = bb.statements.iter().flat_map(|st| destroyed_values(&st.kind));
                let destructors = destroyed.flat_map(|p| rel.place_destructors(&body.locals, p)).map(Target::Fn);
                calls.extend(destructors.map(|t| (Target::Fn(*d), t)));
                if let TerminatorKind::Call { callee, .. } = &bb.terminator.kind {
                    calls.extend(targets(rel, callee).into_iter().map(|t| (Target::Fn(*d), t)));
                }
            }
        }
        if unknown {
            calls.extend(rel.called_indirectly(bodies).into_iter().map(|f| (Target::Unknown, Target::Fn(f))));
        }

        let targets: BTreeSet<Target> =
            calls.iter().flat_map(|(from, to)| [*from, *to]).chain(bodies.keys().map(|d| Target::Fn(*d))).collect();
        let nodes: FxHashMap<Target, usize> = targets.into_iter().enumerate().map(|(i, t)| (t, i)).collect();
        let mut callers = vec![Vec::new(); nodes.len()];
        for (from, to) in &calls {
            callers[nodes[to]].push(nodes[from]);
        }
        // (a component comes after those that it reaches: here, a function after its callers)
        let components = graph::components(&callers);
        let mut component = vec![0; nodes.len()];
        for (k, members) in components.iter().enumerate() {
            members.iter().for_each(|n| component[*n] = k);
        }
        CallGraph { nodes, callers, components, component }
    }

    /// What is held above every component, from what is held at the calls of every target (`held`).
    fn gather(&self, held: &FxHashMap<Target, TySet>) -> Vec<TySet> {
        let mut at = vec![TySet::default(); self.nodes.len()];
        for (target, types) in held {
            if let Some(n) = self.nodes.get(target) {
                at[*n].extend(types);
            }
        }
        let mut above: Vec<TySet> = Vec::with_capacity(self.components.len());
        for (k, members) in self.components.iter().enumerate() {
            let mut here = TySet::default();
            members.iter().for_each(|n| here.extend(&at[*n]));
            let callers = members.iter().flat_map(|n| &self.callers[*n]).map(|c| self.component[*c]);
            let outside: BTreeSet<usize> = callers.filter(|c| *c != k).collect();
            outside.into_iter().for_each(|c| here.extend(&above[c]));
            above.push(here);
        }
        above
    }

    /// The component of the function.
    fn component_of(&self, f: DefId) -> usize {
        self.component[self.nodes[&Target::Fn(f)]]
    }
}

/// A call of functions that the compiler does not know.
#[derive(Debug, Clone, Copy)]
pub(super) struct UnknownCall {
    /// the function that calls
    owner: DefId,
    span: Span,
    /// the foreign function called; `None` for a call through a pointer
    foreign: Option<DefId>,
    /// the check stays because of other such calls too
    among_others: bool,
}

impl UnknownCall {
    /// Why a destruction below the call stays checked, and what to change.
    pub(super) fn reason(self, rel: &TypeRel) -> Reason {
        let (program, tcx) = (rel.tcx.program, &rel.tcx);
        let (file, line, column) = items::short_location(program, tcx.def_module(self.owner), self.span.lo);
        let at = format!("in `{}` ({file}:{line}:{column})", items::item_path(program, self.owner));
        let below = "may run this destruction while a variable of a calling function still holds a link into the \
                     destroyed value or the object the link lies in";
        let (mut detail, hint) = match self.foreign {
            Some(f) => {
                let name = &program.def(f).name;
                let hint = match noescape_hint(program, f) {
                    None => "end the uses of the link before the call.".to_string(),
                    Some(hint) => format!("{hint}; else end the uses of the link before the call."),
                };
                (format!("the C function `{name}`, called {at}, may call back into the program, and such a call {below}"), hint)
            }
            None => (
                format!("the call through a function pointer {at} may run any function whose address is taken, and such a \
                         call {below}"),
                "end the uses of the link before the call through the function pointer, or call the function by its name."
                    .to_string(),
            ),
        };
        if self.among_others {
            detail.push_str("; other calls of unknown functions may do so too");
        }
        Reason::new(ReasonKind::UnknownCaller, detail).remedy(Some(Remedy { hint, insertion: None }))
    }
}

/// Types that the variables of the functions above every function hold.
pub(super) struct Held {
    /// what is held at the calls of every target
    at: FxHashMap<Target, TySet>,
    /// what is held at every call of unknown functions
    unknown: Vec<(UnknownCall, TySet)>,
    /// what is held above every component of the call graph
    above: Vec<TySet>,
    /// the same if the calls of unknown functions ran nothing, for [`Callers::behind_unknown`]
    known: OnceCell<Vec<TySet>>,
}

impl Held {
    /// Whether one of the types held anywhere satisfies `any`.
    fn anywhere(&self, any: &dyn Fn(&TySet) -> bool) -> bool {
        self.at.get(&Target::Anywhere).is_some_and(any)
    }
}

/// What the callers of every function hold, built on first use.
pub(super) struct Callers<'a> {
    rel: &'a TypeRel<'a>,
    bodies: &'a FxHashMap<DefId, Body>,
    graph: OnceCell<CallGraph>,
    /// the call graph if the calls of unknown functions ran nothing
    known: OnceCell<CallGraph>,
    values: OnceCell<Held>,
    linked: OnceCell<Held>,
    /// the types of arrays of links that are counted as links held by the variable that holds the array (bags,
    /// [`super::index`])
    bags: &'a BTreeSet<TyId>,
}

impl<'a> Callers<'a> {
    pub(super) fn new(rel: &'a TypeRel<'a>, bodies: &'a FxHashMap<DefId, Body>, bags: &'a BTreeSet<TyId>) -> Callers<'a> {
        let (graph, known, values, linked) = (OnceCell::new(), OnceCell::new(), OnceCell::new(), OnceCell::new());
        Callers { rel, bodies, graph, known, values, linked, bags }
    }

    fn graph(&self) -> &CallGraph {
        self.graph.get_or_init(|| CallGraph::of(self.rel, self.bodies, true))
    }

    /// Gathers what the locals `wanted` says contribute (`add`) at the calls at which they may hold a value.
    fn gather(&self, wanted: &dyn Fn(&Body, Local) -> bool, add: &dyn Fn(&Body, Local, &mut TySet)) -> Held {
        let mut at: FxHashMap<Target, TySet> = FxHashMap::default();
        let mut unknown = Vec::new();
        let mut bodies: Vec<(&DefId, &Body)> = self.bodies.iter().collect();
        bodies.sort_by_key(|(d, _)| **d);
        for (owner, body) in bodies {
            for call in holders_across_calls(self.rel, body, &|l| wanted(body, l)) {
                let mut types = TySet::default();
                call.held.into_iter().for_each(|l| add(body, l, &mut types));
                call.targets.iter().for_each(|t| at.entry(*t).or_default().extend(&types));
                if call.targets.contains(&Target::Unknown) {
                    unknown.push((UnknownCall { owner: *owner, span: call.span, foreign: call.function, among_others: false }, types));
                }
            }
        }
        let above = self.graph().gather(&at);
        Held { at, unknown, above, known: OnceCell::new() }
    }

    /// The types of the variables that may hold a value at a call from which a function can be reached.
    pub(super) fn values(&self) -> &Held {
        let add = |body: &Body, l: Local, types: &mut TySet| _ = types.set.insert(body.locals[l.0 as usize].ty);
        self.values.get_or_init(|| self.gather(&|_, _| true, &add))
    }

    /// The heap root types that a counted link held by a variable may point into at a call from which a function can be
    /// reached: the possible roots (by the link's target type) of every counted holder that may hold a link there. A
    /// destruction check on other roots reads counts to which only stored links and the locals of its own function
    /// contribute; the window check accounts for both. (A bag is such a holder too; its links may point anywhere.)
    pub(super) fn linked(&self) -> &Held {
        let rel = self.rel;
        let wanted = |body: &Body, l: Local| {
            let ty = body.locals[l.0 as usize].ty;
            (rel.is_linkish(ty) || self.bags.contains(&ty)) && !body.uncounted_links.contains(&l)
        };
        let add = |body: &Body, l: Local, roots: &mut TySet| match link_target(rel, body.locals[l.0 as usize].ty) {
            Some(target) => roots.extend(&rel.heap_containers(target)),
            None => roots.all = true,
        };
        self.linked.get_or_init(|| self.gather(&wanted, &add))
    }

    /// Whether a function that may be *calling* `f` (directly or through other functions; `f` itself may be running
    /// further up) holds something that satisfies `any`.
    pub(super) fn hold(&self, held: &Held, f: DefId, any: &dyn Fn(&TySet) -> bool) -> bool {
        held.anywhere(any) || any(&held.above[self.graph().component_of(f)])
    }

    /// If [`Self::hold`] is true only because of the calls of unknown functions: the first such call below a variable
    /// that satisfies `any`.
    pub(super) fn behind_unknown(&self, held: &Held, f: DefId, any: &dyn Fn(&TySet) -> bool) -> Option<UnknownCall> {
        let known = self.known.get_or_init(|| CallGraph::of(self.rel, self.bodies, false));
        let above = held.known.get_or_init(|| known.gather(&held.at));
        if held.anywhere(any) || any(&above[known.component_of(f)]) {
            return None;
        }
        let below = |(call, here): &&(UnknownCall, TySet)| any(here) || any(&above[known.component_of(call.owner)]);
        let mut calls = held.unknown.iter().filter(below).map(|(call, _)| *call);
        let first = calls.next()?;
        Some(UnknownCall { among_others: calls.next().is_some(), ..first })
    }
}

/// A call, or the destructors that a destruction runs, and the variables that may hold a value meanwhile.
struct HoldingCall {
    targets: Vec<Target>,
    /// the function called by its name, to name it in the report if it is a C function
    function: Option<DefId>,
    span: Span,
    held: Locals,
}

/// The locals of a body that may hold a value.
type Locals = BTreeSet<Local>;

/// The calls and destructions of the body that run functions, with the locals of the wanted kind (`wanted`) that may
/// hold a value meanwhile.
fn holders_across_calls(
    rel: &TypeRel,
    body: &Body,
    wanted: &dyn Fn(Local) -> bool,
) -> Vec<HoldingCall> {
    let linkish = wanted;
    let read = |held: &mut Locals, o: &Operand| {
        if let Operand::Move(p) = o
            && let Some(l) = p.whole_local()
        {
            held.remove(&l);
        }
    };
    // (a write to a part of the variable fills it too; a write behind a pointer or to an element does not)
    let write = |held: &mut Locals, dest: &Place| {
        let inline = dest.global.is_none()
            && matches!(rel.first_crossing(&body.locals, dest), (_, crate::passes::hbc::types::Crossing::None));
        if inline && linkish(dest.local) {
            held.insert(dest.local);
        }
    };
    let statement = |held: &mut Locals, st: &StatementKind| {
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
    // the call that ends the block, with the holders after its arguments are moved
    let terminator = |held: &mut Locals, t: &Terminator| -> Option<HoldingCall> {
        let TerminatorKind::Call { callee, args, destination, .. } = &t.kind else { return None };
        args.iter().for_each(|o| read(held, o));
        let during = (!quiet(callee)).then(|| HoldingCall {
            targets: targets(rel, callee),
            function: match callee {
                Callee::Fn(f) => Some(*f),
                _ => None,
            },
            span: t.origin.span,
            held: held.clone(),
        });
        write(held, destination);
        during
    };
    let transfer = |b: usize, s: &Locals| {
        let mut held = s.clone();
        let bb = &body.blocks[b];
        for st in &bb.statements {
            statement(&mut held, &st.kind);
        }
        terminator(&mut held, &bb.terminator);
        crate::passes::hbc::dataflow::same_on_all_edges(body, b, Some(held))
    };
    let join = |acc: &mut Locals, new: &Locals| {
        let before = acc.len();
        acc.extend(new.iter().copied());
        acc.len() != before
    };
    let params: Locals = (1..=body.arg_count).map(|i| Local(i as u32)).filter(|l| linkish(*l)).collect();
    let mut out = Vec::new();
    for (b, s) in crate::passes::hbc::dataflow::forward(body, params, &join, &transfer).into_iter().enumerate() {
        let Some(mut held) = s else { continue };
        let bb = &body.blocks[b];
        for st in &bb.statements {
            out.extend(destructor_call(rel, body, st, &held));
            statement(&mut held, &st.kind);
        }
        out.extend(terminator(&mut held, &bb.terminator));
    }
    out
}

/// The destructors that the statement `st` runs as one call, with the holders meanwhile: `held`, those before it.
///
/// The destructors of a destruction group run one after the other before anything of the group is freed. So while
/// one of them runs, all members still hold their values, also the other parts of its own member: with
/// `struct Pair(Tree t, ?*mut Node n)`, the destructor of `t` can meet links that are stored in what `n` owns.
fn destructor_call(rel: &TypeRel, body: &Body, st: &Statement, held: &Locals) -> Option<HoldingCall> {
    let destroyed = destroyed_values(&st.kind).into_iter();
    let destructors: BTreeSet<DefId> = destroyed.flat_map(|p| rel.place_destructors(&body.locals, p)).collect();
    let targets: Vec<Target> = destructors.into_iter().map(Target::Fn).collect();
    (!targets.is_empty()).then(|| HoldingCall { targets, function: None, span: st.origin.span, held: held.clone() })
}
