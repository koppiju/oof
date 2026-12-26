//! The destruction of the globals (book: `items/globals.md`, "Teardown order"): the code that runs while the globals
//! are destroyed must not reach the storage of a global that is destroyed already.
//!
//! The globals are destroyed in the reverse order of their initialization: the `@tls` globals of a thread when it
//! ends (those of the main thread after `main` returns), then the globals shared by all threads. Destroying a
//! global runs the `@implicit` destructors of its value and of everything it owns, and frees what it owns after the
//! last of them, like every destruction (`c_parts::destruction`): a link from one part of the value into another is
//! valid while they run. No lifetime check guards it, since nothing but the destruction itself runs any more. The
//! only code that runs after a global `H` is destroyed is therefore the code run by the destruction of the globals
//! destroyed after it: the destructors of their values and what these call (*teardown code*). For the global `G`
//! whose destruction runs it, teardown code must not
//!
//! 1. use a global that is destroyed before `G` and *frees* something (it owns heap storage or its value has a
//!    destructor), or `G` itself: its storage is freed or being taken apart (**E1**, like an initializer that reads
//!    a global initialized after it, `mir_build::init_order`);
//! 2. follow a link it finds in `G`'s value or in a global it uses (also through links found there), if the link
//!    may point into the storage of a global destroyed before `G` (**E2**). After `main` returns, all storage that
//!    is still alive belongs to the globals, so the target types of the links that can be found decide: a link
//!    whose target type may lie inline in such a global or in heap storage it owns may dangle.
//!
//! *Soundness.* Teardown code of `G` obtains a pointer into storage of a destroyed global `H` only by naming `H`
//! (excluded by 1), by following a link stored before `H` was destroyed (excluded by 2, by types: the stored link
//! points into storage of `H`, so its target type lies inline in `H` or in heap storage `H` owns), or through code
//! it does not see (a raw pointer: unsafe code). Links that teardown code creates itself point into storage that it
//! reaches in one of these ways. Calls that name no function reach those of [`Unnamed`].

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::foreign_calls::{ForeignCall, Run, Unnamed, calls_back};
use super::summaries::{body_runs, destroyed_places};
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Callee, Operand, Place, Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use super::lifetime::rt_places;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

/// Where teardown code uses a global: the function and the span of the statement.
#[derive(Debug, Clone, Copy)]
struct Use {
    func: DefId,
    span: Span,
    /// the last foreign call on the way to the function, if it is reached through one
    through: Option<ForeignCall>,
}

/// The errors of the globals whose destruction runs code that may reach destroyed globals.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>) -> Vec<Diag> {
    let typed = rel.tcx.typed;
    let order = Order::of(rel);
    let unnamed = Unnamed::of(rel, bodies);
    let mut diags = Vec::new();
    for &g in &order.destroyed {
        let destructors = rel.destructors(typed.statics[&g].0);
        if destructors.is_empty() {
            continue;
        }
        let uses = global_uses(rel, bodies, &destructors, &unnamed);
        let before = order.before(g);
        let d = match uses.iter().find(|(h, _)| before.contains(h)) {
            Some((h, at)) => use_error(program, &order, g, *h, *at, &destructors),
            None => {
                // the links found in `g`'s value, then those found in each global the teardown code uses
                let sources = std::iter::once((g, None)).chain(uses.iter().map(|(h, at)| (*h, Some(*at))));
                let mut dangling = sources.filter_map(|(src, at)| {
                    let h = dangling_target(rel, &order, g, &before, typed.statics[&src].0)?;
                    Some((h, at.map(|at| (src, at))))
                });
                match dangling.next() {
                    Some((h, found)) => link_error(program, &order, g, h, found, &destructors),
                    None => continue,
                }
            }
        };
        diags.push(d);
    }
    diags
}

/// The teardown order of the globals.
struct Order<'r> {
    rel: &'r TypeRel<'r>,
    /// the globals whose value has a destructor or owns heap storage, in the order of their destruction (the
    /// `@tls` globals of the main thread first)
    destroyed: Vec<DefId>,
}

impl<'r> Order<'r> {
    fn of(rel: &'r TypeRel<'r>) -> Order<'r> {
        let typed = rel.tcx.typed;
        let frees = |g: &DefId| {
            let ty = typed.statics[g].0;
            rel.has_owners(ty) || !rel.destructors(ty).is_empty()
        };
        let in_group = move |tls: bool| move |g: &DefId| typed.tls_statics.contains(g) == tls;
        let group = |tls: bool| typed.init_order.iter().rev().copied().filter(in_group(tls));
        let destroyed = group(true).chain(group(false)).filter(frees).collect();
        Order { rel, destroyed }
    }

    /// The globals that free something and are destroyed before `g` (on its thread, for a `@tls` global), and `g`
    /// itself.
    fn before(&self, g: DefId) -> BTreeSet<DefId> {
        let position = self.destroyed.iter().position(|d| *d == g).unwrap_or(0);
        let earlier = self.destroyed[..=position].iter().copied();
        // a `@tls` global is destroyed on the thread that ends, before any global shared by all threads
        earlier.filter(|h| !self.tls(g) || self.tls(*h)).collect()
    }

    /// Whether `g` is a `@tls` global.
    fn tls(&self, g: DefId) -> bool {
        self.rel.tcx.typed.tls_statics.contains(&g)
    }

    /// The change that lets `g` be destroyed before `h`, which is destroyed before it now, for the diagnostics.
    fn destroy_first(&self, program: &Program, g: DefId, h: DefId) -> String {
        let runs = |d: &DefId| self.rel.tcx.typed.runtime_inits.contains(d);
        let (g_name, h_name) = (&program.def(g).name, &program.def(h).name);
        match !runs(&g) && runs(&h) {
            // the globals with constant values are initialized before all others, wherever they are declared
            true => format!(
                "declare `{g_name}` after `{h_name}` and compute its value in a function (`{g_name} = initial()`): a \
                 global with a constant value is initialized before those whose initializers run"
            ),
            false => format!("declare `{h_name}` before `{g_name}`"),
        }
    }

    /// When `g` is destroyed, for the diagnostics.
    fn when(&self, g: DefId) -> &'static str {
        match self.tls(g) {
            true => "when its thread ends",
            false => "after `main` returns and the `@tls` globals of the main thread are destroyed",
        }
    }
}

/// The globals that the `destructors` and the functions they call use, each with its first use (`unnamed`: what
/// the calls run that name no function). A task started there has `@tls` globals of its own.
fn global_uses(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    destructors: &BTreeSet<DefId>,
    unnamed: &Unnamed,
) -> BTreeMap<DefId, Use> {
    let tls = &rel.tcx.typed.tls_statics;
    let mut seen: HashSet<(DefId, bool)> = HashSet::new();
    let mut work: Vec<(DefId, bool, Option<ForeignCall>)> = destructors.iter().map(|d| (*d, false, None)).collect();
    let mut uses = BTreeMap::new();
    while let Some((f, in_task, through)) = work.pop() {
        if !seen.insert((f, in_task)) {
            continue;
        }
        let Some(body) = bodies.get(&f) else {
            // (a foreign function reached through a pointer)
            let back = calls_back(rel, f).map(|run| unnamed.targets(run)).unwrap_or_default();
            work.extend(back.iter().map(|c| (*c, in_task, through)));
            continue;
        };
        for (g, span) in mentioned_globals(body) {
            if !(in_task && tls.contains(&g)) {
                uses.entry(g).or_insert(Use { func: f, span, through });
            }
        }
        for run in body_runs(rel, body) {
            match run {
                // (what a foreign function calls back is a run of its own)
                Run::Fn(c) if bodies.contains_key(&c) => work.push((c, in_task, through)),
                Run::Fn(_) => {}
                Run::Pointer => work.extend(unnamed.targets(run).iter().map(|c| {
                    (*c, in_task, ForeignCall::through_pointer(rel, body, *c).or(through))
                })),
                Run::Foreign(_) => {
                    let call = ForeignCall::below(rel, bodies, [f]);
                    work.extend(unnamed.targets(run).iter().map(|c| (*c, in_task, call)));
                }
            }
        }
        for bb in &body.blocks {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &bb.terminator.kind {
                work.push((s.func, true, through));
            }
        }
    }
    uses
}

/// The globals a body names, each with the span of a statement or terminator naming it.
fn mentioned_globals(body: &Body) -> Vec<(DefId, Span)> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            out.extend(statement_places(st).into_iter().filter_map(|p| p.global).map(|g| (g, st.origin.span)));
        }
        let at = bb.terminator.origin.span;
        out.extend(terminator_places(&bb.terminator).into_iter().filter_map(|p| p.global).map(|g| (g, at)));
    }
    out
}

/// The places a statement names.
pub(super) fn statement_places(st: &Statement) -> Vec<&Place> {
    match &st.kind {
        StatementKind::Assign(dest, rv) => {
            let ops = rv.operands().into_iter().filter_map(Operand::place);
            std::iter::once(dest).chain(rv.place()).chain(ops).collect()
        }
        StatementKind::SetNone(p) | StatementKind::EmptyObligation(p) => vec![p],
        StatementKind::Rt(op) => rt_places(&op.kind),
        StatementKind::ReleaseLocks { targets } => targets.iter().map(|(p, _)| p).collect(),
        StatementKind::ReleaseInner { root, places, .. } => std::iter::once(root).chain(places).collect(),
        StatementKind::CondObligation(c) => c.places(),
        kind => destroyed_places(kind).map_or_else(Vec::new, |(places, _)| places.iter().collect()),
    }
}

/// The places a terminator names.
pub(super) fn terminator_places(t: &Terminator) -> Vec<&Place> {
    match &t.kind {
        TerminatorKind::If { cond: op, .. } | TerminatorKind::Switch { value: op, .. } => {
            op.place().into_iter().collect()
        }
        TerminatorKind::PanicError { error, text, .. } => {
            error.place().into_iter().chain(text.iter().filter_map(Operand::place)).collect()
        }
        TerminatorKind::Call { callee, args, destination, .. } => {
            let pointer = match callee {
                Callee::Indirect(f) => f.place(),
                _ => None,
            };
            args.iter().filter_map(Operand::place).chain(pointer).chain(std::iter::once(destination)).collect()
        }
        _ => Vec::new(),
    }
}

/// A global destroyed before `g` (other than `g`) into whose storage a link may point that the teardown code of `g`
/// finds in a value of type `source`: `g`'s value or a global it uses (see the module documentation, rule 2).
fn dangling_target(rel: &TypeRel, order: &Order, g: DefId, before: &BTreeSet<DefId>, source: TyId) -> Option<DefId> {
    let statics = &rel.tcx.typed.statics;
    let targets = found_link_targets(rel, source);
    let mut destroyed = order.destroyed.iter().copied().filter(|h| *h != g && before.contains(h));
    destroyed.find(|h| {
        let ty = statics[h].0;
        let owned = rel.heap_roots_of_value(ty);
        targets.as_ref().is_none_or(|ts| {
            ts.iter().any(|x| rel.may_lie_in(*x, ty) || rel.heap_containers(*x).intersects(&owned))
        })
    })
}

/// The target types of the links that can be found in a value of type `source`, also through the links found
/// there; `None` if a value of unknown type may be found.
fn found_link_targets(rel: &TypeRel, source: TyId) -> Option<BTreeSet<TyId>> {
    let mut seen = BTreeSet::new();
    let mut targets = BTreeSet::new();
    let mut work = vec![source];
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        for x in rel.carried_link_targets(t)? {
            targets.insert(x);
            work.push(x);
        }
    }
    Some(targets)
}

/// The labels shared by both errors: the destructors that the destruction of `g` runs.
fn with_destructors(mut d: Diag, program: &Program, g: DefId, destructors: &BTreeSet<DefId>) -> Diag {
    let name = &program.def(g).name;
    for f in destructors {
        let def = program.def(*f);
        d = d.label(def.module, def.span, format!("`{}` runs when `{name}` is destroyed", item_path(program, *f)));
    }
    d
}

/// The error for teardown code of `g` that uses the global `h`, destroyed before `g` (or `g` itself), at `at`.
fn use_error(program: &Program, order: &Order, g: DefId, h: DefId, at: Use, destructors: &BTreeSet<DefId>) -> Diag {
    let (gd, hd) = (program.def(g), program.def(h));
    let msg = match g == h {
        true => format!("the destruction of `{}` runs code that uses `{}` itself", gd.name, gd.name),
        false => {
            format!("the destruction of `{}` runs code that uses `{}`, which is destroyed before it", gd.name, hd.name)
        }
    };
    let used = format!("`{}` is used here, in `{}`", hd.name, item_path(program, at.func));
    let mut d = Diag::error(def_module(program, at.func), at.span, msg)
        .local_label(at.span, used)
        .label(gd.module, gd.span, format!("`{}` is destroyed {}", gd.name, order.when(g)));
    if g != h {
        d = d.label(hd.module, hd.span, format!("`{}` is destroyed before `{}`", hd.name, gd.name));
    }
    let d = with_destructors(d, program, g, destructors).note(TEARDOWN_ORDER);
    let d = at.through.into_iter().fold(d, |d, call| call.explain(program, d));
    match g == h {
        true => d.hint(format!("do not use `{}` in the destructors of its value", gd.name)),
        false if order.tls(h) && !order.tls(g) => d.hint(format!(
            "do not use `{}` in the destructors of `{}`'s value: a global shared by all threads is destroyed after \
             the `@tls` globals",
            hd.name, gd.name
        )),
        false => d.hint(format!(
            "{}, or do not use `{}` in the destructors of `{}`'s value",
            order.destroy_first(program, g, h),
            hd.name,
            gd.name
        )),
    }
}

/// The error for teardown code of `g` that may follow a link into the storage of `h`, destroyed before `g`, found in
/// `g`'s value or (`found`) in a global it uses, with the first use.
fn link_error(
    program: &Program,
    order: &Order,
    g: DefId,
    h: DefId,
    found: Option<(DefId, Use)>,
    destructors: &BTreeSet<DefId>,
) -> Diag {
    let (gd, hd) = (program.def(g), program.def(h));
    let msg = format!(
        "the destruction of `{}` runs code that may follow a link into `{}`, which is destroyed before it",
        gd.name, hd.name
    );
    let mut d = Diag::error(gd.module, gd.span, msg)
        .local_label(gd.span, format!("`{}` is destroyed after `{}`", gd.name, hd.name))
        .label(hd.module, hd.span, format!("links into the storage of `{}` dangle once it is destroyed", hd.name));
    let holder = match found {
        Some((src, at)) => {
            let sd = program.def(src);
            let used = format!("`{}` is used here, in `{}`", sd.name, item_path(program, at.func));
            d = d
                .label(sd.module, sd.span, format!("`{}` can hold a link into the storage of `{}`", sd.name, hd.name))
                .label(def_module(program, at.func), at.span, used);
            format!("`{}`, which the destructors use,", sd.name)
        }
        None => format!("`{}`'s value", gd.name),
    };
    let through = found.and_then(|(_, at)| at.through);
    let d = through.into_iter().fold(d, |d, call| call.explain(program, d));
    with_destructors(d, program, g, destructors)
        .note(format!(
            "{holder} can hold links of a type that may point into the storage of `{}`; the destructors may follow \
             them after `{}` is destroyed",
            hd.name, hd.name
        ))
        .note(TEARDOWN_ORDER)
        .hint(format!("{}, so that `{}` is destroyed first", order.destroy_first(program, g, h), gd.name))
}

const TEARDOWN_ORDER: &str = "the globals are destroyed in the reverse order of their initialization: the `@tls` \
    globals of a thread when it ends (those of the main thread after `main` returns), then the globals shared by all \
    threads; the storage of a destroyed global is freed";
