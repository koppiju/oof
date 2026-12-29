//! Caller facts on link parameters (D243): "the target of the parameter is under no *foreign* view while the
//! function runs".
//!
//! A function analysed alone must assume that its callers hold views on whatever its link parameters point to
//! ([`super::views::under_views`]); a function run as a task even runs under every view of the program. Yet the
//! typical task is given a link to a local of the code that spawns it, `thread::spawn adapt(&mut n)`, and the only
//! view on `n` while it runs is its own: the view the spawn registers so that the *spawning* code cannot touch `n`.
//! The task's own accesses through the link are what that view protects; they cannot conflict with it.
//!
//! **The fact.** A link parameter is *foreign-free* if at every call (closed world: every call site is known)
//!
//! - the link passed is a link into the frame of the caller ([`LinkSource::Frame`]: storage no caller of the
//!   caller and no other thread can hold a view on, except tasks the caller started) or the target of a
//!   foreign-free parameter of the caller passed on ([`LinkSource::Param`]), and
//! - no view of the caller that may be held at the call may lie on the target ([`super::views::BodyViews`]: its
//!   `lock` blocks and match arms around the call, the tasks it started and has not joined). A task start is judged
//!   before the task's own view is registered: that view is the task's, not a foreign one; it must be registered
//!   (the argument holds a view).
//!
//! Functions called through pointers or run as destructors have unknown call sites: their parameters are never
//! foreign-free. The facts are a greatest fixpoint over the call graph.
//!
//! **Use.** An access check whose place reaches its storage root through the target of a foreign-free parameter
//! ([`through_param`]) ignores the views of the callers ([`super::Access::verdict`]); the function's own views and
//! the locks of shared-mutable storage still count.
//!
//! **Lexically free parameters** ([`ParamFacts::lexically_free`]). The same fixpoint, but only the views of `lock`
//! blocks and match arms count as foreign, and a call that lends the link (D193: it sets the callee's lending flag,
//! [`Lent::Yes`]) keeps the fact whatever the caller holds. An access through such a parameter ignores the `lock`
//! and arm views of the callers (the views of contexts still count): a callee that a holder lends its binding to
//! on one path and that gets a fresh link on another, such as a method called on `this` inside `if some(c) = &mut
//! x.opt { c.m() }` and on a local elsewhere, is judged statically.
//!
//! *Soundness.* A lexical view `W` of somebody else held during the access lies on the access's root `R` (the
//! access stays in the root of the parameter's target). Follow the calls that passed the link down to the function:
//! either one of them lends it — then the lender's view `V` on `R` is held, and `W` is compatible with `V` and
//! with every access through a link `V` lends (D193, [`super::lending`]) — or the chain starts in a frame with no
//! lexical view of any caller on the target at any call, and the frame argument above applies to `W`.
//!
//! **Root types** ([`param_roots`]). The same call sites tell where a parameter's target may lie: in a variable of
//! a caller (whose type is known exactly), or where a parameter of a caller points, transitively. A place reached
//! through the target stays in that root, so its root types are those of the place and those of the arguments; they
//! narrow the root types of every such place ([`place_roots`]): of accesses, of the views registered on it, and of
//! the targets of links passed on ([`held_on`]). (The root a link taken of a variable points into is that variable's
//! storage for as long as the link lives: a variable is not moved while a link to it exists.)
//!
//! *Soundness* (notes `concurrency-own-view.md`): a view on the target held by anybody else during the call was
//! registered either before the call — then the caller held it at the call (the caller's frame storage is reached
//! only by the caller, its callees during calls and the tasks it starts; values that store links cannot be given to
//! a task, isolation `T`) — or later, by code that is not the function and that reached the target while the view
//! of a task it does not belong to was held: that code's accesses and registrations are checked against the task's
//! view, which is therefore kept.
//!
//! **Definite conflicts.** [`param_accesses`] lists the access checks every parameter's target reaches (in the
//! function and in the callees it passes the link to), for the error at a call that passes a link to a variable a
//! running task definitely holds a view on (`concurrency::view_conflicts`).

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::views::{BodyViews, ViewSet};
use super::place_roots;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Lent, Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::lifetime::regions::{Regions, RootsAt, ViewRoot};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::{Crossing, TySet, TypeRel};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A parameter of a function.
pub(crate) type Param = (DefId, Local);

/// Where the link an argument passes points.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum LinkSource {
    /// into the frame of the running function: the place (without dereference) the link was taken of
    Frame(Place),
    /// to the target of the parameter (the parameter itself, or a link taken of a place inside its target)
    Param(Local),
    Unknown,
}

/// The single definitions of the locals of a body: the locals assigned exactly once (as a whole) and nowhere else
/// written, with the value they are assigned. Parameters are never assigned.
pub(crate) struct Definitions<'b> {
    body: &'b Body,
    defs: FxHashMap<Local, (&'b Rvalue, Span)>,
    /// locals written more than once, written in part, or whose address is taken
    unstable: FxHashSet<Local>,
}

impl<'b> Definitions<'b> {
    pub(crate) fn new(body: &'b Body) -> Definitions<'b> {
        let mut writes: FxHashMap<Local, usize> = FxHashMap::default();
        let mut defs = FxHashMap::default();
        let mut unstable: FxHashSet<Local> = body.addressed_locals().into_iter().collect();
        let mut write = |p: &Place, unstable: &mut FxHashSet<Local>| {
            if p.global.is_none() && !p.has_deref() {
                *writes.entry(p.local).or_insert(0) += 1;
                if !p.projection.is_empty() {
                    unstable.insert(p.local);
                }
            }
        };
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(p, rv) => {
                        write(p, &mut unstable);
                        if let Some(l) = p.whole_local() {
                            defs.insert(l, (rv, st.origin.span));
                        }
                    }
                    StatementKind::SetNone(p) => write(p, &mut unstable),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
                // a local assigned a call result has no single definition to follow
                write(destination, &mut unstable);
            }
        }
        unstable.extend(writes.iter().filter(|(_, n)| **n > 1).map(|(l, _)| *l));
        unstable.extend(body.args().filter(|a| writes.contains_key(a)));
        Definitions { body, defs, unstable }
    }

    /// Whether `l` is a parameter that the body never assigns.
    pub(crate) fn fixed_param(&self, l: Local) -> bool {
        self.body.args().any(|a| a == l) && !self.unstable.contains(&l)
    }

    /// The value of the single assignment of `l` (`None` if it is assigned more than once or written otherwise).
    fn single(&self, l: Local) -> Option<&'b Rvalue> {
        if self.unstable.contains(&l) { None } else { self.defs.get(&l).map(|(rv, _)| *rv) }
    }

    /// The source location where the link the operand passes was taken (if it was, [`Self::source`]).
    pub(crate) fn taken_at(&self, op: &Operand) -> Option<Span> {
        let l = *self.copies(op).last()?;
        match self.defs.get(&l) {
            Some((Rvalue::Link { .. } | Rvalue::SliceOf { .. }, span)) if !self.unstable.contains(&l) => Some(*span),
            _ => None,
        }
    }

    /// The locals the value of the operand is copied through, from the operand's own local back to the first one
    /// not defined by a single copy (where it is a parameter or taken).
    pub(crate) fn copies(&self, op: &Operand) -> Vec<Local> {
        let mut chain: Vec<Local> = op.place().and_then(Place::whole_local).into_iter().collect();
        while let Some(&l) = chain.last()
            && !self.fixed_param(l)
            && let Some(Rvalue::Use(Operand::Copy(p) | Operand::Move(p))) = self.single(l)
            && let Some(next) = p.whole_local()
            && !chain.contains(&next)
        {
            chain.push(next);
        }
        chain
    }

    /// Where the link the operand passes points (following copies of single-assigned locals).
    pub(crate) fn source(&self, rel: &TypeRel, op: &Operand) -> LinkSource {
        let Some(&local) = self.copies(op).last() else { return LinkSource::Unknown };
        if self.fixed_param(local) {
            return LinkSource::Param(local);
        }
        match self.single(local) {
            Some(Rvalue::Link { place, .. }) => self.target(rel, place),
            // a slice of a growable array points into its heap buffer, not into the frame
            Some(Rvalue::SliceOf { place, .. })
                if rel.place_ty(&self.body.locals, place).is_some_and(|t| matches!(rel.kind(t), TyKind::Array { .. })) =>
            {
                self.target(rel, place)
            }
            _ => LinkSource::Unknown,
        }
    }

    /// Where a link taken of `place` points.
    fn target(&self, rel: &TypeRel, place: &Place) -> LinkSource {
        if place.global.is_some() {
            return LinkSource::Unknown;
        }
        if rel.crossings(&self.body.locals, place).is_empty() {
            return LinkSource::Frame(place.clone());
        }
        match through_param(rel, self, place) {
            Some(q) => LinkSource::Param(q),
            None => LinkSource::Unknown,
        }
    }
}

/// The parameter through whose target `place` reaches its storage root: the place dereferences a link parameter
/// the body never assigns, and crosses into no other storage after that.
pub(crate) fn through_param(rel: &TypeRel, defs: &Definitions, place: &Place) -> Option<Local> {
    let first_is_deref = matches!(place.projection.first(), Some(Projection::Deref));
    let one_link = matches!(rel.crossings(&defs.body.locals, place).as_slice(), [(0, Crossing::Link(_))]);
    (place.global.is_none() && first_is_deref && one_link && defs.fixed_param(place.local)).then_some(place.local)
}

/// Whether a parameter of type `ty` may be written through (a link or slice that is not read-only).
fn writable(rel: &TypeRel, ty: TyId) -> bool {
    !matches!(rel.kind(ty), TyKind::Link { mutable: false, .. } | TyKind::Slice { mutable: false, .. })
}

/// The functions whose call sites are not all known: called through pointers or run as destructors.
fn unknown_callers(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> HashSet<DefId> {
    let mut unknown: HashSet<DefId> = rel.called_indirectly(bodies);
    for body in bodies.values() {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            for p in destroyed_places(&st.kind).map(|(ps, _)| ps).unwrap_or_default() {
                if let Some(t) = rel.place_ty(&body.locals, p) {
                    unknown.extend(rel.destructors(t));
                }
            }
        }
    }
    unknown
}

/// The types the storage root of a link parameter's target may have, by its arguments, for the parameters the
/// body never assigns ([`Definitions::fixed_param`]) where they are known: [`TypeRel::set_param_roots`] records
/// them, and [`place_roots`] narrows the root types of every place reached through such a target to them.
///
/// The target of a link taken of a place in the caller's frame lies in that local, whose type is known exactly;
/// one passed on from a parameter of the caller lies where the caller's parameter points. Every other argument, and
/// every parameter of a function whose calls are not all known or that is never called, may point anywhere. A place
/// reached through the target ([`through_param`]) stays in that root, so its root types are those of the place
/// *and* those of the parameter: `write(&mut out, v)` with `out` a local `[char]` of every caller writes no `Json`
/// that a match arm on `*v` binds in place, although a `[char]` may lie in a `Json`; and a `lock` block on a
/// field of `*v`, where every caller passes a local `Json`, holds no view on a `Config` that stores one.
pub(crate) fn param_roots(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashMap<Param, TySet> {
    let unknown = unknown_callers(rel, bodies);
    let mut args: Vec<(DefId, Param, LinkSource)> = Vec::new();
    let mut fixed: FxHashSet<Param> = FxHashSet::default();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let defs = Definitions::new(body);
        fixed.extend(body.args().filter(|a| defs.fixed_param(*a)).map(|a| (d, a)));
        for bb in &body.blocks {
            let TerminatorKind::Call { callee, args: ops, .. } = &bb.terminator.kind else { continue };
            let callee = match callee {
                Callee::Fn(f) => *f,
                Callee::Spawn(s) => s.func,
                Callee::Indirect(_) | Callee::Intrinsic { .. } => continue,
            };
            let Some(target) = bodies.get(&callee) else { continue };
            for (op, param) in ops.iter().zip(target.args()) {
                args.push((d, (callee, param), defs.source(rel, op)));
            }
        }
    }
    let called: FxHashSet<DefId> = args.iter().map(|(_, (f, _), _)| *f).collect();
    let mut roots: FxHashMap<Param, TySet> = bodies
        .iter()
        .flat_map(|(d, b)| b.args().map(move |a| (*d, a)))
        .map(|(d, a)| {
            let open = unknown.contains(&d) || !called.contains(&d);
            ((d, a), if open { TySet::all() } else { TySet::default() })
        })
        .collect();
    loop {
        let mut changed = false;
        for (caller, param, source) in &args {
            let add = match source {
                LinkSource::Frame(p) => place_roots(rel, &bodies[caller], p),
                LinkSource::Param(q) => roots.get(&(*caller, *q)).cloned().unwrap_or_else(TySet::all),
                LinkSource::Unknown => TySet::all(),
            };
            let entry = roots.entry(*param).or_default();
            if !add.subset_of(entry) {
                entry.extend(&add);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    roots.into_iter().filter(|(p, r)| !r.all && fixed.contains(p)).collect()
}

/// The caller facts of D243 on the parameters of all functions (see the module documentation).
pub(crate) struct ParamFacts {
    /// the parameters whose targets are under no foreign view while the function runs
    pub free: HashSet<Param>,
    /// the parameters whose targets are under no foreign view of a `lock` block or match arm while the function
    /// runs, as far as the accesses through them are concerned (a superset of `free`): at every call the link
    /// passed is foreign-free as far as those views go, or lent by the holder of a view (D193), with which every
    /// other such view on the same root is compatible
    pub lexically_free: HashSet<Param>,
}

/// The foreign-free and lexically free parameters of all functions (see the module documentation): greatest
/// fixpoints over the call graph. (`views` and `defs`: those of every body.)
pub(crate) fn param_facts(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    views: &HashMap<DefId, BodyViews>,
    defs: &FxHashMap<DefId, Definitions>,
    regions: &Regions,
) -> ParamFacts {
    let unknown = unknown_callers(rel, bodies);
    let all: HashSet<Param> = bodies
        .iter()
        .filter(|(d, _)| !unknown.contains(d))
        .flat_map(|(d, b)| b.args().map(move |a| (*d, a)))
        .collect();
    let sites: Vec<(DefId, Vec<PassedLink>)> = sorted_defs(bodies)
        .into_iter()
        .map(|d| (d, passed_links(rel, bodies, d, &views[&d], &defs[&d], regions)))
        .collect();
    let free = greatest_fixpoint(&sites, all.clone(), &|link| link.foreign_lexical || link.foreign_context, &|_| false);
    let lexically_free = greatest_fixpoint(&sites, all, &|link| link.foreign_lexical, &|link| link.lent);
    ParamFacts { free, lexically_free }
}

/// The parameters of `start` that keep the property at every call: the link passed is `lent`, or none of the
/// caller's views held at the call that count (`foreign`) may lie on its target and it points into the caller's
/// frame or into the target of a parameter of the caller that keeps the property.
fn greatest_fixpoint(
    sites: &[(DefId, Vec<PassedLink>)],
    mut keep: HashSet<Param>,
    foreign: &dyn Fn(&PassedLink) -> bool,
    lent: &dyn Fn(&PassedLink) -> bool,
) -> HashSet<Param> {
    loop {
        let before = keep.len();
        for (caller, links) in sites {
            for link in links {
                let ok = lent(link)
                    || !foreign(link)
                        && match link.source {
                            LinkSource::Frame(_) => true,
                            LinkSource::Param(q) => keep.contains(&(*caller, q)),
                            LinkSource::Unknown => false,
                        };
                if !ok {
                    keep.remove(&link.param);
                }
            }
        }
        if keep.len() == before {
            return keep;
        }
    }
}

/// An argument of a call or task start, judged at the call.
struct PassedLink {
    /// the parameter it is passed to
    param: Param,
    source: LinkSource,
    /// a view of a `lock` block or match arm of the caller held at the call may lie on its target
    foreign_lexical: bool,
    /// a view of a context the caller started may lie on its target (or a task start gives it without a view)
    foreign_context: bool,
    /// it is lent by the holder of a view at the call (D193: the call sets the callee's lending flag)
    lent: bool,
}

/// The arguments of the calls and task starts of a body (with its views and single definitions).
fn passed_links(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    def: DefId,
    views: &BodyViews,
    defs: &Definitions,
    regions: &Regions,
) -> Vec<PassedLink> {
    let body = &bodies[&def];
    let by_frame = ViewsByFrame::new(regions, def, views);
    let mut out = Vec::new();
    views.for_each_point(&mut |at, held| {
        let bb = &body.blocks[at.0];
        if at.1 != bb.statements.len() {
            return;
        }
        let TerminatorKind::Call { callee, args, lent, .. } = &bb.terminator.kind else { return };
        let (callee, unviewed): (DefId, Vec<bool>) = match callee {
            Callee::Fn(f) => (*f, vec![false; args.len()]),
            Callee::Spawn(s) => (s.func, s.args.iter().map(|a| a.view.is_none()).collect()),
            Callee::Indirect(_) | Callee::Intrinsic { .. } => return,
        };
        let Some(target) = bodies.get(&callee) else { return };
        let held = held.views();
        let roots_at = regions.at(at);
        let open = OnceCell::new();
        for (i, (op, param)) in args.iter().zip(target.args()).enumerate() {
            let source = defs.source(rel, op);
            let mutable = writable(rel, target.local(param).ty);
            let types = source_types(rel, body, &source);
            let (mut foreign_lexical, mut foreign_context) = (false, unviewed.get(i).copied().unwrap_or(true));
            // (the flags do not depend on the order of the views)
            let tested: Vec<usize> = match by_frame.candidates(&source, || open.get_or_init(|| roots_at.open_frames(def))) {
                Some(c) => c.iter().filter(|v| held.contains(*v)).collect(),
                None => held.iter().collect(),
            };
            for v in tested.into_iter().map(|v| &views.views[v]) {
                // (a flag that is set already needs no further view)
                let flag = if v.is_lexical() { &mut foreign_lexical } else { &mut foreign_context };
                if !*flag && held_on(&roots_at, v, &source, &types, mutable) {
                    *flag = true;
                }
            }
            // the flags follow the callee's flagged parameters
            let flag = target.lending_flags.iter().position(|f| *f == param).and_then(|k| lent.get(k));
            let lent = flag == Some(&Lent::Yes);
            out.push(PassedLink { param: (callee, param), source, foreign_lexical, foreign_context, lent });
        }
    });
    out
}

/// The views of a body by the frames they may lie in ([`Regions::frames_only`]). At a point, a view on the frame of
/// a local lies in that frame, or in the shared root if the frame is open: only the views on an open frame, on the
/// frame a link points into, or on other storage may lie on the link's target ([`held_on`]), so only they need to
/// be tested at a call.
struct ViewsByFrame {
    /// the views that lie in frames only, by the local of each frame
    by_frame: FxHashMap<Local, Vec<usize>>,
    /// the views that may lie in other storage
    elsewhere: Vec<usize>,
}

impl ViewsByFrame {
    fn new(regions: &Regions, def: DefId, views: &BodyViews) -> ViewsByFrame {
        let mut out = ViewsByFrame { by_frame: FxHashMap::default(), elsewhere: Vec::new() };
        for (v, view) in views.views.iter().enumerate() {
            // (the open frames are those of the body: an operation of another body counts as other storage)
            let frames: Option<BTreeSet<Local>> = view
                .ops
                .iter()
                .map(|(op, _)| regions.frames_only(*op).filter(|_| op.item == def))
                .try_fold(BTreeSet::new(), |mut all, xs| {
                    all.extend(xs?);
                    Some(all)
                });
            match frames {
                Some(xs) => xs.into_iter().for_each(|x| out.by_frame.entry(x).or_default().push(v)),
                None => out.elsewhere.push(v),
            }
        }
        out
    }

    /// The views that may lie on the target of a link from `source` at a point with the open frames `open` (`None`:
    /// every view, for an unknown source).
    fn candidates<'o>(&self, source: &LinkSource, open: impl FnOnce() -> &'o [Local]) -> Option<ViewSet> {
        let frame = match source {
            LinkSource::Frame(p) => Some(p.local),
            LinkSource::Param(_) => None,
            LinkSource::Unknown => return None,
        };
        let on = |x: &Local| self.by_frame.get(x).into_iter().flatten().copied();
        Some(self.elsewhere.iter().copied().chain(open().iter().chain(&frame).flat_map(on)).collect())
    }
}

/// The root types the target of a link from `source` may have, as [`held_on`] matches them against the types of a
/// view (empty for an unknown source, which every view may lie on).
fn source_types(rel: &TypeRel, body: &Body, source: &LinkSource) -> TySet {
    match source {
        LinkSource::Frame(p) => {
            let mut types = place_roots(rel, body, p);
            types.extend(&rel.place_ty(&body.locals, p).map_or_else(TySet::all, TySet::one));
            types
        }
        LinkSource::Param(q) => place_roots(rel, body, &Place::local(*q).project(Projection::Deref)),
        LinkSource::Unknown => TySet::default(),
    }
}

/// Whether the view `view` of the body, held at the point of `roots_at`, may lie on the target of a link from
/// `source` (of the root types `types`, [`source_types`]) and conflict with the accesses through it (writes if
/// `mutable`).
fn held_on(roots_at: &RootsAt, view: &super::views::View, source: &LinkSource, types: &TySet, mutable: bool) -> bool {
    if !(mutable || view.exclusive) {
        return false;
    }
    // (the types first: they are cheaper than the roots of the view at the point)
    let lies_in = |on: &dyn Fn(ViewRoot) -> bool| view.ops.iter().any(|(op, _)| roots_at.any_view_root(*op, on));
    match source {
        LinkSource::Frame(p) => {
            view.types.intersects(types) && lies_in(&|r| r == ViewRoot::Shared || r == ViewRoot::Frame(p.local))
        }
        LinkSource::Param(_) => view.types.intersects(types) && lies_in(&|r| r == ViewRoot::Shared),
        LinkSource::Unknown => true,
    }
}

/// An access check that reaches the target of a parameter: its id and whether it writes.
pub(crate) type ParamAccess = (InstrId, bool);

/// The access checks every parameter's target reaches, in the function and (transitively) in the callees it passes
/// the target to, in a stable order.
pub(crate) fn param_accesses(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> HashMap<Param, Vec<ParamAccess>> {
    let mut direct: BTreeMap<Param, BTreeSet<(InstrId, bool)>> = BTreeMap::new();
    let mut passes: Vec<(Param, Param)> = Vec::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let defs = Definitions::new(body);
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let RtOpKind::CheckAccess { place, write, .. } = &op.kind
                    && let Some(q) = through_param(rel, &defs, place)
                {
                    direct.entry((d, q)).or_default().insert((op.id, *write));
                }
            }
            if let TerminatorKind::Call { callee: Callee::Fn(f), args, .. } = &bb.terminator.kind
                && let Some(target) = bodies.get(f)
            {
                for (op, param) in args.iter().zip(target.args()) {
                    if let LinkSource::Param(q) = defs.source(rel, op) {
                        passes.push(((d, q), (*f, param)));
                    }
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for (from, to) in &passes {
            let reached = direct.get(to).cloned().unwrap_or_default();
            let entry = direct.entry(*from).or_default();
            let before = entry.len();
            entry.extend(reached);
            changed |= entry.len() != before;
        }
        if !changed {
            return direct.into_iter().map(|(p, s)| (p, s.into_iter().collect())).collect();
        }
    }
}
