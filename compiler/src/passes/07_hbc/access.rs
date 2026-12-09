//! Access checks (`A`) and held-view registration (`a`), analysis notes §6.
//!
//! **Access checks.** A check fails only if a conflicting view is held on the storage root of the accessed place
//! when it runs: any view for a write, a view that excludes reads for a read. The views that may be held at the
//! check are those of the running function ([`views::BodyViews`]: its `lock` blocks around the check, the contexts
//! it started and has not joined) and those its callers hold ([`views::under_views`]). A check is proven if none of
//! them can concern its root:
//!
//! - **Private roots** ([`ViewRoot`], from the region analysis): the frame storage of a local no link to which has
//!   escaped, and the heap storage of a tracked class of regions without parameter regions. Only the running
//!   function can hold a view on such a root (a callee's `lock` block ends before it returns; a callee that hands
//!   the link to a context lets it escape), so the check conflicts only with the function's own views on the same
//!   root. The roots of a view are judged at the check, not at the registration.
//! - **Shared roots** (reached through a parameter or a stored link, or escaped): by root types. The check conflicts
//!   with the function's own views on shared roots and with the views of the callers if the root types intersect.
//!
//! - **Locks of shared-mutable storage** are not checked: every access to `sync` storage holds its lock (or one that
//!   was erased because no other thread can be inside a conflicting block, `concurrency::locks`). Such storage is
//!   reached only through the binding of a `lock` block on it (type checker: `sync` places and `&sync` links have no
//!   other access), and no link derived from the binding outlives the block (`lock_links`, a static error in every
//!   mode), is given to a task, or is kept by a callee. So an access through such a link runs in the thread that
//!   holds the lock and before the block ends, whatever function makes it and whoever calls that function; writes
//!   need a write lock or an inner write lock by the types of the bindings (`&` / `&mut`, D142 frames only
//!   navigate). The runtime check of the lock state (`oofrt_access_conflict`) could therefore never fail; the access
//!   checks that remain for other views still read it, and `concurrency::locks` keeps the locks they may read.
//!
//! - **Foreign-free parameters** (D243, [`foreign`]): an access through the target of a link parameter that every
//!   call passes a link no view of other code covers (a task's own link, say) is not checked against the views of
//!   the callers.
//!
//! (MIR construction already omits access checks on types that are never locked.)
//!
//! *Soundness.* A view is registered by `enter_view` on a place, or by a context start on the target of a link. A
//! function other than the one that owns a private root reaches the root only through a link derived from a link
//! argument (links to it never escape, by the region invariant of `lifetime::regions` and the escape events of the
//! link flow), so its views on the root are lexical and end before the owner continues. The views of the owner are
//! over-approximated by the forward analysis, and their roots by the link-flow targets of their places. For shared
//! roots the set of views is over-approximated by root types as before, restricted to the views that can be held
//! while the function runs: its own, by the same forward analysis, and those of every chain of callers, by the
//! fixpoint over the call graph (context functions and functions called through pointers: all views).
//!
//! **Context views.** The view of a context start is erased like a registration if no remaining operation that runs
//! while it is held reads it ([`erasable_context_views`], D149).
//!
//! **Registration.** A view registration (`enter_view`/`exit_view`) is observable by access checks on
//! intersecting roots and by registrations on intersecting roots (a conflicting `lock` fails). It is erased if no
//! remaining access check and no *other* registration may concern its root, and its own site cannot be entered
//! again while the view is held: the containing function is not recursive and the program makes no indirect
//! calls (a site re-executes only after the view of its previous execution has been released at the scope exit).

pub(crate) mod foreign;
pub(crate) mod lending;
pub(crate) mod views;

use std::collections::{BTreeSet, HashMap, HashSet};

use self::foreign::{Definitions, Param, foreign_free, through_param};
use self::views::{BodyViews, CallerKind, Callers, Under, View, under_views};
use super::lifetime::Location;
use super::lifetime::regions::{Regions, ViewRoot};
use super::{concurrency, sorted_defs};
use super::types::{Crossing, TySet, TypeRel};
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict, ViewHolder};
use crate::datastructures::ir::mir::{Body, InstrId, Lent, Place, RtOpKind, StatementKind};
use crate::datastructures::types::def::DefId;

/// Possible root types of the storage root containing `p` (empty for globals, which carry no metadata).
pub(crate) fn place_roots(rel: &TypeRel, body: &Body, p: &Place) -> TySet {
    if p.global.is_some() && rel.first_crossing(&body.locals, p).1 == Crossing::None {
        return TySet::default();
    }
    match rel.crossing_roots(&rel.last_crossing(&body.locals, p)) {
        Some(r) => r,
        None => TySet::one(body.local(p.local).ty),
    }
}

/// A runtime operation together with the root types of the place it concerns.
pub(crate) struct Site {
    pub id: InstrId,
    pub roots: TySet,
}

/// The sites of one kind of operation in all bodies.
pub(crate) fn sites(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    pick: &dyn Fn(&RtOpKind) -> Option<&Place>,
) -> Vec<Site> {
    let mut out = Vec::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let Some(p) = pick(&op.kind)
                {
                    out.push(Site { id: op.id, roots: place_roots(rel, body, p) });
                }
            }
        }
    }
    out
}

pub(crate) fn enter_views(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::EnterView { place, .. } => Some(place),
        _ => None,
    }
}

/// The place of a registration of a view held by `holder`, excluding reads if `exclusive`.
fn enter_views_of(op: &RtOpKind, holder: ViewHolder, exclusive: bool) -> Option<&Place> {
    match op {
        RtOpKind::EnterView { place, mutable, holder: h } if *h == holder && *mutable == exclusive => Some(place),
        _ => None,
    }
}

pub(crate) fn exit_views(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::ExitView { place, .. } => Some(place),
        _ => None,
    }
}

pub(crate) fn access_checks(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::CheckAccess { place, .. } => Some(place),
        _ => None,
    }
}

/// The place of an access check that may read the views of `lock` blocks and match arms: one not made through a
/// link that is always lent (D193).
fn unlent_access_checks(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::CheckAccess { place, lent: Lent::No | Lent::IfLent(_), .. } => Some(place),
        _ => None,
    }
}

/// The views of the whole program by root type (the views every access was checked against before the per-root
/// analysis; still what functions with unknown callers run under).
fn all_views(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Under {
    let mut all = Under::default();
    for holder in [ViewHolder::Lock, ViewHolder::Arm] {
        for exclusive in [false, true] {
            for s in sites(rel, bodies, &|op| enter_views_of(op, holder, exclusive)) {
                all.add_types(holder, &s.roots, exclusive);
            }
        }
    }
    for exclusive in [false, true] {
        all.add_types(ViewHolder::Context, &concurrency::context_view_roots(rel, bodies, exclusive), exclusive);
    }
    all
}

/// Verdicts of all access checks (see the module documentation).
pub(crate) fn classify(rel: &TypeRel, bodies: &HashMap<DefId, Body>, regions: &Regions) -> HashMap<InstrId, Verdict> {
    let everything = all_views(rel, bodies);
    let views: HashMap<DefId, BodyViews> = bodies.iter().map(|(d, b)| (*d, BodyViews::new(rel, b))).collect();
    let under = under_views(rel, bodies, &views, &everything);
    let free = foreign_free(rel, bodies, &views, regions);
    let callers = Callers::new(rel, bodies);
    let mut out = HashMap::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let (views, under) = (&views[&d], &under[&d]);
        let defs = Definitions::new(body);
        let none = Under::default();
        views.for_each_point(&mut |at, held| {
            let Some(StatementKind::Rt(op)) = body.blocks[at.0].statements.get(at.1).map(|st| &st.kind) else { return };
            let RtOpKind::CheckAccess { place, write, lent } = &op.kind else { return };
            let held: Vec<&View> = held.iter().map(|v| &views.views[*v]).collect();
            // an access through the target of a foreign-free parameter runs under no view of the callers (D243)
            let own: Option<Param> = through_param(rel, &defs, place).map(|q| (d, q));
            let under = if own.is_some_and(|p| free.contains(&p)) { &none } else { under };
            let callers = callers.of(d);
            let check = Access { id: op.id, at, place, write: *write, lent: *lent, callers, through_param: own.is_some() };
            out.insert(op.id, check.verdict(rel, body, regions, &held, under));
        });
    }
    // checks in unreachable blocks
    for s in sites(rel, bodies, &access_checks) {
        out.entry(s.id).or_insert(Verdict::Proven);
    }
    out
}

/// An access check of a body.
struct Access<'b> {
    id: InstrId,
    at: Location,
    place: &'b Place,
    write: bool,
    /// whether it is made through a link lent by the holder of a view on its root (D193): the views of `lock` blocks
    /// and match arms do not conflict with a lent access. One lent only if the caller lent the parameter
    /// (`Lent::IfLent`) is judged as not lent: the verdict must hold for both values of the flag
    lent: Lent,
    /// how the function is called (words the views of its callers)
    callers: CallerKind,
    /// it reaches its root through the target of a link parameter ([`foreign::through_param`])
    through_param: bool,
}

impl Access<'_> {
    /// The verdict of the check, given the views that may be held at it (`held`) and those the function runs under.
    fn verdict(&self, rel: &TypeRel, body: &Body, regions: &Regions, held: &[&View], under: &Under) -> Verdict {
        let types = place_roots(rel, body, self.place);
        let roots = regions.view_roots(self.id, self.at);
        let shared = roots.contains(&ViewRoot::Shared);
        let lent = self.lent == Lent::Yes;
        let mut reasons = Vec::new();
        // the views of this function on the same root (of a lent access: those of its contexts only)
        for view in held.iter().filter(|v| (self.write || v.exclusive) && !(lent && v.is_lexical())) {
            let view_roots: BTreeSet<ViewRoot> =
                view.ops.iter().flat_map(|(op, _)| regions.view_roots(*op, self.at)).collect();
            let same_private = roots.iter().any(|r| *r != ViewRoot::Shared && view_roots.contains(r));
            // a root without metadata (a global) carries no views
            if (same_private && !types.is_empty()) || (shared && view_roots.contains(&ViewRoot::Shared) && view.types.intersects(&types)) {
                reasons.extend(self.own_view_reasons(rel, body, view, same_private));
            }
        }
        // the views of the callers (the locks of shared-mutable storage need no check: see the module documentation)
        let (conflicts, holders) =
            if shared { under.conflicts(&types, self.write, lent) } else { (TySet::default(), BTreeSet::new()) };
        if !conflicts.is_empty() {
            let param = self.place.global.is_none() && (1..=body.arg_count as u32).contains(&self.place.local.0);
            let kind = if param { ReasonKind::Parameter } else { ReasonKind::PathJoin };
            let (on, how) = (type_names(rel, &conflicts), held_by(&holders, self.callers));
            let mut detail = match self.callers {
                CallerKind::Known => format!("a caller may hold a view of {on} during the access ({how})"),
                CallerKind::Task => {
                    format!("the function runs as a task, and other code may hold a view of {on} meanwhile ({how})")
                }
                CallerKind::Pointer => format!(
                    "the function is called through a function pointer, so its callers are not known and may hold a \
                     view of {on} during the access ({how})"
                ),
            };
            if self.through_param && self.callers != CallerKind::Pointer {
                detail.push_str(", unless every call passes a link that no view of other code covers");
                if holders.contains(&ViewHolder::Context) {
                    detail.push_str(" (such as a task's own link to a variable of the code that starts it)");
                }
            }
            if let Lent::IfLent(p) = self.lent {
                let p = rel.tcx.place_desc(&body.locals, &Place::local(p));
                detail.push_str(&format!(
                    "; the check is skipped when the caller passes `{p}` from the binding of the view's holder, but not \
                     every call does"
                ));
            }
            reasons.push(Reason::new(kind, detail).views(holders.into_iter().map(|h| (h, None)).collect()));
        }
        if reasons.is_empty() { Verdict::Proven } else { Verdict::Residual(reasons) }
    }

    /// The reasons why the view `view` of the function may conflict with the access, one per kind of holder:
    /// `same`: it is held on the same storage (else on storage of a matching type, which may be the same).
    fn own_view_reasons(&self, rel: &TypeRel, body: &Body, view: &View, same: bool) -> Vec<Reason> {
        let desc = |p: &Place| format!("`{}`", rel.tcx.place_desc(&body.locals, p));
        let named = |p: &&Place| p.global.is_some() || body.local(p.local).name.is_some();
        let on = view.place.as_ref().filter(named).map_or_else(|| "its target".to_string(), desc);
        let accessed = desc(self.place);
        let (points, uses, reaches) =
            if same { ("points", "uses", "reaches") } else { ("may point", "may use", "may reach") };
        let holders: BTreeSet<ViewHolder> = view.ops.iter().map(|(_, h)| *h).collect();
        let detail = |h: ViewHolder| match (h, self.write) {
            (ViewHolder::Arm, true) => format!(
                "a match arm that binds in place is still running, and its binding {points} into the storage \
                 accessed here: writing {accessed} would overwrite or destroy the payload the binding still points into"
            ),
            (ViewHolder::Arm, false) => format!(
                "a match arm that binds in place for writing (`&mut`) is still running, and its binding {points} \
                 into the storage accessed here: reading {accessed} would bypass the binding while it may change the \
                 payload"
            ),
            (ViewHolder::Context, _) => format!(
                "a task spawned here may still be running and {uses} the storage accessed here by link: its \
                 future is not joined before the access to {accessed}"
            ),
            (ViewHolder::Lock, _) => format!(
                "a `lock` block holds a view of {on} during the access, and {accessed} {reaches} the same storage \
                 through another path than the block's binding"
            ),
        };
        let sites = |h: ViewHolder| view.ops.iter().filter(|(_, o)| *o == h).map(|(op, _)| (h, Some(*op))).collect();
        holders.into_iter().map(|h| Reason::new(ReasonKind::HeldView, detail(h)).views(sites(h))).collect()
    }
}

/// "in a `lock` block or in a match arm that binds in place": how the callers (or, of a function with unknown
/// callers, any code) may hold their views.
fn held_by(holders: &BTreeSet<ViewHolder>, callers: CallerKind) -> String {
    let ways: Vec<&str> = holders
        .iter()
        .map(|h| match h {
            ViewHolder::Lock => "in a `lock` block",
            ViewHolder::Arm => "in a match arm that binds it in place",
            ViewHolder::Context if callers == CallerKind::Known => "for a task it started and has not joined yet",
            ViewHolder::Context => "for a task that is still running",
        })
        .collect();
    match ways.as_slice() {
        [] => "by a view".to_string(),
        [one] => one.to_string(),
        [init @ .., last] => format!("{} or {last}", init.join(", ")),
    }
}

/// "a value of type `Entry` or `[?Entry]`": the root types `types` by their source names (up to three); types with
/// type parameters (of generic code that may hold a value of the types) are left out.
fn type_names(rel: &TypeRel, types: &TySet) -> String {
    let named = types.set.iter().filter(|t| !rel.tcx.typed.types.has_params(**t));
    let names: Vec<String> = named.take(3).map(|t| format!("`{}`", rel.name(*t))).collect();
    match names.as_slice() {
        [] => "the accessed storage".to_string(),
        [one] => format!("a value of type {one}"),
        [init @ .., last] => format!("a value of type {} or {last}", init.join(", ")),
    }
}

/// Functions that may be (indirectly) recursive, including through destructors run by destruction glue; all
/// functions if the program makes indirect calls.
pub(crate) fn recursive(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Option<HashSet<DefId>> {
    let mut callees: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for (d, body) in bodies {
        let v: Option<Vec<DefId>> = super::summaries::callees(rel, body).into_iter().collect();
        callees.insert(*d, v?);
    }
    let mut out = HashSet::new();
    for d in bodies.keys() {
        let mut seen = HashSet::new();
        let mut stack = callees[d].clone();
        while let Some(f) = stack.pop() {
            if f == *d {
                out.insert(*d);
                break;
            }
            if seen.insert(f)
                && let Some(c) = callees.get(&f)
            {
                stack.extend(c.iter().copied());
            }
        }
    }
    Some(out)
}

/// Erasable view registrations (both `enter_view` and the matching `exit_view`), with the observers of every kept
/// one: the access checks on intersecting roots, else the other registrations on them, else the registration itself
/// (in a function that may be re-entered while the view is held).
pub(crate) fn erasable_views(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    erased: &HashSet<InstrId>,
) -> (HashSet<InstrId>, HashMap<InstrId, Vec<InstrId>>) {
    let checks: Vec<Site> =
        sites(rel, bodies, &unlent_access_checks).into_iter().filter(|s| !erased.contains(&s.id)).collect();
    let enters = sites(rel, bodies, &enter_views);
    let rec = recursive(rel, bodies);
    let mut out = HashSet::new();
    let mut kept = HashMap::new();
    let mut erasable_roots: Vec<(DefId, TySet)> = Vec::new();
    for e in &enters {
        let mut observers: Vec<InstrId> =
            checks.iter().filter(|c| c.roots.intersects(&e.roots)).map(|c| c.id).collect();
        if observers.is_empty() {
            observers = enters.iter().filter(|o| o.id != e.id && o.roots.intersects(&e.roots)).map(|o| o.id).collect();
        }
        let reentrant = rec.as_ref().is_none_or(|r| r.contains(&e.id.item));
        match observers.is_empty() {
            true if !reentrant => {
                out.insert(e.id);
                erasable_roots.push((e.id.item, e.roots.clone()));
            }
            false => {
                kept.insert(e.id, observers);
            }
            true => {
                kept.insert(e.id, vec![e.id]);
            }
        }
    }
    // the matching exits: same function, same roots, and no kept registration on intersecting roots there
    for x in sites(rel, bodies, &exit_views) {
        let kept_here =
            enters.iter().any(|e| !out.contains(&e.id) && e.id.item == x.id.item && e.roots.intersects(&x.roots));
        if !kept_here && erasable_roots.iter().any(|(f, r)| *f == x.id.item && r == &x.roots) {
            out.insert(x.id);
        }
    }
    (out, kept)
}

/// An operation that reads the views held on a root: an access check, a view registration, or the view of a
/// context start (which fails if a conflicting view is held).
struct Reader {
    id: InstrId,
    at: Location,
    /// the possible root types of its place
    types: TySet,
    /// it conflicts with views that only exclude writes: a write check or an exclusive registration
    writes: bool,
}

/// The access checks and view registrations of all bodies that are not erased, and the views of their context
/// starts.
fn readers(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    views: &HashMap<DefId, BodyViews>,
    erased: &HashSet<InstrId>,
) -> Vec<Reader> {
    let mut out = Vec::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        for (b, bb) in body.blocks.iter().enumerate() {
            for (k, st) in bb.statements.iter().enumerate() {
                let StatementKind::Rt(op) = &st.kind else { continue };
                let (place, writes) = match &op.kind {
                    RtOpKind::CheckAccess { place, write, .. } => (place, *write),
                    RtOpKind::EnterView { place, mutable, .. } => (place, *mutable),
                    _ => continue,
                };
                if !erased.contains(&op.id) {
                    out.push(Reader { id: op.id, at: (b, k), types: place_roots(rel, body, place), writes });
                }
            }
        }
        for (_, at, view) in views[&d].context_views() {
            out.push(Reader { id: view.ops[0].0, at, types: view.types.clone(), writes: view.exclusive });
        }
    }
    out
}

/// Erasable views of context starts (D149), with the observers of every kept one. A context view is observed by the
/// remaining access checks and view registrations (including the views of other context starts) that conflict with
/// it and
///
/// - lie in the starting function where the view may be held (from the start until the future is joined,
///   [`BodyViews`]) and may concern its root — the start itself among them, if it may run again while the view of
///   an earlier run is held; or
/// - concern a shared root of an intersecting root type anywhere: code that reached the root through a link (a
///   callee, another context, a recursive call of the function).
///
/// A view that none of them observes is erased: no operation that runs while it is held reads it. (A conflicting
/// view held when the context starts is found by the access check of the link the context is given.)
pub(crate) fn erasable_context_views(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    regions: &Regions,
    erased: &HashSet<InstrId>,
) -> (HashSet<InstrId>, HashMap<InstrId, Vec<InstrId>>) {
    let views: HashMap<DefId, BodyViews> = bodies.iter().map(|(d, b)| (*d, BodyViews::new(rel, b))).collect();
    let readers = readers(rel, bodies, &views, erased);
    let mut at_point: HashMap<(DefId, Location), Vec<&Reader>> = HashMap::new();
    for r in &readers {
        at_point.entry((r.id.item, r.at)).or_default().push(r);
    }
    // the roots of the views of each reader, computed once for all the context views that test it
    let reader_roots: Vec<std::cell::OnceCell<BTreeSet<ViewRoot>>> =
        readers.iter().map(|_| Default::default()).collect();
    let mut out = HashSet::new();
    let mut kept = HashMap::new();
    for d in sorted_defs(bodies) {
        let views = &views[&d];
        // the views that may be held at each reader of this body
        let mut held_at: HashMap<InstrId, BTreeSet<usize>> = HashMap::new();
        views.for_each_point(&mut |at, held| {
            for r in at_point.get(&(d, at)).into_iter().flatten() {
                held_at.entry(r.id).or_default().extend(held.iter().copied());
            }
        });
        for (i, _, view) in views.context_views() {
            let site = view.ops[0].0;
            let observes = |(k, r): (usize, &Reader)| {
                if !(r.writes || view.exclusive) {
                    return false;
                }
                let roots = reader_roots[k].get_or_init(|| regions.view_roots(r.id, r.at));
                let shared = roots.contains(&ViewRoot::Shared) && r.types.intersects(&view.types);
                let held = held_at.get(&r.id).is_some_and(|h| h.contains(&i));
                shared || held && {
                    let on = regions.view_roots(site, r.at);
                    roots.iter().any(|x| *x == ViewRoot::Shared || on.contains(x))
                }
            };
            let observers: Vec<InstrId> =
                readers.iter().enumerate().filter(|r| observes(*r)).map(|(_, r)| r.id).collect();
            if observers.is_empty() {
                out.insert(site);
            } else {
                kept.insert(site, observers);
            }
        }
    }
    (out, kept)
}
