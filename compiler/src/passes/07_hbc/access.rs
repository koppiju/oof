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
//!   The callers of a task function are the code that starts it ([`views::under_views`]: no other thread holds a
//!   lexical view on storage the task reaches without the starter's checks finding the task's view).
//!
//! - **Locks of shared-mutable storage** are not checked: every access to `sync` storage holds its lock (or one that
//!   was erased because no other thread can be inside a conflicting block, `concurrency::locks`). Such storage is
//!   reached only through the binding of a `lock` block on it (type checker: `sync` places and `&sync` links have no
//!   other access), and no link derived from the binding outlives the block (`lock_links`, a static error in every
//!   mode), is given to a task, or is kept by a callee. So an access through such a link runs in the thread that
//!   holds the lock and before the block ends, whatever function makes it and whoever calls that function; writes
//!   need a write lock or an inner write lock by the types of the bindings (`&` / `&mut`, D142 frames only
//!   navigate). The runtime does not read the lock state in any check either (`oofrt_access_conflict`), also not
//!   with `--hbc=full`.
//!
//! - **Foreign-free parameters** (D243, [`foreign`]): an access through the target of a link parameter that every
//!   call passes a link no view of other code covers (a task's own link, say) is not checked against the views of
//!   the callers. The root types of every place reached through a link parameter's target (of accesses and of
//!   views alike) are narrowed to those of the variables the arguments point into, where every call is known
//!   ([`foreign::param_roots`], [`place_roots`]).
//!
//! (MIR construction already omits access checks on places whose roots cannot have a type any view is held on, and
//! on shared-mutable storage, for the reason above.)
//!
//! *Soundness.* A view is registered by `enter_view` on a place, or by a context start on the target of a link. A
//! function other than the one that owns a private root reaches the root only through a link derived from a link
//! argument (links to it never escape, by the region invariant of `lifetime::regions` and the escape events of the
//! link flow), so its views on the root are lexical and end before the owner continues. The views of the owner are
//! over-approximated by the forward analysis, and their roots by the link-flow targets of their places. For shared
//! roots the set of views is over-approximated by root types as before, restricted to the views that can be held
//! while the function runs: its own, by the same forward analysis, and those of every chain of callers, by the
//! fixpoint over the call graph with the task starts as edges (functions called through pointers: all views).
//!
//! **Context views.** The view of a context start is erased like a registration if no remaining operation that runs
//! while it is held reads it ([`erasable_context_views`], D149).
//!
//! **Registration.** A view registration (`enter_view`/`exit_view`) is observable only by the operations that
//! conflict with it on intersecting roots: a remaining unlent access check that writes or, if the view is exclusive,
//! any one; another registration of which at least one of the two is exclusive (a conflicting `lock` fails) — and
//! only if the view may be held when that operation runs (`Timing`: held by the operation's own function there, or
//! by a caller of it). It is erased if none of them remains and, for an exclusive view, its own site cannot be
//! entered again while the view is held: the containing function is not recursive and the program makes no indirect
//! calls (a site re-executes only after the view of its previous execution has been released at the scope exit).
//! Shared views never conflict with each other, so a shared registration that only reads and other shared
//! registrations may concern is erased even in a recursive function ([`erasable_views`]).

pub(crate) mod foreign;
pub(crate) mod lending;
pub(crate) mod views;

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::BuildHasher;

use self::foreign::{Definitions, Param, param_facts, through_param};
use self::views::{
    BodyViews, CallUnderViews, CallerKind, Callers, HeldAt, Under, View, ViewSet, calls_under_views, under_views,
};
use super::lifetime::Location;
use super::lifetime::regions::{AnchorIndex, PrivateAnchors, Regions, RootsAt, ViewRoot};
use super::{concurrency, sorted_defs};
use super::types::{Crossing, TySet, TypeRel};
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict, ViewHolder};
use crate::datastructures::ir::hir::CaptureMode;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Lent, Place, Projection, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;

/// Possible root types of the storage root containing `p`: for a global it does not leave, the global's type if it
/// is declared `mut` (a `lock` block or an arm on it holds a view on it); none for a `sync` global, whose accesses
/// hold its lock, and for an immutable one, which is never written, so that no view on it can be broken. A place
/// reached through the target of a link parameter ([`foreign::through_param`]) lies in a root of the types its
/// arguments point into as well ([`TypeRel::param_target_roots`], [`foreign::param_roots`]).
pub(crate) fn place_roots(rel: &TypeRel, body: &Body, p: &Place) -> TySet {
    if let Some(g) = p.global
        && rel.first_crossing(&body.locals, p).1 == Crossing::None
    {
        return match rel.tcx.typed.mut_statics.contains(&g) {
            true => TySet::one(rel.tcx.static_ty(g)),
            false => TySet::default(),
        };
    }
    let types = match rel.crossing_roots(&rel.last_crossing(&body.locals, p)) {
        Some(r) => r,
        None => TySet::one(body.local(p.local).ty),
    };
    let param = p.global.is_none() && (1..=body.arg_count as u32).contains(&p.local.0);
    match param.then(|| rel.param_target_roots(body.owner, p.local)).flatten() {
        Some(roots)
            if matches!(p.projection.first(), Some(Projection::Deref))
                && matches!(rel.crossings(&body.locals, p).as_slice(), [(0, Crossing::Link(_))]) =>
        {
            types.intersection(&roots)
        }
        _ => types,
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
    bodies: &FxHashMap<DefId, Body>,
    pick: &dyn Fn(&RtOpKind) -> Option<&Place>,
) -> Vec<Site> {
    mode_sites(rel, bodies, &|op| pick(op).map(|p| (p, false))).into_iter().map(|s| s.site).collect()
}

/// The sites of the operations `pick` selects in all bodies, with the mode `pick` reports for each.
fn mode_sites(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    pick: &dyn Fn(&RtOpKind) -> Option<(&Place, bool)>,
) -> Vec<ModeSite> {
    let mut out = Vec::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        for (b, bb) in body.blocks.iter().enumerate() {
            for (k, st) in bb.statements.iter().enumerate() {
                if let StatementKind::Rt(op) = &st.kind
                    && let Some((p, exclusive)) = pick(&op.kind)
                {
                    let site = Site { id: op.id, roots: place_roots(rel, body, p) };
                    out.push(ModeSite { site, exclusive, at: (b, k) });
                }
            }
        }
    }
    out
}

/// The place of a registration of a view held by `holder`, excluding reads if `exclusive`.
fn enter_views_of(op: &RtOpKind, holder: ViewHolder, exclusive: bool) -> Option<&Place> {
    match op {
        RtOpKind::EnterView { place, mutable, holder: h, .. } if *h == holder && *mutable == exclusive => Some(place),
        _ => None,
    }
}

pub(crate) fn access_checks(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::CheckAccess { place, .. } => Some(place),
        _ => None,
    }
}

/// The views of the whole program by root type (the views every access was checked against before the per-root
/// analysis; still what functions with unknown callers run under).
fn all_views(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Under {
    let mut all = Under::default();
    for holder in [ViewHolder::Lock, ViewHolder::Arm, ViewHolder::Guard] {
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
pub(crate) fn classify(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, regions: &Regions) -> HashMap<InstrId, Verdict> {
    let everything = all_views(rel, bodies);
    let views: HashMap<DefId, BodyViews> = bodies.iter().map(|(d, b)| (*d, BodyViews::new(rel, b))).collect();
    let under = under_views(rel, bodies, &views, &everything);
    // (the single definitions of every body, for the parameter facts and the checks)
    let defs: FxHashMap<DefId, Definitions> = bodies.iter().map(|(d, b)| (*d, Definitions::new(b))).collect();
    let facts = param_facts(rel, bodies, &views, &defs, regions);
    let callers = Callers::new(rel, bodies);
    let monomorphic = rel.monomorphic(bodies);
    let mut out = HashMap::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let (views, under, defs) = (&views[&d], &under[&d], &defs[&d]);
        let none = Under::default();
        let own_views = OwnViews::new(views);
        views.for_each_point(&mut |at, held| {
            let Some(StatementKind::Rt(op)) = body.blocks[at.0].statements.get(at.1).map(|st| &st.kind) else { return };
            let RtOpKind::CheckAccess { place, write, moves, lent, beside, .. } = &op.kind else { return };
            // an access through the target of a foreign-free parameter runs under no view of the callers (D243)
            let own: Option<Param> = through_param(rel, defs, place).map(|q| (d, q));
            let under = if own.is_some_and(|p| facts.free.contains(&p)) { &none } else { under };
            // ... and under no foreign view of a `lock` block or match arm through a lexically free one
            let callers_lent = own.is_some_and(|p| facts.lexically_free.contains(&p));
            let callers = callers.of(d);
            let (write, moves, lent, through_param) = (*write, *moves, *lent, own.is_some());
            let check = Access {
                id: op.id,
                at,
                place,
                write,
                moves,
                lent,
                beside,
                callers_lent,
                callers,
                through_param,
                monomorphic,
            };
            out.insert(op.id, check.verdict(rel, body, regions, (&own_views, held), under));
        });
    }
    // checks in unreachable blocks
    for s in sites(rel, bodies, &access_checks) {
        out.entry(s.id).or_insert(Verdict::Proven);
    }
    out
}

/// The views of a body, as access checks test them ([`Access::verdict`]), with what may give each a private root.
struct OwnViews<'v> {
    views: &'v BodyViews<'v>,
    /// computed for the views a check needs them for
    anchors: Vec<OnceCell<PrivateAnchors>>,
    /// the views by [`Self::anchors`], built at the first check on a private root
    by_anchors: OnceCell<AnchorIndex>,
}

impl<'v> OwnViews<'v> {
    fn new(views: &'v BodyViews<'v>) -> OwnViews<'v> {
        let anchors = views.views.iter().map(|_| OnceCell::new()).collect();
        OwnViews { views, anchors, by_anchors: OnceCell::new() }
    }

    /// What may give the view `v` a private root, computed at the first request.
    fn anchors<'a>(&'a self, regions: &'a Regions, v: usize) -> impl Fn() -> &'a PrivateAnchors {
        move || {
            let view = &self.views.views[v];
            self.anchors[v].get_or_init(|| regions.private_anchors(view.ops.iter().map(|(op, _)| *op)))
        }
    }

    /// The views of `held` that an access may conflict with, in increasing order: all of them if the access may lie
    /// in the shared root (`shared`); else, if it lies in a root of some type (`typed`), those that may share a
    /// private root with it (`access`: what may give it one); else none.
    fn tested<'a>(
        &self,
        regions: &Regions,
        held: &HeldAt,
        shared: bool,
        typed: bool,
        access: impl Fn() -> &'a PrivateAnchors,
    ) -> Vec<usize> {
        if shared {
            return held.views().iter().collect();
        }
        if !typed {
            return Vec::new();
        }
        let by_anchors = self.by_anchors.get_or_init(|| {
            let mut index = AnchorIndex::default();
            (0..self.views.views.len()).for_each(|v| index.insert(v, self.anchors(regions, v)()));
            index
        });
        let mut out: Vec<usize> = by_anchors.meeting(access()).filter(|v| held.views().contains(*v)).collect();
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// An access check of a body.
struct Access<'b> {
    id: InstrId,
    at: Location,
    place: &'b Place,
    write: bool,
    /// the write is a move out of the place (for the messages)
    moves: bool,
    /// whether it is made through a link lent by the holder of a view on its root (D193): the views of `lock` blocks
    /// and match arms do not conflict with a lent access. One lent only if the caller lent the parameter
    /// (`Lent::IfLent`) is judged as not lent: the verdict must hold for both values of the flag
    lent: Lent,
    /// the registrations of shared views of arms of the function on other fields of the root: no conflict
    beside: &'b [InstrId],
    /// it reaches its root through the target of a lexically free parameter
    /// ([`foreign::ParamFacts::lexically_free`]): the views of `lock` blocks and match arms of the callers do not
    /// conflict with it (those of the function itself still may)
    callers_lent: bool,
    /// how the function is called (words the views of its callers)
    callers: CallerKind,
    /// it reaches its root through the target of a link parameter ([`foreign::through_param`])
    through_param: bool,
    /// the program is monomorphic ([`TypeRel::monomorphic`]): only the concrete root types of the place count
    monomorphic: bool,
}

impl Access<'_> {
    /// The verdict of the check, given the views of the function (`own`), those that may be held at it (`held`) and
    /// those the function runs under.
    fn verdict(
        &self,
        rel: &TypeRel,
        body: &Body,
        regions: &Regions,
        (own, held): (&OwnViews, &HeldAt),
        under: &Under,
    ) -> Verdict {
        let types = place_roots(rel, body, self.place);
        // the generic stand-ins of a monomorphic program are no root's type: a view shares the root only through a
        // concrete one (an intersection with the concrete part is an intersection with a concrete type of the view)
        let types = if self.monomorphic { rel.concrete_roots(&types) } else { types };
        let roots_at = regions.at(self.at);
        let roots = roots_at.view_roots(self.id);
        let shared = roots.contains(&ViewRoot::Shared);
        let lent = self.lent == Lent::Yes;
        let mut reasons = Vec::new();
        // the views of this function on the same root (of a lent access: those of its contexts only)
        let anchors = OnceCell::new();
        let anchors = || anchors.get_or_init(|| regions.private_anchors([self.id]));
        let tested = own.tested(regions, held, shared, !types.is_empty(), anchors);
        // (a view on the same place may be open more often than for arms on other fields)
        let is_beside = |v: &usize| {
            let named = own.views.views[*v].ops.iter().filter(|(op, _)| self.beside.contains(op)).count();
            named > 0 && held.open_registrations(*v).is_some_and(|open| open <= named)
        };
        let tested = tested.into_iter().filter(|v| !is_beside(v));
        let tested = tested.map(|v| (&own.views.views[v], own.anchors(regions, v)));
        for (view, on) in tested.filter(|(v, _)| (self.write || v.exclusive) && !(lent && v.lends())) {
            // (a view that can share no private root with the access, and no shared one of a common type, does not
            // conflict: its roots at the point need not be computed)
            let may_conflict =
                shared && view.types.intersects(&types) || !types.is_empty() && anchors().may_meet(on());
            if !may_conflict {
                continue;
            }
            let view_roots: BTreeSet<ViewRoot> =
                view.ops.iter().flat_map(|(op, _)| roots_at.view_roots(*op)).collect();
            let same_private = roots.iter().any(|r| *r != ViewRoot::Shared && view_roots.contains(r));
            // a root without metadata (a `sync` global: no root types) carries no views
            if (same_private && !types.is_empty()) || (shared && view_roots.contains(&ViewRoot::Shared) && view.types.intersects(&types)) {
                reasons.extend(self.own_view_reasons(rel, body, view, same_private));
            }
        }
        // the views of the callers (the locks of shared-mutable storage need no check: see the module documentation)
        let (conflicts, holders) =
            if shared { under.conflicts(&types, self.write, lent || self.callers_lent) } else { (TySet::default(), BTreeSet::new()) };
        if !conflicts.is_empty() {
            let param = self.place.global.is_none() && (1..=body.arg_count as u32).contains(&self.place.local.0);
            let kind = if param { ReasonKind::Parameter } else { ReasonKind::PathJoin };
            let (on, how) = (type_names(rel, &conflicts), held_by(&holders, self.callers));
            let mut detail = match self.callers {
                CallerKind::Known => format!("a caller may hold a view of {on} during the access ({how})"),
                CallerKind::Task => format!(
                    "the function runs as a task, and the code that starts it may hold a view of {on} meanwhile ({how})"
                ),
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
            (ViewHolder::Arm, true) if self.moves => format!(
                "a match arm that binds in place is still running, and its binding {points} into the storage \
                 accessed here: moving the value out of {accessed} would leave the binding pointing into a value \
                 that was moved away (and may be destroyed)"
            ),
            (ViewHolder::Arm, true) => format!(
                "a match arm that binds in place is still running, and its binding {points} into the storage \
                 accessed here: writing {accessed} would overwrite or destroy the payload the binding still points into"
            ),
            (ViewHolder::Arm, false) => format!(
                "a match arm that may write what it binds is still running (it writes its binding, or the match is \
                 written with `&mut`), and its binding {points} into the storage accessed here: reading {accessed} \
                 would bypass the binding while it may change the payload"
            ),
            (ViewHolder::Guard, _) => format!(
                "a guard that links to a part of the matched value is still running, and its link {points} into the \
                 storage accessed here: writing {accessed} would destroy the value the guard links to if it is (a part \
                 of) the matched one"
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
            ViewHolder::Guard => "in a guard that links to a part of it",
            ViewHolder::Context if callers == CallerKind::Pointer => "for a task that is still running",
            ViewHolder::Context => "for a task it started and has not joined yet",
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
pub(crate) fn recursive(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Option<HashSet<DefId>> {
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

/// A view registration or access check with the root types of its place and whether it excludes reads (a
/// registration) or writes (a check): two of them conflict only if one of them does.
struct ModeSite {
    site: Site,
    exclusive: bool,
    at: Location,
}

impl ModeSite {
    fn conflicts(&self, other: &ModeSite) -> bool {
        (self.exclusive || other.exclusive) && self.site.roots.intersects(&other.site.roots)
    }
}

/// When the views of `lock` blocks and match arms may be held, as far as the observers of a registration are
/// concerned: a view may be held at an operation if the operation's function holds it there ([`BodyViews`]) or
/// runs under it. A function runs under the registrations held at its calls (also by destructions) and those its
/// callers run under, a least fixpoint over the call graph like [`under_views`], but per registration instead of
/// per root type; a function whose callers are not all known (called through a pointer) runs under every view.
struct Timing {
    /// the registrations whose views may be held at each operation, by the function itself
    held: HashMap<InstrId, HashSet<InstrId>>,
    /// the registrations each function runs under (`None`: every one)
    under: HashMap<DefId, Option<HashSet<InstrId>>>,
}

impl Timing {
    /// The timing of the views at the operations `sites`, or `None` if the program starts tasks: a view of a task may
    /// then be held while code of another thread runs, which the calls do not show, and every operation is taken to
    /// run while every view is held.
    fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, sites: &[&ModeSite]) -> Option<Timing> {
        let mut terminators = bodies.values().flat_map(|b| &b.blocks).map(|bb| &bb.terminator.kind);
        if terminators.any(|t| matches!(t, TerminatorKind::Call { callee: Callee::Spawn(_), .. })) {
            return None;
        }
        let views: HashMap<DefId, BodyViews> = bodies.iter().map(|(d, b)| (*d, BodyViews::new(rel, b))).collect();
        let mut at: HashMap<(DefId, Location), Vec<InstrId>> = HashMap::new();
        for s in sites {
            at.entry((s.site.id.item, s.at)).or_default().push(s.site.id);
        }
        let mut held: HashMap<InstrId, HashSet<InstrId>> = HashMap::new();
        for d in sorted_defs(bodies) {
            let views = &views[&d];
            views.for_each_point(&mut |point, here| {
                let Some(ids) = at.get(&(d, point)) else { return };
                let here = here.views();
                for id in ids {
                    held.entry(*id).or_default().extend(here.iter().flat_map(|v| registrations(&views.views[v])));
                }
            });
        }
        Some(Timing { held, under: under_registrations(rel, bodies, &views) })
    }

    /// Whether the view of the registration `view` may be held while the operation `op` runs.
    fn held_at(&self, view: &ModeSite, op: &ModeSite) -> bool {
        let id = view.site.id;
        self.held.get(&op.site.id).is_some_and(|h| h.contains(&id))
            || self.under.get(&op.site.id.item).is_none_or(|u| u.as_ref().is_none_or(|u| u.contains(&id)))
    }
}

/// The registrations of a view.
fn registrations(view: &View) -> impl Iterator<Item = InstrId> + '_ {
    view.ops.iter().map(|(op, _)| *op)
}

/// The registrations every function may run under (see [`Timing`]).
fn under_registrations(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    views: &HashMap<DefId, BodyViews>,
) -> HashMap<DefId, Option<HashSet<InstrId>>> {
    let unknown = Callers::new(rel, bodies);
    let start = |d: &DefId| (unknown.of(*d) == CallerKind::Known).then(HashSet::new);
    let mut under: HashMap<DefId, Option<HashSet<InstrId>>> = bodies.keys().map(|d| (*d, start(d))).collect();
    let calls: Vec<(DefId, Vec<CallUnderViews>)> =
        sorted_defs(bodies).into_iter().map(|d| (d, calls_under_views(rel, &views[&d]))).collect();
    loop {
        let mut changed = false;
        for (caller, calls) in &calls {
            for (callee, held) in calls {
                // an unknown callee is one of the functions that already run under every view
                let Some(callee) = *callee else { continue };
                let from: Option<HashSet<InstrId>> = under[caller].clone().map(|mut u| {
                    u.extend(held.iter().flat_map(|v| registrations(&views[caller].views[v])));
                    u
                });
                let Some(target) = under.get_mut(&callee) else { continue };
                let before = target.as_ref().map(HashSet::len);
                *target = match (target.take(), from) {
                    (Some(mut t), Some(f)) => {
                        t.extend(f);
                        Some(t)
                    }
                    _ => None,
                };
                changed |= target.as_ref().map(HashSet::len) != before;
            }
        }
        if !changed {
            return under;
        }
    }
}

/// Erasable view registrations (both `enter_view` and the matching `exit_view`), with the observers of every kept
/// one: the access checks that conflict with it and may run while its view is held, else the other registrations
/// that conflict with it while one of the two views is held, else the registration itself (an exclusive one in a
/// function that may be re-entered while the view is held).
///
/// A lock view is read only by remaining unlent access checks and by `enter_view` (lent checks and the views of
/// context starts read only the thread views, `oofrt_access_conflict`), and only a conflicting one fails because of
/// it: a write check or an exclusive registration for a shared view, any of them for an exclusive one; and only
/// while the view is held ([`Timing`]). A registration none of whose readers can see it is unobservable. Shared
/// views never conflict with each other, not even with another execution of the same site, so a shared
/// registration needs no test for re-entry. The relation between registrations is symmetric (two views conflict if
/// either is entered while the other is held), so a registration erased for that reason never was the observer
/// that keeps another one.
pub(crate) fn erasable_views<S: BuildHasher>(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    erased: &HashSet<InstrId, S>,
) -> (HashSet<InstrId>, HashMap<InstrId, Vec<InstrId>>) {
    let checks: Vec<ModeSite> = mode_sites(rel, bodies, &|op| match op {
        RtOpKind::CheckAccess { place, write, lent: Lent::No | Lent::IfLent(_), .. } => Some((place, *write)),
        _ => None,
    });
    let checks: Vec<ModeSite> = checks.into_iter().filter(|c| !erased.contains(&c.site.id)).collect();
    let enters = mode_sites(rel, bodies, &|op| match op {
        RtOpKind::EnterView { place, mutable, .. } => Some((place, *mutable)),
        _ => None,
    });
    // the timing of the views is computed only if some registration has a conflicting reader at all
    let conflicting = enters.iter().any(|e| {
        checks.iter().any(|c| c.conflicts(e)) || enters.iter().any(|o| o.site.id != e.site.id && o.conflicts(e))
    });
    let timing = match conflicting {
        true => Timing::new(rel, bodies, &checks.iter().chain(&enters).collect::<Vec<_>>()),
        false => None,
    };
    let held_at = |view: &ModeSite, op: &ModeSite| timing.as_ref().is_none_or(|t| t.held_at(view, op));
    let observes_check = |c: &&ModeSite, e: &ModeSite| c.conflicts(e) && held_at(e, c);
    let observes_enter = |o: &&ModeSite, e: &ModeSite| {
        o.site.id != e.site.id && o.conflicts(e) && (held_at(e, o) || held_at(o, e))
    };
    let rec = recursive(rel, bodies);
    let mut out = HashSet::new();
    let mut kept = HashMap::new();
    for e in &enters {
        let mut observers: Vec<InstrId> = checks.iter().filter(|c| observes_check(c, e)).map(|c| c.site.id).collect();
        if observers.is_empty() {
            observers = enters.iter().filter(|o| observes_enter(o, e)).map(|o| o.site.id).collect();
        }
        let reentrant = e.exclusive && rec.as_ref().is_none_or(|r| r.contains(&e.site.id.item));
        match observers.is_empty() {
            true if !reentrant => {
                out.insert(e.site.id);
            }
            false => {
                kept.insert(e.site.id, observers);
            }
            true => {
                kept.insert(e.site.id, vec![e.site.id]);
            }
        }
    }
    // the matching exits: those of the same place, mode and holder in the same function, if all their registrations are
    // erased (registrations of one place and mode have the same roots, so they are erased together)
    for d in sorted_defs(bodies) {
        let ops = bodies[&d].blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Rt(op) => Some(op),
            _ => None,
        });
        let (mut enters, mut exits): (Vec<_>, Vec<_>) = (Vec::new(), Vec::new());
        for op in ops {
            match &op.kind {
                RtOpKind::EnterView { place, mutable, holder, .. } => enters.push((op.id, (place, *mutable, *holder))),
                RtOpKind::ExitView { place, mutable, holder } => exits.push((op.id, (place, *mutable, *holder))),
                _ => {}
            }
        }
        for (x, key) in exits {
            let mut same = enters.iter().filter(|(_, k)| *k == key).peekable();
            if same.peek().is_some() && same.all(|(e, _)| out.contains(e)) {
                out.insert(x);
            }
        }
    }
    (out, kept)
}

/// An operation that reads the views held on a root: an access check, a view registration, the view of a context
/// start (which fails if a conflicting view is held), or the isolation check of a value a context start reads by link
/// (which counts no link from outside while other contexts read the root, `oofrt_iso_finish`).
struct Reader {
    id: InstrId,
    /// the operation whose places are its roots ([`RootsAt::view_roots`]): itself, or for an isolation check the
    /// view site of its argument
    site: InstrId,
    at: Location,
    /// the possible root types of its place
    types: TySet,
    /// it reads views that only exclude writes: a write check, an exclusive registration or an isolation check
    writes: bool,
}

/// The access checks and view registrations of all bodies that are not erased, and the views of their context
/// starts.
fn readers<S: BuildHasher>(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    views: &HashMap<DefId, BodyViews>,
    erased: &HashSet<InstrId, S>,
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
                    let types = place_roots(rel, body, place);
                    out.push(Reader { id: op.id, site: op.id, at: (b, k), types, writes });
                }
            }
        }
        for (_, at, view) in views[&d].context_views() {
            let id = view.ops[0].0;
            out.push(Reader { id, site: id, at, types: view.types.clone(), writes: view.exclusive });
        }
        out.extend(read_isolation_checks(body, &views[&d], erased));
    }
    out
}

/// The remaining isolation checks of values that context starts of `body` read by link, as readers of the shared
/// views of other contexts on the same roots: while such views are held, links from outside into the value are
/// those of readers, and the check must not count them (whether they exist depends on the schedule).
fn read_isolation_checks<'v, S: BuildHasher>(
    body: &'v Body,
    views: &'v BodyViews,
    erased: &'v HashSet<InstrId, S>,
) -> impl Iterator<Item = Reader> + 'v {
    views.context_views().flat_map(move |(_, at, view)| {
        let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &body.blocks[at.0].terminator.kind else {
            return None;
        };
        let site = view.ops[0].0;
        let arg = s.args.iter().find(|a| a.view == Some(site) && a.mode == CaptureMode::Read)?;
        let id = arg.isolation.filter(|id| !erased.contains(id))?;
        Some(Reader { id, site, at, types: view.types.clone(), writes: true })
    })
}

/// Erasable views of context starts (D149), with the observers of every kept one. A context view is observed by the
/// remaining access checks and view registrations (including the views of other context starts) that conflict with
/// it (a shared view also with the remaining isolation checks of values context starts read by link) and
///
/// - lie in the starting function where the view may be held (from the start until the future is joined,
///   [`BodyViews`]) and may concern its root — the start itself among them, if it may run again while the view of
///   an earlier run is held; or
/// - concern a shared root of an intersecting root type anywhere: code that reached the root through a link (a
///   callee, another context, a recursive call of the function).
///
/// A view that none of them observes is erased: no operation that runs while it is held reads it. (A conflicting
/// view held when the context starts is found by the access check of the link the context is given.)
pub(crate) fn erasable_context_views<S: BuildHasher>(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    regions: &Regions,
    erased: &HashSet<InstrId, S>,
) -> (HashSet<InstrId>, HashMap<InstrId, Vec<InstrId>>) {
    let views: HashMap<DefId, BodyViews> = bodies.iter().map(|(d, b)| (*d, BodyViews::new(rel, b))).collect();
    let readers = readers(rel, bodies, &views, erased);
    let mut at_point: FxHashMap<(DefId, Location), Vec<usize>> = FxHashMap::default();
    let mut by_id: FxHashMap<InstrId, Vec<usize>> = FxHashMap::default();
    for (k, r) in readers.iter().enumerate() {
        at_point.entry((r.id.item, r.at)).or_default().push(k);
        by_id.entry(r.id).or_default().push(k);
    }
    // the roots of the views of each reader (and whether the shared root is one of them), computed once for all the
    // context views that test it, and the roots of the views judged at each reader
    let reader_roots: Vec<OnceCell<(BTreeSet<ViewRoot>, bool)>> = readers.iter().map(|_| Default::default()).collect();
    let reader_at: Vec<RootsAt> = readers.iter().map(|r| regions.at(r.at)).collect();
    let roots_of = |k: usize| {
        reader_roots[k].get_or_init(|| {
            let roots = reader_at[k].view_roots(readers[k].site);
            let on_shared = roots.contains(&ViewRoot::Shared);
            (roots, on_shared)
        })
    };
    let reader_anchors: Vec<OnceCell<PrivateAnchors>> = readers.iter().map(|_| OnceCell::new()).collect();
    // the readers on the shared root that read views excluding writes only (`Reader::writes`) and the others, built
    // at the first context view that may conflict with them: a reader observes a view not held where it is only
    // through the shared root
    let on_shared: [OnceCell<Vec<usize>>; 2] = Default::default();
    let on_shared_of = |writes: bool| {
        on_shared[usize::from(writes)].get_or_init(|| {
            let found = readers.iter().enumerate().filter(|(_, r)| r.writes == writes);
            found.filter(|(k, _)| roots_of(*k).1).map(|(k, _)| k).collect()
        })
    };
    let mut out = HashSet::new();
    let mut kept = HashMap::new();
    for d in sorted_defs(bodies) {
        let views = &views[&d];
        if views.context_views().next().is_none() {
            continue;
        }
        // the views that may be held at the readers of this body, by id (readers of one operation at several points
        // see the union of their points: reader ids need not be unique)
        let mut held_at: FxHashMap<InstrId, ViewSet> = FxHashMap::default();
        views.for_each_point(&mut |at, held| {
            for &k in at_point.get(&(d, at)).into_iter().flatten() {
                held_at.entry(readers[k].id).or_default().union_with(held.views());
            }
        });
        // the readers that may be held somewhere, by what may give them a private root: a reader observes a view
        // held where it is only on the shared root or on a private root they may share
        let mut private = AnchorIndex::default();
        for &k in held_at.keys().flat_map(|id| &by_id[id]) {
            private.insert(k, reader_anchors[k].get_or_init(|| regions.private_anchors([readers[k].site])));
        }
        for (i, _, view) in views.context_views() {
            let site = view.ops[0].0;
            let anchors = regions.private_anchors([site]);
            // whether the reader `k` observes the view
            let observes = |k: usize| {
                let r = &readers[k];
                if !(r.writes || view.exclusive) {
                    return false;
                }
                let (roots, on_shared) = roots_of(k);
                let shared = *on_shared && r.types.intersects(&view.types);
                let held = held_at.get(&r.id).is_some_and(|h| h.contains(i));
                // (a private root of the reader lies under the view only if they may share one)
                let same_private = || {
                    let reader = reader_anchors[k].get_or_init(|| regions.private_anchors([r.site]));
                    reader.may_meet(&anchors) && {
                        let on = reader_at[k].view_roots(site);
                        roots.iter().any(|x| on.contains(x))
                    }
                };
                shared || held && (*on_shared || same_private())
            };
            // (no other reader observes it; the observers in the order of the readers)
            let mut candidates: Vec<usize> = private.meeting(&anchors).collect();
            candidates.extend(on_shared_of(true));
            if view.exclusive {
                candidates.extend(on_shared_of(false));
            }
            candidates.sort_unstable();
            candidates.dedup();
            let observers: Vec<InstrId> =
                candidates.into_iter().filter(|k| observes(*k)).map(|k| readers[k].id).collect();
            if observers.is_empty() {
                out.insert(site);
            } else {
                kept.insert(site, observers);
            }
        }
    }
    (out, kept)
}
