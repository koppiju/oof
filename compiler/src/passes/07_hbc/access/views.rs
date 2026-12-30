//! The views that may be held at every point of a body, and by the callers of every function.
//!
//! A view is held
//!
//! - *lexically*: by a `lock` block, from its `enter_view` to its `exit_view`. Views are identified by their place
//!   and mode; the analysis counts how many registrations of each may be open (blocks nest);
//! - *by a context*: on the storage it uses by link, from its start until its future is joined. The analysis
//!   follows the future through the future holders of the body ([`futures`]: locals, arrays of futures, calls
//!   that join it); a future that goes anywhere else keeps its views for the rest of the body.
//!
//! [`futures`]: crate::passes::hbc::futures
//!
//! Both are *may* facts (a forward analysis; at joins the larger counts and the unions).
//!
//! **Callers.** A function runs *under* the views its callers hold at the call (and those they run under): a
//! least fixpoint over the call graph, as sets of root types ([`Under`]). Destructions call the user destructors of
//! the destroyed values. A task start is an edge too: the task runs under the views the starting code holds at the
//! start and those it runs under ([`under_views`] argues why no other thread's view matters). Functions whose
//! callers are not all known (called through a pointer) run under every view of the program: `everything`.

use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::place_roots;
use crate::datastructures::instrumentation::ViewHolder;
use crate::datastructures::ir::hir::CaptureMode;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Place, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::lifetime::Location;
use crate::passes::hbc::futures::{Futures, Step};
use crate::passes::hbc::local_map::{ChunkSummaries, LocalMap};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// More open registrations of one view than this are not counted: the view then stays held.
const MAX_NESTING: u8 = 8;

/// A view that may be held at a point of a body.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct View {
    /// the registrations (`enter_view` operations, or the view site of a context start) that may have created it,
    /// with what holds the view they register (`lock` blocks and match arms may register the same lexical view)
    pub ops: Vec<(InstrId, ViewHolder)>,
    /// it excludes reads as well
    pub exclusive: bool,
    /// the possible root types of the storage root it is held on
    pub types: TySet,
    /// the place it is registered on (`None` for the view of a context start, held on the target of a link)
    pub place: Option<Place>,
}

impl View {
    /// Whether it is held by `lock` blocks, match arms or guards (not by a context).
    pub(crate) fn is_lexical(&self) -> bool {
        self.place.is_some()
    }

    /// Whether an access through a link lent by a holder of a view on the root (D193) does not conflict with this one
    /// ([`lent_access_passes`]).
    pub(crate) fn lends(&self) -> bool {
        self.ops.iter().all(|(_, h)| lent_access_passes(*h))
    }
}

/// Whether an access through a link lent by a holder of an exclusive view (D193) misses the views `holder` holds on the
/// root: no other `lock` block or arm holds one then. A guard may hold one of another part of the root, and a write beside
/// the lent part (`CheckAccess::beside`) may reach that.
fn lent_access_passes(holder: ViewHolder) -> bool {
    matches!(holder, ViewHolder::Lock | ViewHolder::Arm)
}

/// A set of views of a body (indices into [`BodyViews::views`]) as a bit set: built without sorting or allocating per
/// view, and iterated in increasing order (a body with many tasks holds about as many views at most points).
#[derive(Debug, Clone, Default)]
pub(crate) struct ViewSet(Vec<u64>);

impl ViewSet {
    pub(crate) fn insert(&mut self, v: usize) {
        let (word, bit) = (v / 64, v % 64);
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1 << bit;
    }

    pub(crate) fn contains(&self, v: usize) -> bool {
        self.0.get(v / 64).is_some_and(|w| w & (1 << (v % 64)) != 0)
    }

    /// Adds the views of `o`.
    pub(crate) fn union_with(&mut self, o: &ViewSet) {
        if self.0.len() < o.0.len() {
            self.0.resize(o.0.len(), 0);
        }
        self.0.iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }

    /// The views, in increasing order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, w)| {
            let mut rest = *w;
            std::iter::from_fn(move || {
                let bit = (rest != 0).then(|| rest.trailing_zeros() as usize)?;
                rest &= rest - 1;
                Some(i * 64 + bit)
            })
        })
    }
}

impl FromIterator<usize> for ViewSet {
    fn from_iter<I: IntoIterator<Item = usize>>(it: I) -> ViewSet {
        let mut out = ViewSet::default();
        it.into_iter().for_each(|v| out.insert(v));
        out
    }
}

/// The views of the contexts of one future, sorted and without repetitions: mostly one view (the context that
/// made the future), so a sorted vector is the cheapest set to copy and to join into a [`ViewSet`] (a bit set of
/// one future would span every view index below its own).
#[derive(Debug, Clone, Default, PartialEq)]
struct FutureViews(Vec<usize>);

impl FutureViews {
    fn insert(&mut self, v: usize) {
        if let Err(i) = self.0.binary_search(&v) {
            self.0.insert(i, v);
        }
    }

    fn union_with(&mut self, o: &FutureViews) {
        o.0.iter().for_each(|v| self.insert(*v));
    }
}

/// The views of the futures in the locals of a chunk of [`Held::promised`], for every chunk seen: the states of the
/// points of a body share most chunks.
type ChunkViews = ChunkSummaries<FutureViews, ViewSet>;

/// The views that may be held at a point, as indices into the views of the body ([`BodyViews::views`]).
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct Held {
    /// lexical views with the number of their open registrations
    lexical: BTreeMap<usize, u8>,
    /// the views of the contexts whose futures are in these locals (a body may have many futures: clones share the
    /// map, [`LocalMap`])
    promised: LocalMap<FutureViews>,
    /// the views of contexts whose futures left the locals of the body
    loose: BTreeSet<usize>,
}

impl Held {
    /// The indices of the views. The views of the futures are united by chunks of the map ([`ChunkViews`]).
    fn views(&self, chunks: &mut ChunkViews) -> ViewSet {
        let mut out: ViewSet = self.lexical_views().chain(self.loose.iter().copied()).collect();
        let union = |entries: &mut dyn Iterator<Item = (Local, &FutureViews)>| {
            entries.flat_map(|(_, vs)| &vs.0).copied().collect::<ViewSet>()
        };
        self.promised.for_each_summary(chunks, union, |vs| out.union_with(vs));
        out
    }

    /// The indices of the lexical views (those of `lock` blocks, match arms and guards, [`View::is_lexical`]).
    fn lexical_views(&self) -> impl Iterator<Item = usize> + '_ {
        self.lexical.iter().filter(|(_, n)| **n > 0).map(|(v, _)| *v)
    }

    /// The union; returns whether `self` changed.
    fn join(&mut self, other: &Held) -> bool {
        let before = self.clone();
        for (v, n) in &other.lexical {
            let e = self.lexical.entry(*v).or_insert(0);
            *e = (*e).max(*n);
        }
        for (p, vs) in other.promised.iter() {
            self.promised.entry_or_default(p).union_with(vs);
        }
        self.loose.extend(other.loose.iter().copied());
        *self != before
    }

    /// The views of the futures in a holder move with them, end, or are lost (kept for the rest of the body).
    fn step(&mut self, step: Step) {
        match step {
            Step::Move { from, to, keep } => {
                let vs = if keep { self.promised.get(&from).cloned() } else { self.promised.remove(&from) };
                if let Some(vs) = vs {
                    self.promised.entry_or_default(to).union_with(&vs);
                }
            }
            Step::End(l) => {
                self.promised.remove(&l);
            }
            Step::Lost(l) => self.loose.extend(self.promised.remove(&l).unwrap_or_default().0),
        }
    }
}

/// The state of [`Held`] at a point of a body ([`BodyViews::for_each_point`]). A body that starts many contexts
/// holds many views at once: the set of their indices is computed at the first request and kept for the following
/// points of the block, until the state changes, and for the later walks over the body.
pub(crate) struct HeldAt<'a> {
    held: &'a Held,
    views: &'a OnceCell<ViewSet>,
    chunks: &'a RefCell<ChunkViews>,
}

impl HeldAt<'_> {
    /// The indices of the views ([`Held::views`]).
    pub(crate) fn views(&self) -> &ViewSet {
        self.views.get_or_init(|| self.held.views(&mut self.chunks.borrow_mut()))
    }

    /// How many registrations of the lexical view `v` may be open (`None`: not known, [`MAX_NESTING`] or more).
    pub(crate) fn open_registrations(&self, v: usize) -> Option<usize> {
        let open = self.held.lexical.get(&v).copied().unwrap_or(0);
        (open < MAX_NESTING).then_some(open.into())
    }
}

/// The views of one body and where they may be held.
pub(crate) struct BodyViews<'b> {
    body: &'b Body,
    futures: Futures<'b>,
    pub views: Vec<View>,
    /// lexical views by place and mode
    lexical: Vec<(Place, bool)>,
    /// the views of every context start (by block)
    started: HashMap<usize, BTreeSet<usize>>,
    /// the state at the entry of every block
    ins: Vec<Option<Held>>,
    /// the views held at the points of every block that [`Self::for_each_point`] visited, by the first point of
    /// each run of points with the same state; computed at the first request and kept for the later visits (several
    /// visitors walk the same body)
    held: Vec<OnceCell<Box<[OnceCell<ViewSet>]>>>,
    /// the views of the futures in the chunks of the states, for [`Held::views`]
    chunks: RefCell<ChunkViews>,
}

impl<'b> BodyViews<'b> {
    pub(crate) fn new(rel: &'b TypeRel<'b>, body: &'b Body) -> BodyViews<'b> {
        let (views, lexical, started) = (Vec::new(), Vec::new(), HashMap::new());
        let held = body.blocks.iter().map(|_| OnceCell::new()).collect();
        let futures = Futures::new(rel, body);
        let chunks = RefCell::default();
        let mut out = BodyViews { body, futures, views, lexical, started, ins: Vec::new(), held, chunks };
        // lexical views first: their indices are those of `lexical`
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::EnterView { place, mutable, holder, .. } = &op.kind
            {
                let v = out.lexical_view(place, *mutable);
                out.views[v].ops.push((op.id, *holder));
                out.views[v].types.extend(&place_roots(rel, body, place));
            }
        }
        for (b, bb) in body.blocks.iter().enumerate() {
            let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind else { continue };
            for (a, op) in s.args.iter().zip(args) {
                let Some(site) = a.view else { continue };
                let target = op.place().and_then(|p| rel.place_ty(&body.locals, p)).and_then(|t| match rel.kind(t) {
                    TyKind::Link { target, .. } => Some(*target),
                    _ => None,
                });
                let types = target.map(TySet::one).unwrap_or_else(TySet::all);
                out.started.entry(b).or_default().insert(out.views.len());
                let exclusive = a.mode == CaptureMode::Write;
                out.views.push(View { ops: vec![(site, ViewHolder::Context)], exclusive, types, place: None });
            }
        }
        let join = |acc: &mut Held, new: &Held| acc.join(new);
        let transfer = |b: usize, s: &Held| {
            let mut s = s.clone();
            out.block(b, &mut s, &mut |_, _, _| {});
            same_on_all_edges(body, b, Some(s))
        };
        out.ins = forward(body, Held::default(), &join, &transfer);
        out
    }

    /// The index of the lexical view on `place` (created if new).
    fn lexical_view(&mut self, place: &Place, mutable: bool) -> usize {
        let key = (place.clone(), mutable);
        if let Some(i) = self.lexical.iter().position(|k| *k == key) {
            return i;
        }
        self.lexical.push(key);
        let place = Some(place.clone());
        self.views.push(View { ops: Vec::new(), exclusive: mutable, types: TySet::default(), place });
        self.lexical.len() - 1
    }

    /// Runs block `b` from the state `s`; `at(k, held, changed)` sees the state before every statement `k` and before
    /// the terminator, and whether it may differ from the state of the previous call (always at the first).
    fn block(&self, b: usize, s: &mut Held, at: &mut dyn FnMut(usize, &Held, bool)) {
        let bb = &self.body.blocks[b];
        let mut changed = true;
        for (k, st) in bb.statements.iter().enumerate() {
            at(k, s, std::mem::take(&mut changed));
            if let StatementKind::Rt(op) = &st.kind {
                match &op.kind {
                    RtOpKind::EnterView { place, mutable, .. } => {
                        if let Some(v) = self.lexical.iter().position(|(p, m)| p == place && m == mutable) {
                            let n = s.lexical.entry(v).or_insert(0);
                            *n = (*n + 1).min(MAX_NESTING);
                            changed = true;
                        }
                    }
                    RtOpKind::ExitView { place, mutable, .. } => {
                        if let Some(v) = self.lexical.iter().position(|(p, m)| p == place && m == mutable)
                            && let Some(n) = s.lexical.get_mut(&v).filter(|n| **n < MAX_NESTING)
                        {
                            *n = n.saturating_sub(1);
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            let steps = self.futures.statement(&st.kind);
            changed |= !steps.is_empty();
            steps.into_iter().for_each(|step| s.step(step));
        }
        at(bb.statements.len(), s, changed);
        self.futures.terminator(&bb.terminator.kind).into_iter().for_each(|step| s.step(step));
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
            && let Some(views) = self.started.get(&b)
        {
            match destination.whole_local().filter(|p| self.futures.holder(*p)) {
                Some(p) => {
                    let promised = s.promised.entry_or_default(p);
                    views.iter().for_each(|v| promised.insert(*v));
                }
                None => s.loose.extend(views.iter().copied()),
            }
        }
    }

    /// The views of the context starts of the body: the index, the location of the start (its terminator) and the
    /// view.
    pub(crate) fn context_views(&self) -> impl Iterator<Item = (usize, Location, &View)> {
        let mut starts: Vec<(usize, Location)> = self
            .started
            .iter()
            .flat_map(|(b, vs)| vs.iter().map(|v| (*v, (*b, self.body.blocks[*b].statements.len()))))
            .collect();
        starts.sort();
        starts.into_iter().map(|(v, at)| (v, at, &self.views[v]))
    }

    /// Calls `visit(location, held)` with the views that may be held before every statement and terminator of the
    /// reached blocks (`held.views()`, which is computed only at the points a visitor is interested in, and once for
    /// all visitors).
    pub(crate) fn for_each_point(&self, visit: &mut dyn FnMut(Location, &HeldAt)) {
        for (b, s) in self.ins.iter().enumerate() {
            let Some(s) = s else { continue };
            let points = self.body.blocks[b].statements.len() + 1;
            let views = self.held[b].get_or_init(|| (0..points).map(|_| OnceCell::new()).collect());
            // the first point of the current run of points with the same state
            let mut first = 0;
            self.block(b, &mut s.clone(), &mut |k, held, changed| {
                if changed {
                    first = k;
                }
                visit((b, k), &HeldAt { held, views: &views[first], chunks: &self.chunks });
            });
        }
    }
}

/// The root types on which views may be held while a function runs, by what holds the views and whether they
/// exclude reads (what holds them words the checks that conflict with them).
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub(crate) struct Under {
    views: BTreeMap<(ViewHolder, bool), TySet>,
}

impl Under {
    pub(crate) fn add(&mut self, view: &View) {
        for (_, h) in &view.ops {
            self.add_types(*h, &view.types, view.exclusive);
        }
    }

    /// Views held by `holder` on roots of the `types`, excluding reads if `exclusive`.
    pub(crate) fn add_types(&mut self, holder: ViewHolder, types: &TySet, exclusive: bool) {
        self.views.entry((holder, exclusive)).or_default().extend(types);
    }

    /// The views that conflict with a write (`write`) or a read of a root of the `types`: the root types they may be
    /// held on among the `types`, and what may hold them. An access through a lent link (`lent`, D193) conflicts
    /// with no view of a `lock` block or match arm.
    pub(crate) fn conflicts(&self, types: &TySet, write: bool, lent: bool) -> (TySet, BTreeSet<ViewHolder>) {
        let mut on = TySet::default();
        let mut holders = BTreeSet::new();
        for ((h, exclusive), held) in &self.views {
            if (write || *exclusive) && !(lent && lent_access_passes(*h)) && held.intersects(types) {
                on.extend(&held.intersection(types));
                holders.insert(*h);
            }
        }
        (on, holders)
    }

    fn extend(&mut self, o: &Under) {
        for (k, types) in &o.views {
            self.views.entry(*k).or_default().extend(types);
        }
    }
}

/// How a function is called, as far as the views of its callers are concerned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CallerKind {
    /// only by the direct calls (and destructions) the analysis sees
    Known,
    /// it runs as a task, concurrently with the code that starts it (its edges are the task starts)
    Task,
    /// through a function pointer the analysis does not resolve
    Pointer,
}

/// The functions whose callers are not all known: those run as tasks and those called through pointers.
pub(crate) struct Callers {
    tasks: HashSet<DefId>,
    pointers: HashSet<DefId>,
}

impl Callers {
    pub(crate) fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Callers {
        let mut tasks = HashSet::new();
        for bb in bodies.values().flat_map(|b| &b.blocks) {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &bb.terminator.kind {
                tasks.insert(s.func);
            }
        }
        Callers { tasks, pointers: rel.called_indirectly(bodies) }
    }

    /// How `f` is called (a function both run as a task and called through a pointer counts as called through a
    /// pointer).
    pub(crate) fn of(&self, f: DefId) -> CallerKind {
        if self.pointers.contains(&f) {
            CallerKind::Pointer
        } else if self.tasks.contains(&f) {
            CallerKind::Task
        } else {
            CallerKind::Known
        }
    }
}

/// A call, a task start (the task's function), or a destructor run by a destruction (`None`: an unknown callee),
/// with the views of the caller that may be held at it.
pub(crate) type CallUnderViews = (Option<DefId>, ViewSet);

/// The calls of a body with the views that may be held at them.
pub(crate) fn calls_under_views(rel: &TypeRel, views: &BodyViews) -> Vec<CallUnderViews> {
    let body = views.body;
    let mut out = Vec::new();
    views.for_each_point(&mut |(b, k), held| {
        let bb = &body.blocks[b];
        match bb.statements.get(k) {
            Some(st) => {
                let Some((places, _)) = destroyed_places(&st.kind) else { return };
                for p in places {
                    match rel.place_ty(&body.locals, p) {
                        Some(t) => out.extend(rel.destructors(t).into_iter().map(|d| (Some(d), held.views().clone()))),
                        None => out.push((None, held.views().clone())),
                    }
                }
            }
            None => match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(f), .. } => out.push((Some(*f), held.views().clone())),
                TerminatorKind::Call { callee: Callee::Spawn(s), .. } => out.push((Some(s.func), held.views().clone())),
                TerminatorKind::Call { callee: Callee::Indirect(_), .. } => out.push((None, held.views().clone())),
                _ => {}
            },
        }
    });
    out
}

/// A call, a task start or a destructor (as in [`CallUnderViews`]) with what the views held at it add to the views the
/// callee runs under.
type CallUnder = (Option<DefId>, Under);

/// The calls of a body ([`calls_under_views`]) with what the views held at them add to the views the callee runs
/// under: the union of [`Under::add`] over the views. The views that add the same are grouped first, so that a call
/// under many views (in a body that starts many tasks) costs one pass over its views and a union per group, and calls
/// under the same groups share the union.
fn calls_under(rel: &TypeRel, views: &BodyViews) -> Vec<CallUnder> {
    let mut groups: Vec<Under> = Vec::new();
    let mut index: HashMap<Under, usize> = HashMap::new();
    let group: Vec<usize> = views
        .views
        .iter()
        .map(|view| {
            let mut added = Under::default();
            added.add(view);
            *index.entry(added).or_insert_with_key(|added| {
                groups.push(added.clone());
                groups.len() - 1
            })
        })
        .collect();
    let mut by_groups: HashMap<Vec<usize>, Under> = HashMap::new();
    let mut union = |held: &ViewSet| {
        let present: ViewSet = held.iter().map(|v| group[v]).collect();
        let present: Vec<usize> = present.iter().collect();
        let added = by_groups.entry(present).or_insert_with_key(|present| {
            let mut added = Under::default();
            present.iter().for_each(|g| added.extend(&groups[*g]));
            added
        });
        added.clone()
    };
    calls_under_views(rel, views).into_iter().map(|(callee, held)| (callee, union(&held))).collect()
}

/// The views every function may run under (see the module documentation). `everything`: all views of the program
/// by type, for the functions called through pointers.
///
/// *Tasks.* A function run as a task starts from the views held where it is started, like a callee, instead of every
/// view of the program: a lexical view of another thread can only lie on storage that thread reaches, and the
/// storage a task reaches is its own (no other thread reaches it: values given to a task or to `sync` storage are
/// isolated), `sync` storage (every access under its lock, which excludes the lock holders' views: see `access`),
/// or the storage of its links, which point into the frame of the starting function (copies of links cannot be
/// given to a task). On that frame only the starter and the tasks it starts hold views: those held at the start are
/// in the edge, and every later access of the starter (or of a task it starts later) that reaches the storage —
/// and through which alone a later view of it could be registered or used — is checked against the task's view
/// (the analysis of the starter sees it held until the join), so it fails before it conflicts. The views of
/// contexts (`ViewHolder::Context`) follow the same edges: a task the starter started and has not joined at the
/// start is one of its views there.
pub(crate) fn under_views(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    views: &HashMap<DefId, BodyViews>,
    everything: &Under,
) -> HashMap<DefId, Under> {
    let unknown = Callers::new(rel, bodies);
    let start = |d: &DefId| if unknown.of(*d) == CallerKind::Pointer { everything.clone() } else { Under::default() };
    let mut under: HashMap<DefId, Under> = bodies.keys().map(|d| (*d, start(d))).collect();
    let calls: Vec<(DefId, Vec<CallUnder>)> =
        sorted_defs(bodies).into_iter().map(|d| (d, calls_under(rel, &views[&d]))).collect();
    loop {
        let mut changed = false;
        for (caller, calls) in &calls {
            for (callee, held) in calls {
                // an unknown callee is one of the functions that already run under everything
                let Some(callee) = *callee else { continue };
                let mut u = under[caller].clone();
                u.extend(held);
                let Some(target) = under.get_mut(&callee) else { continue };
                let before = target.clone();
                target.extend(&u);
                changed |= *target != before;
            }
        }
        if !changed {
            return under;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ViewSet;

    #[test]
    fn view_sets_iterate_their_views_in_increasing_order() {
        let mut a: ViewSet = [130, 3, 64, 3, 0].into_iter().collect();
        assert_eq!(a.iter().collect::<Vec<_>>(), vec![0, 3, 64, 130]);
        assert!(a.contains(64) && !a.contains(65) && !a.contains(1000));
        a.union_with(&[1, 200].into_iter().collect());
        assert_eq!(a.iter().collect::<Vec<_>>(), vec![0, 1, 3, 64, 130, 200]);
    }
}
