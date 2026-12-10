//! Values that move into shared-mutable storage are unlinked (book: `concurrency.md`, "Lock blocks", "Values that
//! move in are unlinked").
//!
//! Every access to `sync` storage holds its lock because the storage is only reached through the binding of a
//! `lock` block, and no link derived from a binding outlives its block (`lock_links`). A link that existed *before*
//! its target became part of `sync` storage is not derived from any binding:
//!
//! ```oof
//! l := &y[0]
//! lock G as mut d { d.items = y }     // the elements of `y` are storage of `G` now
//! use(l)                              // reads them without the lock of `G`
//! ```
//!
//! Counted links keep such a link from dangling, but its target is written by other threads under the lock, so
//! reading through it is a data race. The rule: **when a value that owns heap storage moves into `sync` storage, no
//! link points into the storage it owns.** (`sync` storage holds no links to other storage, so the value has no
//! links of its own to account for; `sync` objects it owns are not entered, since links to them need their lock.)
//!
//! **Where values enter.** `sync` storage receives a value
//!
//! - when a `sync` variable or global gets its first value, or an object behind a `*sync` / `*mut sync` owner is
//!   created;
//! - by a store through the binding of a `lock` block, or through a link derived from it: an assignment, `push`,
//!   `replace`, `swap`;
//! - by a function that is lent the locked storage for writing (it is given a mutable link derived from a binding,
//!   or a value that holds such a link, directly or behind further links), which may store what it reaches into
//!   it.
//!
//! **Checks.** This pass finds these moves with the link-flow analysis in lock-scoping mode (the destination's
//! links name the binding) and inserts an isolation check (`T`, [`RtOpKind::CheckIsolated`] of the moved value)
//! before each of them: of the moved operand of a store, and of every value a callee may move into the lent
//! storage by its region summary — its by-value arguments and the targets of its other mutable link arguments in
//! the class of the lent parameter, or those it moves into storage found behind the parameter that holds the link
//! (`RegionSummary::strays`). The value of a call stored directly into a `sync` variable is checked after the
//! call. The checks are ordinary instrumentation sites, inserted in every mode: the lifetime analysis proves them
//! where no link can point into the value, rejects the program where a link variable that is used later may (the
//! static obligation of every lifetime check), and leaves a reported runtime check otherwise. A value read from
//! locked storage needs no check when it is stored back directly.
//!
//! **Errors.** A callee that may move into the lent storage a value this function cannot check — the elements
//! behind a slice or the targets of stored links, a value of its own or of a global that it let a link escape
//! into (an opened region), a value it finds behind stored links, anything an unknown callee reaches — is a compile
//! error: no check before the call covers such a value. So is a callee
//! that may return a link into the target of another link argument it moves values out of.
//!
//! *Soundness.* Invariant: outside of the `lock` blocks on `sync` storage `S`, no link points into heap storage `S`
//! owns. Links derived from a binding end with their block (`lock_links`). Heap storage becomes storage of `S`
//! only by the moves above; each moved value is checked to be unlinked at the move (or the program is rejected),
//! and a callee's own links into what it stores die when it returns, or are returned or stored where the link flow
//! of the caller sees them as links derived from the binding (lodged links, `lock_links`).

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::lifetime::regions::{self, RegionSummary};
use super::lifetime::{LinkFlow, Location, Point, Pts, Tgt, moved_from_variable};
use super::sorted_defs;
use super::summaries::{self, Summaries};
use super::types::TypeRel;
use crate::datastructures::instrumentation::{InstrInfo, SiteRole, category, sync_move_operation};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Origin, Place, Projection, RtKind, RtOp, RtOpKind, Rvalue, Statement,
    StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::MirOutput;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// One isolation check to insert into a body.
struct Check {
    /// before the statement or call at this location; for `after_call`, at the start of the block the call at
    /// this location continues in
    at: Location,
    after_call: bool,
    /// the value that moves into `sync` storage
    place: Place,
    origin: Origin,
    description: String,
    related: Vec<(Span, String)>,
}

/// The isolation checks of the moves into `sync` storage of all bodies, and the errors of the moves that cannot be
/// checked (see the module documentation).
pub(crate) struct Plan {
    checks: BTreeMap<DefId, Vec<Check>>,
    pub diags: Vec<Diag>,
}

/// Finds the moves into `sync` storage of `bodies`. `sums`: the call summaries of the bodies as they are.
pub(crate) fn plan(
    rel: &TypeRel,
    program: &Program,
    bodies: &HashMap<DefId, Body>,
    sums: &summaries::Shared,
) -> Plan {
    let mut plan = Plan { checks: BTreeMap::new(), diags: Vec::new() };
    // the region summaries say what a callee may move into the storage it is lent: computed for the first call
    // that lends locked storage
    let regional: OnceCell<Summaries> = OnceCell::new();
    let regions = || {
        regional.get_or_init(|| {
            let mut s = summaries::compute(rel, bodies);
            regions::analyze(rel, bodies, &mut s);
            s
        })
    };
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        if !may_move_into_sync(rel, body) {
            continue;
        }
        let flow = LinkFlow::new(rel, body, sums.get()).scoping_locks();
        let moves = Moves { rel, program, body, flow, regions: &regions };
        let (checks, diags) = moves.find();
        if !checks.is_empty() {
            plan.checks.insert(d, checks);
        }
        plan.diags.extend(diags);
    }
    plan
}

impl Plan {
    /// Inserts the checks into the bodies of `mir` and registers their sites: the ordinals follow those of the
    /// isolation checks of task starts of the same function, in the order of the moves.
    pub(crate) fn insert(self, mir: &mut MirOutput) {
        for (d, mut checks) in self.checks {
            let Some(body) = mir.bodies.get_mut(&d) else { continue };
            let taken = mir.instrs.iter().filter(|i| i.id.item == d && i.id.kind == RtKind::IsolationCheck).count();
            checks.sort_by_key(|c| (c.at, c.after_call));
            // inserted from the last one on, so that the locations of the others stay valid
            for (n, c) in checks.into_iter().enumerate().rev() {
                let id = InstrId { item: d, kind: RtKind::IsolationCheck, ordinal: (taken + n) as u32 };
                let op = RtOp { id, kind: RtOpKind::CheckIsolated { place: c.place }, test: None };
                let statement = Statement { kind: StatementKind::Rt(op), origin: c.origin };
                let (block, index) = match c.after_call {
                    true => (continuation(body, c.at.0), 0),
                    false => c.at,
                };
                body.blocks[block].statements.insert(index, statement);
                mir.instrs.push(InstrInfo {
                    id,
                    origin: c.origin,
                    description: c.description,
                    category: category(RtKind::IsolationCheck),
                    role: SiteRole::Operation,
                    related: c.related,
                    subjects: Vec::new(),
                });
            }
        }
        mir.instrs.sort_by_key(|i| i.id);
    }
}

/// The block the call that ends block `b` continues in.
fn continuation(body: &Body, b: usize) -> usize {
    match &body.blocks[b].terminator.kind {
        TerminatorKind::Call { target, .. } => target.0 as usize,
        _ => unreachable!("a check after a call is planned at a call"),
    }
}

/// Whether the body has `sync` storage a value could move into: a binding of a `lock` block, a `sync` local, a
/// `sync` global it writes, or a new `sync` object.
fn may_move_into_sync(rel: &TypeRel, body: &Body) -> bool {
    let sync_global = |p: &Place| p.global.is_some_and(|g| rel.tcx.typed.sync_statics.contains(&g));
    !body.sync_bindings.is_empty()
        || body.locals.iter().any(|l| l.sync)
        || body.blocks.iter().any(|bb| {
            let written = bb.statements.iter().any(|st| match &st.kind {
                StatementKind::Assign(dest, rv) => sync_global(dest) || matches!(rv, Rvalue::New(_)),
                _ => false,
            });
            written
                || matches!(&bb.terminator.kind, TerminatorKind::Call { destination, .. } if sync_global(destination))
        })
}

/// The `sync` storage a place lies in, for messages.
enum Shared {
    /// behind the binding of a `lock` block
    Locked(Local),
    /// a `sync` variable or global that is being initialized
    Variable(String),
    /// a new object behind a `*sync` owner
    Object,
}

/// The analysis of one body.
struct Moves<'c, R: Fn() -> &'c Summaries> {
    rel: &'c TypeRel<'c>,
    program: &'c Program,
    body: &'c Body,
    flow: LinkFlow<'c>,
    regions: &'c R,
}

impl<'c, R: Fn() -> &'c Summaries> Moves<'c, R> {
    fn find(&self) -> (Vec<Check>, Vec<Diag>) {
        let (mut checks, mut diags) = (Vec::new(), Vec::new());
        self.flow.before_each_at(&mut |s, at, point| match point {
            Point::Statement(st) => {
                if let StatementKind::Assign(dest, rv) = &st.kind
                    && let Some(shared) = self.shared(s, dest).or_else(|| self.new_object(dest, rv))
                {
                    for p in moved_operands(rv) {
                        checks.extend(self.check(s, at, false, p, &shared, st.origin));
                    }
                }
            }
            Point::Call(t) => {
                let TerminatorKind::Call { callee, args, destination, .. } = &t.kind else { return };
                if let Some(shared) = self.shared(s, destination) {
                    checks.extend(self.check(s, at, true, destination, &shared, t.origin));
                }
                match callee {
                    Callee::Intrinsic { kind, .. } => {
                        for (p, shared) in self.intrinsic_moves(s, *kind, args) {
                            checks.extend(self.check(s, at, false, &p, &shared, t.origin));
                        }
                    }
                    Callee::Fn(_) | Callee::Indirect(_) => match self.lent_moves(s, callee, args, destination) {
                        Ok(moved) => {
                            for (p, binding) in moved {
                                checks.extend(self.check(s, at, false, &p, &Shared::Locked(binding), t.origin));
                            }
                        }
                        Err(unchecked) => diags.push(self.unchecked_error(callee, t.origin.span, &unchecked)),
                    },
                    // a task is never given a link derived from a binding (`lock_links`)
                    Callee::Spawn(_) => {}
                }
            }
        });
        checks.dedup_by(|a, b| a.at == b.at && a.after_call == b.after_call && a.place == b.place);
        (checks, diags)
    }

    /// The bindings of `lock` blocks among the targets of links.
    fn bindings(&self, targets: &BTreeSet<Tgt>) -> BTreeSet<Local> {
        let binding = |t: &Tgt| match t {
            Tgt::Local(l) | Tgt::Owned(l) if self.body.sync_bindings.contains_key(l) => Some(*l),
            _ => None,
        };
        targets.iter().filter_map(binding).collect()
    }

    fn owns(&self, ty: Option<TyId>) -> bool {
        ty.is_none_or(|t| self.rel.has_owners(t))
    }

    fn place_owns(&self, p: &Place) -> bool {
        self.owns(self.rel.place_ty(&self.body.locals, p))
    }

    /// The `sync` storage the place `dest` lies in, if a value stored there may own heap storage: storage behind
    /// the binding of a `lock` block, or a `sync` variable or global written directly (its initialization: every
    /// other access goes through a binding).
    fn shared(&self, s: &Pts, dest: &Place) -> Option<Shared> {
        if !self.place_owns(dest) {
            return None;
        }
        if let Some(g) = dest.global {
            let sync = self.rel.tcx.typed.sync_statics.contains(&g);
            return sync.then(|| Shared::Variable(self.flow.desc(&Place { projection: Vec::new(), ..dest.clone() })));
        }
        if self.body.local(dest.local).sync && !dest.projection.contains(&Projection::Deref) {
            return Some(Shared::Variable(self.flow.desc(&Place::local(dest.local))));
        }
        self.bindings(&self.flow.link_root(s, dest)).into_iter().next().map(Shared::Locked)
    }

    /// `dest = new(v)` for an owner of a `sync` object.
    fn new_object(&self, dest: &Place, rv: &Rvalue) -> Option<Shared> {
        let ty = self.rel.place_ty(&self.body.locals, dest)?;
        let sync = match self.rel.kind(ty) {
            TyKind::Owner { target, .. } => matches!(self.rel.kind(*target), TyKind::Sync { .. }),
            _ => false,
        };
        (sync && matches!(rv, Rvalue::New(_))).then_some(Shared::Object)
    }

    /// The values the intrinsic moves into `sync` storage, with that storage.
    fn intrinsic_moves(&self, s: &Pts, kind: Intrinsic, args: &[Operand]) -> Vec<(Place, Shared)> {
        let place = |i: usize| args.get(i).and_then(Operand::place);
        let target = |i: usize| place(i).map(|p| p.clone().project(Projection::Deref));
        let moved = |i: usize| args.get(i).and_then(moved_place).cloned();
        let mut out = Vec::new();
        match kind {
            Intrinsic::Push => {
                if let (Some(shared), Some(v)) = (place(0).and_then(|b| self.shared(s, b)), moved(1)) {
                    out.push((v, shared));
                }
            }
            Intrinsic::Replace => {
                if let (Some(shared), Some(v)) = (target(0).and_then(|t| self.shared(s, &t)), moved(1)) {
                    out.push((v, shared));
                }
            }
            Intrinsic::Swap => {
                let (Some(a), Some(b)) = (target(0), target(1)) else { return out };
                match (self.shared(s, &a), self.shared(s, &b)) {
                    (Some(shared), None) => out.push((b, shared)),
                    (None, Some(shared)) => out.push((a, shared)),
                    // both sides are locked storage, or none is
                    _ => {}
                }
            }
            _ => {}
        }
        out
    }

    /// The values that the callee may move into locked storage it is lent for writing, with the binding of that
    /// storage: its by-value arguments, and the targets of its other mutable link arguments, in the class of the
    /// lent parameter. `Err` with a binding if the callee may move a value into its storage that no check before
    /// the call covers.
    fn lent_moves(
        &self,
        s: &Pts,
        callee: &Callee,
        args: &[Operand],
        result: &Place,
    ) -> Result<Vec<(Place, Local)>, Local> {
        let lent: Vec<Option<Local>> = args.iter().map(|a| self.lent(s, a)).collect();
        let behind: Vec<Behind> = args.iter().map(|a| self.lent_behind(s, a)).collect();
        let found = behind.iter().find_map(|b| b.binding);
        let Some(first) = lent.iter().flatten().next().copied().or(found) else { return Ok(Vec::new()) };
        // an unknown callee may move in anything
        let summary = match callee {
            Callee::Fn(f) => (self.regions)().region(*f),
            _ => None,
        };
        let Some(summary) = summary else { return Err(first) };
        // a link the callee returns may point into storage it moved: it is not known as a link into locked storage
        let returns_links = self.rel.place_ty(&self.body.locals, result).is_none_or(|t| self.rel.carries_links(t));
        let mut moved = Vec::new();
        for (i, binding) in lent.iter().enumerate().filter_map(|(i, b)| Some((i, (*b)?))) {
            for j in class_of(summary, i).ok_or(binding)? {
                // storage of the same `lock` blocks, and the result (a value moved out), need no check
                if let (Some(None), Some(a)) = (lent.get(j), args.get(j)) {
                    let creates_links = returns_links && summary.links.get(j).copied().unwrap_or(true);
                    moved.extend(self.source(a, creates_links).map_err(|()| binding)?.map(|p| (p, binding)));
                }
            }
        }
        // locked storage the callee reaches through the links stored in what parameter `i` gives access to
        for (i, binding) in behind.iter().enumerate().filter_map(|(i, b)| Some((i, b.binding?))) {
            // a value of an opened region, or one found behind stored links that lead elsewhere, has no place
            // to check
            let shuffled = summary.shuffles.contains(&i) && summary.shuffles.iter().any(|k| !behind[*k].only_locked);
            if summary.stray_opens.contains(&i) || shuffled {
                return Err(binding);
            }
            let result = summary.class.len() - 1;
            let strays = summary.strays.iter().filter(|(slot, there)| *there == i && *slot != result);
            for a in strays.filter_map(|(slot, _)| args.get(*slot).filter(|_| lent[*slot].is_none())) {
                moved.extend(self.source(a, returns_links).map_err(|()| binding)?.map(|p| (p, binding)));
            }
        }
        Ok(moved)
    }

    /// The locked storage a callee reaches for writing through the links stored in what the argument gives access
    /// to (a struct that holds a mutable link derived from a binding, or a link to such a struct).
    fn lent_behind(&self, s: &Pts, arg: &Operand) -> Behind {
        let carries = |p: &Place| self.rel.place_ty(&self.body.locals, p).is_none_or(|t| self.rel.carries_links(t));
        if !arg.place().is_some_and(carries) {
            return Behind { binding: None, only_locked: true };
        }
        let found = self.flow.found_through(s, arg);
        let bindings = self.bindings(&found);
        let only_locked = found.iter().all(|t| matches!(t, Tgt::Local(l) | Tgt::Owned(l) if bindings.contains(l)));
        Behind { binding: bindings.into_iter().next(), only_locked }
    }

    /// The place whose value a callee may move out of what the argument `a` gives it: the argument itself if it is
    /// passed by value, the target of a mutable link; `None` if the callee can move nothing that owns heap storage
    /// out of it. `Err` if what it can move has no place to check (the elements of a slice, the targets of the
    /// links a value carries), or if the callee may return a link into the target of the link (`creates_links`),
    /// which would not be known to point into the locked storage.
    fn source(&self, a: &Operand, creates_links: bool) -> Result<Option<Place>, ()> {
        let Some(p) = a.place() else { return Ok(None) };
        let Some(ty) = self.rel.place_ty(&self.body.locals, p) else { return Err(()) };
        match self.rel.kind(ty) {
            TyKind::Link { target, .. } | TyKind::Slice { elem: target, .. }
                if !self.rel.has_owners(*target) && !self.rel.carries_links(*target) =>
            {
                Ok(None)
            }
            // nothing is moved out through a read-only link
            TyKind::Link { mutable: false, target } if !self.rel.carries_links(*target) => Ok(None),
            TyKind::Link { mutable: true, target } if !self.rel.carries_links(*target) && !creates_links => {
                Ok(Some(p.clone().project(Projection::Deref)))
            }
            _ if self.rel.is_linkish(ty) || self.rel.carries_links(ty) => Err(()),
            _ if self.rel.has_owners(ty) && matches!(a, Operand::Move(_)) => Ok(Some(p.clone())),
            _ => Ok(None),
        }
    }

    /// The binding of the locked storage the argument lends for writing: the argument is (or carries) a mutable
    /// link derived from the binding of a `lock` block.
    fn lent(&self, s: &Pts, arg: &Operand) -> Option<Local> {
        let ty = self.rel.place_ty(&self.body.locals, arg.place()?)?;
        if !self.writes_through(ty) {
            return None;
        }
        self.bindings(&self.flow.operand_targets(s, arg)?).into_iter().next()
    }

    /// Whether a value of the type may give write access to the targets of its links: everything but a read-only
    /// link or slice (shared storage holds no links to other storage, so nothing behind one is writable).
    fn writes_through(&self, ty: TyId) -> bool {
        match self.rel.kind(ty) {
            TyKind::Link { mutable, .. } | TyKind::Slice { mutable, .. } => *mutable,
            TyKind::Optional(inner) => self.writes_through(*inner),
            _ => true,
        }
    }

    /// The check of the value at `place`, which moves into `shared` by the statement or call at `at`; none for a
    /// value that owns no heap storage or lies in the locked storage already.
    fn check(
        &self,
        s: &Pts,
        at: Location,
        after_call: bool,
        place: &Place,
        shared: &Shared,
        origin: Origin,
    ) -> Option<Check> {
        if !self.place_owns(place) {
            return None;
        }
        let from = self.flow.link_root(s, place);
        if !after_call && !from.is_empty() && self.bindings(&from).len() == from.len() {
            return None;
        }
        let value = self.value_name(place);
        let (into, related) = match shared {
            Shared::Locked(b) => {
                let name = self.binding_name(*b);
                let bound = format!("`{name}` is bound here: its block holds the lock of the `sync` storage");
                (format!("the `sync` storage locked as `{name}`"), vec![(self.body.local(*b).span, bound)])
            }
            Shared::Variable(name) => (format!("the `sync` variable `{name}`"), Vec::new()),
            Shared::Object => ("a new `sync` object".to_string(), Vec::new()),
        };
        // a temporary is named by where its value goes: the variable itself
        let value = match shared {
            Shared::Variable(name) if value == format!("`{name}`") => "a part of its first value".to_string(),
            _ => value,
        };
        let description = format!("isolation check: {}", sync_move_operation(&value, &into));
        Some(Check { at, after_call, place: place.clone(), origin, description, related })
    }

    fn binding_name(&self, binding: Local) -> String {
        self.body.local(binding).name.clone().unwrap_or_else(|| self.flow.desc(&Place::local(binding)))
    }

    /// The moved value for messages: the variable it is moved out of (also through a temporary), the variable a
    /// link argument points to, or where the value goes.
    fn value_name(&self, place: &Place) -> String {
        let tcx = &self.rel.tcx;
        let named = |l: Local| self.body.local(l).name.is_some();
        if place.global.is_some() || named(place.local) {
            return format!("`{}`", self.flow.desc(place));
        }
        if let Some(x) = place.whole_local().and_then(|l| moved_from_variable(self.body, l)) {
            return format!("`{}`", self.flow.desc(&Place::local(x)));
        }
        // the target of a link temporary: `t = &mut x; f(.., move t)`
        if place.projection == [Projection::Deref]
            && let Some(target) = self.linked_place(place.local)
            && (target.global.is_some() || named(target.local))
        {
            return format!("`{}`", self.flow.desc(target));
        }
        tcx.place_ref_in(self.body, place)
    }

    /// The place the link temporary `l` is created to, if it is assigned once.
    fn linked_place(&self, l: Local) -> Option<&Place> {
        let mut links = self.body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(dest, rv) if dest.whole_local() == Some(l) => Some(rv),
            _ => None,
        });
        match (links.next(), links.next()) {
            (Some(Rvalue::Link { place, .. }), None) => Some(place),
            _ => None,
        }
    }

    /// The error of a call that lends the storage locked as `binding` to a callee that may move into it a value no
    /// check covers.
    fn unchecked_error(&self, callee: &Callee, span: Span, binding: &Local) -> Diag {
        let name = self.binding_name(*binding);
        let f = match callee {
            Callee::Fn(f) => format!("`{}`", item_path(self.program, *f)),
            _ => "a function the compiler does not know".to_string(),
        };
        let msg = format!(
            "the `sync` storage locked as `{name}` cannot be lent to {f} for writing: it may move a value into the \
             storage that links from elsewhere still point into"
        );
        let module = def_module(self.program, self.body.owner);
        let bound = format!("`{name}` is bound here: its block holds the lock of the `sync` storage");
        Diag::error(module, span, msg)
            .local_label(span, "this call is given a mutable link into the locked storage")
            .local_label(self.body.local(*binding).span, bound)
            .note(
                "a value that moves into `sync` storage must be unlinked: a link into it that is used after the \
                 `lock` block would read the storage without its lock, while other threads write it. Values this \
                 function moves in are checked; here the callee may move in a value it reaches through another \
                 link, a global or a function pointer, which no check before the call covers",
            )
            .hint(format!(
                "move the value into the locked storage in this `lock` block (`{name}.field = value`), or pass it \
                 to the function by value"
            ))
    }
}

/// What a callee finds behind the links stored in what an argument gives access to.
struct Behind {
    /// the binding of locked storage it finds there
    binding: Option<Local>,
    /// it finds nothing but locked storage there
    only_locked: bool,
}

/// The slots in the class of slot `i` of a callee (the other slots it may move owning values to or from), or `None`
/// if the callee may move into the region of slot `i` a value from storage that is no slot: it opens the region, or
/// moves values through links found behind a parameter.
fn class_of(summary: &RegionSummary, i: usize) -> Option<Vec<usize>> {
    let class = *summary.class.get(i)?;
    let members: Vec<usize> = (0..summary.class.len()).filter(|j| summary.class[*j] == class).collect();
    let opened = members.iter().any(|j| summary.open[*j] || summary.stray_opens.contains(j));
    let strays = summary.strays.iter().any(|(slot, behind)| members.contains(slot) || members.contains(behind))
        || members.iter().any(|j| summary.shuffles.contains(j));
    (!opened && !strays).then(|| members.into_iter().filter(|j| *j != i).collect())
}

/// The place an operand moves a value out of.
fn moved_place(o: &Operand) -> Option<&Place> {
    match o {
        Operand::Move(p) => Some(p),
        _ => None,
    }
}

/// The places whose values the rvalue moves into its result.
fn moved_operands(rv: &Rvalue) -> Vec<&Place> {
    let carries = matches!(
        rv,
        Rvalue::Use(_)
            | Rvalue::Some(_)
            | Rvalue::Cast(..)
            | Rvalue::New(_)
            | Rvalue::Repeat(..)
            | Rvalue::Aggregate(..)
            | Rvalue::Failure(..)
    );
    rv.operands().into_iter().filter(|_| carries).filter_map(moved_place).collect()
}
