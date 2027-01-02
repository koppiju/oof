//! Lock regions: the storage a `lock` block holds for writing, as a region of the block (book: `hbc/lifetime.md`,
//! "Storage locked for writing").
//!
//! The region analysis ([`regions`](super::regions)) follows the heap storage owned by locals. Storage behind the
//! binding of a `lock` block on `sync` storage is foreign to it — a parameter of a handler called through a
//! pointer, a `sync` local (open from the start), a global —, so a `push`, an overwrite or a move there keeps its
//! check, whatever the block does. But while a thread holds the write lock of `sync` storage, that storage is
//! nothing but a local of the block: no other thread reaches it, and the thread itself reaches it only through
//! the binding. This module builds that body — the *owning* body of a function — and lets the region analysis
//! judge it:
//!
//! - every write binding `d` of a block that locks a whole `sync` variable or object gets a *lock value* `v`, a
//!   local of the locked type that stands for the locked storage; the binding links to it (`d = &mut v` instead of
//!   `d = &mut <locked place>`), and `v` dies where `d` dies;
//! - only storage that lives at least as long as the block gets one ([`Binding::lasting`]): a `sync` variable or
//!   global, or the object behind a `&mut sync` link in a body that cannot reach an owner of `sync` objects. The
//!   owning body has no holder of the real locked place, so destroying that place in the block (overwriting the
//!   owner of a locked object, clearing the array that holds it) would look unlinked there;
//! - bindings of one block that lock storage of the same type share their lock value, the read bindings of the
//!   block included: one block may lock the same storage through two links. A block is one acquisition (a later
//!   block on the same places is another one).
//!
//! The owning bodies are only analysed, never compiled. A check keeps its instrumentation id, so the verdict of
//! the region analysis on the owning body is a verdict on the check of the program. The region summary of the
//! function is that of its owning body — a value taken out of a block and returned is a region of its own for the
//! caller, not storage of unknown origin —, together with what the real body stores into the storage it locks
//! (`FnRegions::stored_into_locked`): the lock value is no region of the callers, the locked storage may be.
//!
//! # Soundness
//!
//! Call a link *into* `sync` storage `S` one that points into heap storage `S` owns (the elements of its growable
//! arrays, the objects of its owners, transitively); a link to the variable or object itself (`&mut sync T`) is
//! not one.
//!
//! *Lock invariant.* When a thread acquires the write lock of `S`, no link into `S` exists, in no thread.
//!
//! Given the invariant, the owning body runs the same steps on the same heap as the body, and its lock value
//! starts like a local that was just given a value nothing links into: the region invariant of `regions` holds
//! for the region of `v` at the binding (no link into its heap storage exists) and is preserved by every step,
//! as for any local. What the block reads from `S` holds no links (*Links stored in the storage*, below); a link read
//! there nevertheless would be one of unknown origin ([`LinkFlow::owning_locks`]). So the verdicts of the region
//! analysis on the owning body — on the checks inside the block, on the storage moved out of it, and on the
//! regions passed to callees (the parameter facts) — hold for the program. So does its summary: what leaves
//! the block was owned by the lock value, so every link into it is one of the block, labelled with the lock
//! value, and has ended when the function returns (1); the callers hold none.
//!
//! *Why the invariant holds.* A link into `S` comes into being in one of two ways.
//!
//! 1. *Through a binding.* `S` is reached only through the binding of a `lock` block on it, and no link derived
//!    from a binding outlives its block (`passes::hbc::lock_links`, a static rule). While one thread holds the
//!    write lock, no other thread is inside a block on `S`; and the thread itself cannot be inside another block
//!    on `S`: acquiring a lock the thread holds is a compile error or a panic (`concurrency`, the lock order). So
//!    when the write lock is acquired, every link of this kind has ended.
//! 2. *Before the storage belonged to `S`.* An owning value is stored into `S` while a link into what it owns
//!    exists (`l := &y[0]`, then `d.items = y`), or `S` is created from such a value (`sync g = Todos(y, 1)`, `new`
//!    of a `sync` object, the initializer of a `sync` global). Such a link is no link of a binding: nothing ends it
//!    with the block. An installation is *clean* if none exists: the value comes from tracked regions that no
//!    holder is labelled with. [`Unclean`] collects the root types of the heap storage that the other
//!    installations of the program may bring into `sync` storage — the *dirty* root types:
//!    - the lock value of a block is not tracked where the block ends, or a holder is labelled then with a region
//!      of its class that is no lock value of that block (a link created before its storage moved in, or a link
//!      of another block, e.g. an outer one, that ends later; only links labelled with a lock value of the
//!      ending block are links of its bindings, which end with it);
//!    - a `sync` local, a `sync` object or a `sync` global is initialized from regions that are not tracked or
//!      that a holder is labelled with;
//!    - a write binding that has no lock value (an inner lock, a locked type that owns `sync` objects or may store
//!      links): what is stored through it is not judged, so everything its storage may own is dirty.
//!
//!    A binding keeps its lock value only if no heap root type its storage may own is dirty. The owning bodies,
//!    the summaries, the parameter facts and the dirty types depend on each other; `regions::analyze` iterates
//!    (the summaries start over each time), and bindings only ever lose their lock values, so the iteration ends,
//!    with verdicts that assume the invariant only for storage none of whose heap roots can be the target of a
//!    link of kind (2). (By induction over the steps of an
//!    execution: up to a step, the invariant held at every acquisition, so the region invariants held, so every
//!    installation judged clean was one of storage without links; the links into `sync` storage of a type that is
//!    not dirty are therefore all of kind (1).)
//!
//! *Links stored in the storage.* The locked storage outlives the block, and so do the links that the block stores in it
//! (`lock links as mut v { v.push(&*z) }`, a `&sync` link in a global). In the owning body they would end with the
//! lock value, and the destruction of their target after the block would look unlinked. A binding gets a lock value
//! only if no link can be stored through it, which its type decides ([`TypeRel::may_store_links`]): neither the storage
//! nor what it owns has room for one. A type that is not known has.
//!
//! *Objects behind `sync` owners.* A link to a `sync` object that `S` owns (`&mut sync C` made from a `*mut sync C`
//! field) is a link into heap storage of `S` that tasks and other `sync` storage may hold at any time. A binding
//! whose storage may own `sync` objects therefore gets no lock value.
//!
//! *Shared lock values.* Two bindings of one block may lock the same storage (`lock *a as mut x, *b as mut y` with
//! `a` and `b` linking to the same variable: the runtime acquires the lock once). Storage of different types is
//! different storage: a block locks whole `sync` variables and objects, never parts. Bindings of different blocks
//! never hold the same storage at the same time (1).
//!
//! *Invariants of other passes this module relies on.* Whoever relaxes one of these rules must revisit lock regions:
//!
//! - **Lock-order checks stay where the storage is not known.** Argument (1) needs that a thread never acquires a
//!   lock it holds. For a lock reached through a link of unknown origin (`lock *a` with `a` a parameter, which may
//!   be `&G` while a block on `G` runs) only the runtime lock-order check (`D`) of the acquisition enforces this, and
//!   it is never removed there. Without it the inner block would link into storage whose pushes the outer block
//!   no longer checks (`tests/programs/lock_region_relock_through_link_panics.oof`).
//! - **Every value that moves into locked storage from a caller is checked or rejected.** The region summary of a
//!   function is that of its owning body, which does not see the locked storage as a region of the callers: a value
//!   moved *out* of locked storage into a parameter (`swap(&mut x.items, a)`, then `swap(&mut x.items, b)`) is
//!   fresh there, so the callers learn nothing about how `a` and `b` are related afterwards. This is sound only
//!   because `passes::hbc::sync_moves` puts an isolation check (`T`) on every value that moves into `sync` storage
//!   from outside the block — `a`'s value in the second swap — or rejects the call where it cannot: what moved in
//!   carried no link of the callers, so what moves out to them carries none either.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::datastructures::ir::mir::{
    Body, Local, LocalDecl, LockMode, Place, Projection, RtOpKind, Rvalue, Statement, StatementKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use super::link_flow::Location;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// The owning body of a function (see the module documentation).
pub(super) struct Owning {
    pub body: Body,
    /// the lock values of the body, with the type of the storage each stands for
    pub values: BTreeMap<Local, TyId>,
    /// the lock values of the body, with the acquisition of the block whose bindings share each
    blocks: BTreeMap<Local, Location>,
    /// per block, the statements of the body (by index) after which the end of a lock value was added
    added: Vec<Vec<usize>>,
}

impl Owning {
    /// The lock values of the body.
    pub(super) fn lock_values(&self) -> BTreeSet<Local> {
        self.values.keys().copied().collect()
    }

    /// Whether the lock values `a` and `b` belong to one block: their storage is released at the same time.
    pub(super) fn same_block(&self, a: Local, b: Local) -> bool {
        self.blocks.get(&a).is_some_and(|block| self.blocks.get(&b) == Some(block))
    }

    /// Where the statement (or terminator) at `at` of the body is in the owning body.
    pub(super) fn location(&self, (b, k): Location) -> Location {
        (b, k + self.added[b].iter().filter(|i| **i < k).count())
    }
}

/// The owning bodies of a program, and the write bindings that have no lock value.
pub(super) struct LockRegions {
    owning: HashMap<DefId, Owning>,
    /// the root types of the heap storage that write bindings without a lock value may own
    unjudged: TySet,
    /// a thread-local global may give access to owners of `sync` objects (see [`Binding::lasting`])
    tls_owners: bool,
    /// the dirty root types found so far (the union of every set given to [`Self::absorb`])
    dirty: TySet,
}

impl LockRegions {
    /// The owning bodies of all functions with write bindings whose storage may be a region.
    pub(super) fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> LockRegions {
        let typed = rel.tcx.typed;
        let mut tls: Vec<DefId> = typed.tls_statics.iter().copied().collect();
        tls.sort();
        let tls_owners = tls.into_iter().any(|g| reaches_sync_owners(rel, rel.tcx.static_ty(g)));
        let (owning, unjudged, dirty) = (HashMap::new(), TySet::default(), TySet::default());
        let mut out = LockRegions { owning, unjudged, tls_owners, dirty };
        for d in sorted_defs(bodies).into_iter().filter(|d| !bodies[d].sync_bindings.is_empty()) {
            out.build(rel, d, &bodies[&d], &TySet::default());
        }
        out
    }

    /// Whether no binding of the program has a lock value.
    pub(super) fn is_empty(&self) -> bool {
        self.owning.is_empty()
    }

    /// The owning body of `f`, if it has lock values.
    pub(super) fn of(&self, f: DefId) -> Option<&Owning> {
        self.owning.get(&f)
    }

    /// The functions with an owning body, in a fixed order.
    pub(super) fn functions(&self) -> Vec<DefId> {
        let mut out: Vec<DefId> = self.owning.keys().copied().collect();
        out.sort();
        out
    }

    /// The root types of the heap storage that write bindings without a lock value may own: dirty, whatever is
    /// stored through them.
    pub(super) fn unjudged(&self) -> &TySet {
        &self.unjudged
    }

    /// Adds the root types to the dirty ones; whether that made the set grow.
    pub(super) fn absorb(&mut self, dirty: &TySet) -> bool {
        let before = self.dirty.clone();
        self.dirty.extend(dirty);
        self.dirty != before
    }

    /// Whether every link into heap storage that a `sync` variable of type `ty` owns is a link of a binding, which
    /// ends with its block (kind 1 of the module documentation): its heap root types are neither dirty (as far as
    /// found so far) nor unjudged, and it owns no `sync` objects. Without owning bodies the dirty types were never
    /// computed, and nothing is clean.
    pub(super) fn clean_sync(&self, rel: &TypeRel, ty: TyId) -> bool {
        let roots = rel.heap_roots_of_value(ty);
        !self.is_empty()
            && !owns_sync_objects(rel, &roots)
            && !roots.intersects(&self.dirty)
            && !roots.intersects(&self.unjudged)
    }

    /// Takes the lock values away from the bindings whose storage may own heap storage of a `dirty` root type.
    /// Returns the functions whose owning body changed (or is gone).
    pub(super) fn restrict(&mut self, rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, dirty: &TySet) -> Vec<DefId> {
        let stained = |o: &Owning| o.values.values().any(|t| rel.heap_roots_of_value(*t).intersects(dirty));
        let mut changed: Vec<DefId> = self.owning.iter().filter(|(_, o)| stained(o)).map(|(d, _)| *d).collect();
        changed.sort();
        for d in &changed {
            self.owning.remove(d);
            self.build(rel, *d, &bodies[d], dirty);
        }
        changed
    }

    /// Builds the owning body of `f` from its `body`, with lock values for the write bindings whose storage lives
    /// as long as the block, stores no links and owns no heap storage of a `dirty` root type; the storage of the other
    /// write bindings is unjudged.
    fn build(&mut self, rel: &TypeRel, f: DefId, body: &Body, dirty: &TySet) {
        let mut plan = Plan::default();
        let mut locals = body.locals.clone();
        let owners = self.tls_owners || body.locals.iter().any(|l| reaches_sync_owners(rel, l.ty));
        let bindings = bindings(rel, body, owners);
        for binding in bindings.iter().filter(|b| b.mutable) {
            let roots = rel.heap_roots_of_value(binding.ty);
            let own_lock =
                !owns_sync_objects(rel, &roots) && !rel.may_store_links(binding.ty) && !roots.intersects(dirty);
            match binding.block {
                _ if roots.is_empty() => {}
                Some(block) if own_lock && binding.lasting => {
                    let value = *plan.shared.entry((block, binding.ty)).or_insert_with(|| {
                        let (ty, span) = (binding.ty, body.local(binding.local).span);
                        locals.push(LocalDecl { ty, mutable: true, sync: false, name: None, span, cond: None });
                        Local(locals.len() as u32 - 1)
                    });
                    plan.value_of.insert(binding.local, value);
                }
                _ => self.unjudged.extend(&roots),
            }
        }
        // a read binding of the same block may lock the same storage as a write binding of its type
        for binding in bindings.iter().filter(|b| !b.mutable && b.lasting) {
            if let Some(value) = binding.block.and_then(|block| plan.shared.get(&(block, binding.ty))) {
                plan.value_of.insert(binding.local, *value);
            }
        }
        if plan.value_of.is_empty() {
            return;
        }
        let mut owning = body.clone();
        owning.locals = locals;
        let mut added = Vec::new();
        for bb in &mut owning.blocks {
            let mut ends = Vec::new();
            let mut statements = Vec::with_capacity(bb.statements.len());
            for (k, st) in std::mem::take(&mut bb.statements).into_iter().enumerate() {
                let rewritten = plan.rewritten(body, st);
                if rewritten.len() > 1 {
                    ends.push(k);
                }
                statements.extend(rewritten);
            }
            bb.statements = statements;
            added.push(ends);
        }
        let values = plan.shared.iter().map(|((_, ty), v)| (*v, *ty)).collect();
        let blocks = plan.shared.iter().map(|((block, _), v)| (*v, *block)).collect();
        self.owning.insert(f, Owning { body: owning, values, blocks, added });
    }
}

/// Whether a value with the heap `roots` may own `sync` objects (or storage of unknown type).
fn owns_sync_objects(rel: &TypeRel, roots: &TySet) -> bool {
    roots.all || roots.set.iter().any(|r| matches!(rel.kind(*r), TyKind::Sync { .. }))
}

/// A binding of a `lock` block on `sync` storage.
struct Binding {
    local: Local,
    /// the type of the storage it locks
    ty: TyId,
    mutable: bool,
    /// the acquisition of its block, if the block acquires the lock of a whole `sync` variable or object for it;
    /// the others are bindings of inner locks, or of blocks whose locks are not known to be taken here
    block: Option<Location>,
    /// The locked storage lives at least as long as the block: it is a `sync` variable or global, or the `sync`
    /// object behind a link (`lock *db`, `db` a `&mut sync T`) in a body none of whose locals (nor a thread-local
    /// global) gives access to an owner of `sync` objects, so neither the body nor its callees can destroy the
    /// object while the block runs (a `sync` global that owns it is locked only through a binding whose storage
    /// owns `sync` objects: it gets no lock value). An object reached through an owner (`*p`, `*v[0]`, `*h.p`)
    /// does not: the block may destroy it through the owner, and a lock value would stand for storage that is
    /// gone while the links of the binding still point into it.
    lasting: bool,
}

/// Whether a value of type `t` may own `sync` objects or carry links to storage that does, transitively (an
/// owner of a `sync` object might be overwritten or destroyed through it). Types of unknown contents may.
fn reaches_sync_owners(rel: &TypeRel, t: TyId) -> bool {
    let mut seen = BTreeSet::new();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if owns_sync_objects(rel, &rel.heap_roots_of_value(t)) {
            return true;
        }
        match rel.carried_link_targets(t) {
            Some(targets) => todo.extend(targets),
            None => return true,
        }
    }
    false
}

/// Whether the storage a `lock` block locks at `place` lives at least as long as the block ([`Binding::lasting`]);
/// `owners`: the body may reach owners of `sync` objects.
fn lasting(rel: &TypeRel, body: &Body, place: &Place, owners: bool) -> bool {
    match place.projection.as_slice() {
        [] => place.global.is_some() || body.local(place.local).sync,
        [Projection::Deref] if place.global.is_none() => {
            matches!(rel.kind(body.local(place.local).ty), TyKind::Link { .. }) && !owners
        }
        _ => false,
    }
}

/// The bindings of the `lock` blocks of a body on `sync` storage. A block is identified by its acquisition: its
/// bindings are bound right after it, before any other lock is acquired or released. `owners`: the body may reach
/// owners of `sync` objects.
fn bindings(rel: &TypeRel, body: &Body, owners: bool) -> Vec<Binding> {
    let mut out = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        let mut acquired: Option<(Location, &Vec<(Place, LockMode)>)> = None;
        for (k, st) in bb.statements.iter().enumerate() {
            match &st.kind {
                StatementKind::Rt(op) => match &op.kind {
                    RtOpKind::AcquireLocks { targets } => acquired = Some(((b, k), targets)),
                    RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => acquired = None,
                    _ => {}
                },
                StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => acquired = None,
                StatementKind::Assign(dest, Rvalue::Link { place, .. }) => {
                    let Some(local) = dest.whole_local().filter(|l| body.sync_bindings.get(l) == Some(place)) else {
                        continue;
                    };
                    let TyKind::Link { mutable, target } = rel.kind(body.local(local).ty) else { continue };
                    let mode = if *mutable { LockMode::Write } else { LockMode::Read };
                    let block = acquired.filter(|(_, ts)| ts.contains(&(place.clone(), mode))).map(|(at, _)| at);
                    let lasting = lasting(rel, body, place, owners);
                    out.push(Binding { local, ty: *target, mutable: *mutable, block, lasting });
                }
                _ => {}
            }
        }
    }
    out
}

/// Which binding gets which lock value.
#[derive(Default)]
struct Plan {
    value_of: BTreeMap<Local, Local>,
    /// per block and locked type, the lock value its bindings share
    shared: BTreeMap<(Location, TyId), Local>,
}

impl Plan {
    /// The statement `st` in the owning body: a binding links to its lock value, and the lock value dies with
    /// its binding.
    fn rewritten(&self, body: &Body, mut st: Statement) -> Vec<Statement> {
        let value = |l: &Local| self.value_of.get(l).copied();
        match &mut st.kind {
            StatementKind::Assign(dest, Rvalue::Link { place, .. }) => {
                if let Some(binding) = dest.whole_local()
                    && let Some(v) = value(&binding)
                    && body.sync_bindings.get(&binding) == Some(place)
                {
                    *place = Place::local(v);
                }
                vec![st]
            }
            StatementKind::StorageDead(l) => match value(l) {
                Some(v) => {
                    let dead = Statement { kind: StatementKind::StorageDead(v), origin: st.origin };
                    vec![st, dead]
                }
                None => vec![st],
            },
            _ => vec![st],
        }
    }
}
