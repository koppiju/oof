//! Pay-as-you-go locks: what a `lock` block on shared-mutable storage costs is decided per block and per target.
//!
//! - **Erased.** A target is *contended* if another block that may overlap with this one ([`alive`]) locks storage
//!   that may be the same, and one of the two locks it exclusively. A target that is not contended is removed
//!   from the acquisition and from its releases: no other thread can be inside a conflicting block, so the
//!   acquisition would never wait and nothing would ever wait for it. Accesses in blocks that never overlap are
//!   ordered by the start and the join of the contexts in between. A block without remaining targets is *proven*.
//!   A frame whose inner blocks have to compare the places they lock stays ([`compares_places`]).
//! - **Atomic.** A shared-mutable global of one machine word whose contended blocks all consist of one access —
//!   a read block that only computes on locals, or a write block with a single assignment to the variable — needs
//!   no lock: a read block works on a copy loaded at its start, a write block becomes a compare-and-swap loop
//!   around its assignment ([`shape`]). Such a block never waits. On by default (D186);
//!   `--no-atomic-locks` keeps the locks.
//! - **Kept.** Everything else acquires the reader-writer lock as before.
//!
//! The statements of a `lock` block stay in the body (with fewer or no targets): they are the points where the
//! other analyses forget what they know about shared-mutable storage, and the deadlock rule (D45) is decided on
//! the blocks as written, before this pass.
//!
//! Nothing but the locks themselves reads the lock state: access checks and view registrations on shared-mutable
//! storage look only at the views held on it (the compiler enforces the lock discipline statically, D-2026-12-21g).
//! If a deadlock check remains in the program, erased blocks still count as held locks
//! (`LockLowering::count_erased`), and erased targets keep their place in the lock order (`LockLowering::erased`):
//! the check must fail exactly where it failed before.
//!
//! *Soundness.* Mechanised for the erasure in `oof-cc-research` (lock erasure: the program without the erased
//! acquisitions has the same steps in every reachable state as the program with them).

use std::collections::{BTreeMap, BTreeSet};

use super::super::access::place_roots;
use super::super::types::{TySet, TypeRel};
use super::alive::{self, Aliveness, LockSite};
use crate::datastructures::instrumentation::{
    InstrInfo, LockBlock, LockCost, LockSummary, Reason, ReasonKind, Verdict,
};
use crate::datastructures::ir::mir::{
    AtomicLock, Body, InstrId, Local, LockMode, Operand, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path, short_location};

/// The storage a lock target names.
enum Root {
    /// a shared-mutable global, locked by name
    Global(DefId),
    /// storage reached through a local or a link
    Other,
}

/// A lock target with what is known about its storage.
struct Target {
    root: Root,
    /// the types the storage root may have (the lock of a root is found through its type)
    types: TySet,
    exclusive: bool,
    /// `total`, `*counter`: for the report
    name: String,
}

impl Target {
    fn may_alias(&self, other: &Target) -> bool {
        match (&self.root, &other.root) {
            (Root::Global(a), Root::Global(b)) => a == b,
            _ => self.types.intersects(&other.types),
        }
    }
}

/// What the pass decides for one target.
#[derive(Debug, Clone, PartialEq)]
enum Lowering {
    Erased,
    Atomic,
    /// the lock stays, for these reasons
    Kept(Vec<Reason>),
}

/// What the lowering of the `lock` blocks may do.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Options {
    /// a deadlock check remains in the program: erased blocks still count as held locks
    pub count_erased: bool,
    /// contended blocks that are one access to a one-word global become atomic accesses (D186; off with
    /// `--no-atomic-locks`)
    pub atomic: bool,
}

/// The lowering of the `lock` blocks of a program.
#[derive(Debug, Default)]
pub(crate) struct Lowered {
    /// the verdicts of the acquisitions: proven if the block acquires no lock (it never waits)
    pub verdicts: FxHashMap<InstrId, Verdict>,
    pub summary: LockSummary,
    pub blocks: Vec<LockBlock>,
}

/// Decides the lowering of every `lock` block and rewrites the acquisitions and releases of `bodies` accordingly.
pub(crate) fn lower(
    rel: &TypeRel,
    program: &Program,
    bodies: &mut FxHashMap<DefId, Body>,
    instrs: &[InstrInfo],
    options: Options,
) -> Lowered {
    let alive = alive::analyze(rel, bodies);
    let targets: FxHashMap<InstrId, Vec<Target>> =
        alive.sites.iter().map(|s| (s.id, site_targets(rel, &bodies[&s.id.item], s))).collect();
    let locate = |id: InstrId| {
        let span = instrs.iter().find(|i| i.id == id).map(|i| i.origin.span.lo).unwrap_or(0);
        let (file, line, col) = short_location(program, def_module(program, id.item), span);
        format!("{file}:{line}:{col} (in `{}`)", item_path(program, id.item))
    };
    // 1. contention
    let mut plan: BTreeMap<InstrId, Vec<Lowering>> = BTreeMap::new();
    for site in &alive.sites {
        let compares = compares_places(&bodies[&site.id.item], site.id);
        let lowered = targets[&site.id]
            .iter()
            .zip(&site.targets)
            .map(|(t, (_, mode))| match contenders(&alive, &targets, site.id, t).as_slice() {
                [] if compares && *mode == LockMode::Frame => Lowering::Kept(vec![places_reason(t)]),
                [] => Lowering::Erased,
                others => Lowering::Kept(contention_reasons(t, site.id, others, &alive, &locate)),
            })
            .collect();
        plan.insert(site.id, lowered);
    }
    // 2. atomic globals
    let atomic = match options.atomic {
        true => atomic_globals(rel, bodies, &alive, &targets, &plan),
        false => FxHashMap::default(),
    };
    for site in &alive.sites {
        if let [Target { root: Root::Global(g), .. }] = targets[&site.id].as_slice()
            && let Some(blocks) = atomic.get(g)
            && let Some(lock) = blocks.get(&site.id)
        {
            plan.insert(site.id, vec![Lowering::Atomic]);
            let body = bodies.get_mut(&site.id.item).expect("body");
            body.locks.atomic.insert(lock.0, lock.1.clone());
        }
    }
    // 3. rewrite, verdicts
    let summary = LockSummary { blocks: alive.sites.len(), ..LockSummary::default() };
    let mut out = Lowered { summary, ..Lowered::default() };
    for site in &alive.sites {
        let lowered = &plan[&site.id];
        let cost = |l: &Lowering| match l {
            Lowering::Erased => LockCost::None,
            Lowering::Atomic => LockCost::Atomic,
            Lowering::Kept(_) => LockCost::Lock,
        };
        let names = targets[&site.id].iter().map(|t| t.name.clone());
        out.blocks.push(LockBlock { id: site.id, targets: names.zip(lowered.iter().map(cost)).collect() });
        let body = bodies.get_mut(&site.id.item).expect("body");
        body.locks.count_erased = options.count_erased;
        let kept: Vec<(Place, LockMode)> = site
            .targets
            .iter()
            .zip(lowered)
            .filter(|(_, l)| matches!(l, Lowering::Kept(_)))
            .map(|(t, _)| t.clone())
            .collect();
        if options.count_erased && kept.len() < site.targets.len() {
            let erased = site.targets.iter().zip(lowered).filter(|(_, l)| !matches!(l, Lowering::Kept(_)));
            body.locks.erased.insert(site.id, erased.map(|((p, _), _)| p.clone()).collect());
        }
        out.summary.targets += site.targets.len();
        out.summary.kept_targets += kept.len();
        rewrite(body, site, &kept);
        // the inner locks of an erased frame are erased with it: no other block on the root can run meanwhile
        let frame_erased = site.targets.iter().any(|(_, m)| *m == LockMode::Frame)
            && !kept.iter().any(|(_, m)| *m == LockMode::Frame);
        for id in inner_ops(body, site.id, frame_erased) {
            let reason = || Reason::new(ReasonKind::Threads, "another thread may hold an inner lock on the place");
            out.verdicts.insert(id, if frame_erased { Verdict::Proven } else { Verdict::Residual(vec![reason()]) });
        }
        let verdict = if lowered.iter().all(|l| *l == Lowering::Erased) {
            out.summary.erased += 1;
            Verdict::Proven
        } else if lowered == &[Lowering::Atomic] {
            out.summary.atomic += 1;
            Verdict::Proven
        } else {
            out.summary.kept += 1;
            let reasons = lowered.iter().flat_map(|l| match l {
                Lowering::Kept(r) => r.clone(),
                _ => Vec::new(),
            });
            Verdict::Residual(reasons.collect())
        };
        out.verdicts.insert(site.id, verdict);
    }
    out
}

/// The targets of a lock block with their storage.
fn site_targets(rel: &TypeRel, body: &Body, site: &LockSite) -> Vec<Target> {
    site.targets
        .iter()
        .map(|(p, mode)| {
            let mut types = place_roots(rel, body, p);
            let ty = match p.global {
                Some(g) if p.projection.is_empty() => Some(rel.tcx.static_ty(g)),
                _ => rel.place_ty(&body.locals, p),
            };
            if let Some(t) = ty {
                types.extend(&TySet::one(t));
                if let TyKind::Sync { inner, .. } = rel.kind(t) {
                    types.extend(&TySet::one(*inner));
                }
            }
            let root = match p.global {
                Some(g) if p.projection.is_empty() => Root::Global(g),
                _ => Root::Other,
            };
            let name = format!("`{}`", rel.tcx.place_desc(&body.locals, body.as_locked(p)));
            Target { root, types, exclusive: mode.writes(), name }
        })
        .collect()
}

/// The blocks that contend with the target `t` of the block `site`: they may overlap with it and lock storage that
/// may be the same, in a conflicting mode.
fn contenders(alive: &Aliveness, targets: &FxHashMap<InstrId, Vec<Target>>, site: InstrId, t: &Target) -> Vec<InstrId> {
    let mut out: Vec<InstrId> = alive
        .sites
        .iter()
        .map(|s| s.id)
        .filter(|other| alive.may_overlap(site, *other))
        .filter(|other| targets[other].iter().any(|u| (t.exclusive || u.exclusive) && t.may_alias(u)))
        .collect();
    out.sort();
    out
}

/// Why the lock of `t` in the block `site` stays: the blocks it contends with.
fn contention_reasons(
    t: &Target,
    site: InstrId,
    others: &[InstrId],
    alive: &Aliveness,
    locate: &dyn Fn(InstrId) -> String,
) -> Vec<Reason> {
    let mut reasons = Vec::new();
    if others.contains(&site) {
        let why = format!("several tasks may run this block on {} at the same time", t.name);
        reasons.push(Reason::new(ReasonKind::Threads, why));
    }
    let other: Vec<&InstrId> = others.iter().filter(|o| **o != site).collect();
    if let Some(first) = other.first() {
        let more = match other.len() - 1 {
            0 => String::new(),
            n => format!(" (and {n} more)"),
        };
        let unbounded = if alive.unbounded > 0 { "; a task whose future leaves its function may run at any time" } else { "" };
        let why = format!(
            "another thread may be in the `lock` block at {}{more} while this block locks {}{unbounded}",
            locate(**first),
            t.name
        );
        reasons.push(Reason::new(ReasonKind::Threads, why));
    }
    reasons
}

/// Whether an inner `lock` block in the frame lock `frame` locks places together that may be the same one, as in
/// `lock v[i] as mut a, v[j] as mut b`. Its acquisition also tests that they are different, without which two bindings would
/// lead to the same place, so the frame and its inner locks stay even if no other task uses the storage.
fn compares_places(body: &Body, frame: InstrId) -> bool {
    body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| match &st.kind {
        StatementKind::Rt(op) => match &op.kind {
            RtOpKind::InnerLock { frame: f, targets, .. } if *f == frame => {
                let mut pairs = targets.iter().enumerate().flat_map(|(i, a)| targets[..i].iter().map(move |b| (a, b)));
                pairs.any(|(a, b)| !are_apart(&a.place, &b.place))
            }
            _ => false,
        },
        _ => false,
    })
}

/// Whether the places `a` and `b` lie in different fields, or in elements with different constant indices, of one value, and
/// not behind something these hold: two links may lead to the same place.
fn are_apart(a: &Place, b: &Place) -> bool {
    let shared = a.projection.iter().zip(&b.projection).take_while(|(x, y)| x == y).count();
    let parting = a.projection.get(shared).zip(b.projection.get(shared));
    let leaves = |p: &Place| p.projection[shared..].contains(&Projection::Deref);
    let differ = matches!(
        parting,
        Some((Projection::Field(_), Projection::Field(_)) | (Projection::ConstIndex(_), Projection::ConstIndex(_)))
    );
    differ && !leaves(a) && !leaves(b) && a.local == b.local && a.global == b.global
}

/// Why the frame lock of `t` stays although no other task locks its storage ([`compares_places`]).
fn places_reason(t: &Target) -> Reason {
    let why = format!("a block inside of it locks several parts of {} together, which must be different places", t.name);
    Reason::new(ReasonKind::Threads, why)
}

/// The ids of the inner locks and marks (D142) nested in the frame lock `frame`; with `erase`, they and their
/// releases are removed from the body.
fn inner_ops(body: &mut Body, frame: InstrId, erase: bool) -> Vec<InstrId> {
    let mut out = Vec::new();
    for st in body.blocks.iter_mut().flat_map(|bb| &mut bb.statements) {
        let nested = match &st.kind {
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::InnerMark { frame: f, .. } | RtOpKind::InnerLock { frame: f, .. } if *f == frame => {
                    out.push(op.id);
                    true
                }
                _ => false,
            },
            StatementKind::ReleaseInner { frame: f, .. } => *f == frame,
            _ => false,
        };
        if nested && erase {
            st.kind = StatementKind::Nop;
        }
    }
    out
}

/// Removes the targets of the block `site` that are not in `kept` from its acquisition and its releases.
fn rewrite(body: &mut Body, site: &LockSite, kept: &[(Place, LockMode)]) {
    let (b, k) = site.at;
    if let StatementKind::Rt(op) = &mut body.blocks[b].statements[k].kind
        && let RtOpKind::AcquireLocks { targets } = &mut op.kind
    {
        *targets = kept.to_vec();
    }
    for (b, k) in &site.releases {
        if let StatementKind::ReleaseLocks { targets } = &mut body.blocks[*b].statements[*k].kind {
            *targets = kept.to_vec();
        }
    }
}

/// The lock blocks of one global that become atomic accesses: per block, the link binding and its lowering.
type AtomicBlocks = FxHashMap<InstrId, (Local, AtomicLock)>;

/// The shared-mutable globals that need no lock (see the module documentation), with their contended blocks.
fn atomic_globals(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    alive: &Aliveness,
    targets: &FxHashMap<InstrId, Vec<Target>>,
    plan: &BTreeMap<InstrId, Vec<Lowering>>,
) -> FxHashMap<DefId, AtomicBlocks> {
    // the globals with a contended target
    let mut candidates: BTreeSet<DefId> = BTreeSet::new();
    for site in &alive.sites {
        for (t, l) in targets[&site.id].iter().zip(&plan[&site.id]) {
            if let (Root::Global(g), Lowering::Kept(r)) = (&t.root, l)
                && r.iter().all(|r| r.kind == ReasonKind::Threads)
                && matches!(rel.kind(rel.tcx.static_ty(*g)), TyKind::Int(_) | TyKind::Bool)
            {
                candidates.insert(*g);
            }
        }
    }
    let mut out = FxHashMap::default();
    'globals: for g in candidates {
        let mut blocks = AtomicBlocks::default();
        for site in &alive.sites {
            let ts = &targets[&site.id];
            let named = |t: &Target| matches!(t.root, Root::Global(d) if d == g);
            let ty = TySet::one(rel.tcx.static_ty(g));
            // the lock may be taken through a link: it must exist
            if ts.iter().any(|t| !matches!(t.root, Root::Global(_)) && t.types.intersects(&ty)) {
                continue 'globals;
            }
            let Some(i) = ts.iter().position(named) else { continue };
            if plan[&site.id][i] == Lowering::Erased {
                continue;
            }
            let body = &bodies[&site.id.item];
            match (ts.len(), shape::atomic_block(body, site, g)) {
                (1, Some(lock)) => {
                    blocks.insert(site.id, lock);
                }
                _ => continue 'globals,
            }
        }
        out.insert(g, blocks);
    }
    out
}

/// Whether a deadlock check remains among the verdicts: then erased blocks are still counted as held locks.
pub(crate) fn deadlock_check_remains(verdicts: &FxHashMap<InstrId, Verdict>) -> bool {
    verdicts.iter().any(|(id, v)| id.kind == RtKind::DeadlockCheck && matches!(v, Verdict::Residual(_)))
}

/// The shape of a `lock` block that is one atomic access.
mod shape {
    use super::*;

    /// The link binding of the block `site` on the global `g` and its atomic lowering, if the block has the shape:
    /// it lies in one basic block, binds one link to the global (and counts it) and otherwise only computes on locals of its
    /// function — reading the global through the link (after a write, what the block wrote), and, in a write
    /// block, assigning to it exactly once. In a write block, the reads of the global before that assignment open
    /// its *update* ([`Update`]): the statements from the first such read up to the assignment run together in the
    /// compare-and-swap loop, `v = (v + t) % 1000` as well as `v = v + t`.
    pub(super) fn atomic_block(body: &Body, site: &LockSite, g: DefId) -> Option<(Local, AtomicLock)> {
        let (b, first) = site.at;
        let &[(rb, last)] = site.releases.as_slice() else { return None };
        if rb != b {
            return None;
        }
        let exclusive = site.targets[0].1 == LockMode::Write;
        let mut binding: Option<Local> = None;
        let mut writes = 0;
        let mut update: Option<Update> = None;
        for st in &body.blocks[b].statements[first + 1..last] {
            match &st.kind {
                StatementKind::StorageLive(_) | StatementKind::Nop => {}
                // inside the update, only computations: everything else would be repeated by the loop
                _ if update.is_some() && !matches!(st.kind, StatementKind::Assign(..)) => return None,
                StatementKind::StorageDead(_) => {}
                // the end of the binding's link (its lifetime check, if any, concerns the binding itself)
                StatementKind::DestroyGroup { places, .. }
                    if binding.is_some() && places.iter().all(|p| p.whole_local() == binding) => {}
                // the count of the binding's link (bookkeeping on the header of the global)
                StatementKind::Rt(op)
                    if matches!(&op.kind, RtOpKind::Retain { link } | RtOpKind::Release { link }
                        if binding.is_some() && link.whole_local() == binding) => {}
                StatementKind::Assign(dest, Rvalue::Link { place, .. })
                    if binding.is_none() && place.global == Some(g) && place.projection.is_empty() =>
                {
                    binding = Some(dest.whole_local()?);
                }
                StatementKind::Assign(dest, rv) => {
                    let link = binding?;
                    let cell = Place { local: link, projection: vec![Projection::Deref], global: None };
                    if !computes(rv, &cell) {
                        return None;
                    }
                    let reads_cell = rv.operands().iter().any(|o| o.place() == Some(&cell));
                    if exclusive && writes == 0 && reads_cell && update.is_none() {
                        update = Some(Update::default());
                    }
                    if *dest == cell {
                        writes += 1;
                        if !exclusive || writes > 1 {
                            return None;
                        }
                        update = None;
                    } else if !local_place(dest, link) {
                        return None;
                    } else if let Some(update) = &mut update {
                        update.assign(dest, rv)?;
                    }
                }
                _ => return None,
            }
        }
        let link = binding?;
        (!exclusive || writes == 1).then_some((link, AtomicLock { global: g, write: exclusive }))
    }

    /// The statements of an update so far: they are repeated until the compare-and-swap succeeds, so each must
    /// compute the same values in every round. That holds if every local they assign is assigned once, as a whole,
    /// and not read by the update before.
    #[derive(Default)]
    struct Update {
        read: BTreeSet<Local>,
        written: BTreeSet<Local>,
    }

    impl Update {
        /// Records the assignment of `rv` to `dest` (a place in a local); `None` if it breaks the rule.
        fn assign(&mut self, dest: &Place, rv: &Rvalue) -> Option<()> {
            for p in rv.operands().into_iter().filter_map(Operand::place) {
                self.read.extend(p.global.is_none().then_some(p.local));
                self.read.extend(p.projection.iter().filter_map(|j| match j {
                    Projection::Index(l) => Some(*l),
                    _ => None,
                }));
            }
            let l = dest.whole_local()?;
            (!self.read.contains(&l) && self.written.insert(l)).then_some(())
        }
    }

    /// Whether the rvalue only computes on constants, places in locals and the locked cell.
    fn computes(rv: &Rvalue, cell: &Place) -> bool {
        let simple = matches!(
            rv,
            Rvalue::Use(_) | Rvalue::Unary(..) | Rvalue::Binary(..) | Rvalue::UncheckedBinary(..) | Rvalue::Cast(..)
        );
        let link = cell.local;
        simple
            && rv.operands().into_iter().all(|o| match o {
                Operand::Const(_) => true,
                Operand::Copy(p) | Operand::Move(p) => p == cell || local_place(p, link),
            })
    }

    /// Whether the place lies in the frame storage of a local other than the link binding `link`. (An element of a
    /// slice or growable array is named without a dereference too, but with a bounds check before it, which ends the
    /// shape.)
    fn local_place(p: &Place, link: Local) -> bool {
        p.global.is_none() && !p.has_explicit_deref() && !p.uses_local(link)
    }
}
