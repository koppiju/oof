//! `lock` blocks on shared-mutable storage (book: `concurrency.md`, "Locks"): the reader-writer locks of the roots,
//! the keys of the locks a task holds (the lock order, D142), and the deadlock checks `D` and the distinct-locks
//! check `A` of the runtime.
//!
//! The locks are those of the runtime, in the same encoding (`views.rs`); a task that finds a lock taken waits
//! until all locks of its block are free and then takes them together. The inner locks of places inside a root
//! (D142) are checked within their block (its targets must not overlap) but kept nowhere: a task keeps its turn
//! inside a `lock` block (`scheduler.rs`), so no other block runs between the inner locks of one; only whether the
//! block writes through them is kept, which the access checks read.

use super::Machine;
use super::scheduler::{LockKey, Wait};
use crate::datastructures::ir::mir::{InnerMode, InnerTarget, InstrId, LockMode, Place};
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::Addr;
use crate::interpreter::views;

/// The level of shared-mutable storage that is no global named in the lock order (`OOFRT_LEVEL_UNNAMED`).
const LEVEL_UNNAMED: u32 = u32::MAX;

/// The number of `lock` blocks a task can be inside of at the same time (`OOFRT_MAX_HELD`).
const MAX_HELD: usize = 64;

impl<'a> Machine<'a> {
    /// `AcquireLocks` (the runtime operation `id`): enters a `lock` block, taking the locks of its targets. Returns
    /// whether it did; `false`: the task waits for a lock and acquires again on its next turn.
    pub(crate) fn acquire_locks(&mut self, id: InstrId, targets: &[(Place, LockMode)]) -> Run<bool> {
        let body = self.frame().body;
        let erased = body.locks.erased.get(&id).cloned().unwrap_or_default();
        if targets.is_empty() {
            if body.locks.count_erased {
                self.hold()?;
            }
        } else {
            let locks = self.lock_targets(targets)?;
            let roots: Vec<(Addr, LockMode)> = locks.iter().map(|(k, m)| (Addr(k.root), *m)).collect();
            if !self.wait_for(Wait::Locks(roots))? {
                return Ok(false);
            }
            let thread = self.task().thread;
            for (key, mode) in &locks {
                let meta = self.roots.meta(Addr(key.root));
                let held = views::thread_views(meta.views);
                meta.views = views::views(views::lock_views(meta.views), views::lock_taken(held, *mode, thread));
            }
            let top = locks.last().map(|(k, _)| *k).expect("a target");
            self.push_held(top)?;
        }
        for p in &erased {
            let key = self.lock_key(p)?;
            self.hold_key(key);
        }
        self.task_mut().blocks += 1;
        Ok(true)
    }

    /// `ReleaseLocks`: leaves a `lock` block, releasing the locks of its targets.
    pub(crate) fn release_locks(&mut self, targets: &[(Place, LockMode)]) -> Run<()> {
        if targets.is_empty() {
            if self.frame().body.locks.count_erased {
                self.unhold();
            }
        } else {
            for (key, mode) in self.lock_targets(targets)?.into_iter().rev() {
                let meta = self.roots.meta(Addr(key.root));
                let held = views::thread_views(meta.views);
                meta.views = views::views(views::lock_views(meta.views), views::lock_left(held, mode));
            }
            self.unhold();
        }
        let task = self.task_mut();
        task.blocks = task.blocks.saturating_sub(1);
        Ok(())
    }

    /// The distinct roots of the targets in the lock order, each with its strongest mode and its key
    /// (`oofrt_lock_order`).
    fn lock_targets(&mut self, targets: &[(Place, LockMode)]) -> Run<Vec<(LockKey, LockMode)>> {
        let mut out: Vec<(LockKey, LockMode)> = Vec::new();
        for (p, mode) in targets {
            let key = self.lock_key(p)?;
            if key.root == 0 {
                continue;
            }
            match out.iter_mut().find(|(k, _)| k.root == key.root) {
                Some((_, m)) => *m = strongest(*m, *mode),
                None => out.push((key, *mode)),
            }
        }
        out.sort_by_key(|(k, _)| *k);
        Ok(out)
    }

    /// Whether the lock of the root `root` can be taken in the mode `mode` now.
    pub(crate) fn lock_free_for(&self, root: Addr, mode: LockMode) -> bool {
        let views = self.roots.get(root).map_or(0, |m| m.views);
        views::lock_free_for(views::thread_views(views), mode)
    }

    /// The key of the lock of the target `p` in the lock order: its level (`c_parts`'s `lock_level`) and its root.
    fn lock_key(&mut self, p: &Place) -> Run<LockKey> {
        let root = self.place_root(p)?.map_or(0, |a| a.0);
        let order = self.frame().body.locks.order.clone();
        let level = if !p.has_explicit_deref() {
            p.global.and_then(|g| order.levels.get(&g).copied()).unwrap_or(LEVEL_UNNAMED)
        } else {
            let mut level = LEVEL_UNNAMED;
            for g in &order.linked {
                let global = self.place_root(&Place::global(*g))?.map_or(0, |a| a.0);
                if global == root {
                    level = order.levels.get(g).copied().unwrap_or(0);
                    break;
                }
            }
            level
        };
        Ok(LockKey { level, root })
    }

    /// Enters a `lock` block that holds the locks up to `key` (`oofrt_push_held`).
    fn push_held(&mut self, key: LockKey) -> Run<()> {
        if self.task().held.len() == MAX_HELD {
            return Err(self.runtime_panic("too many nested `lock` blocks"));
        }
        self.task_mut().held.push(key);
        Ok(())
    }

    /// The greatest key the task holds (less than every key if it holds none).
    fn top_key(&self) -> LockKey {
        self.task().held.last().copied().unwrap_or(LockKey { level: 0, root: 0 })
    }

    /// A block whose locks were erased still counts as a held lock (`oofrt_hold`).
    pub(crate) fn hold(&mut self) -> Run<()> {
        let top = self.top_key();
        self.push_held(top)
    }

    /// An erased target keeps its place in the lock order (`oofrt_hold_key`).
    fn hold_key(&mut self, key: LockKey) {
        if let Some(top) = self.task_mut().held.last_mut()
            && *top < key
        {
            *top = key;
        }
    }

    /// Leaves a `lock` block (`oofrt_unhold`).
    pub(crate) fn unhold(&mut self) {
        self.task_mut().held.pop();
    }

    /// `InnerLock`: the inner locks of the targets of a block inside a root, which must not overlap
    /// (`oofrt_inner_lock`); the block writes inside the root through the targets locked for writing.
    pub(crate) fn inner_lock(&mut self, targets: &[InnerTarget], site: InstrId) -> Run<()> {
        let mut entries: Vec<InnerEntry> = Vec::with_capacity(targets.len());
        for t in targets {
            let p = self.place(&t.place)?;
            let (lo, size) = match p.sized().filter(|ty| !self.layouts.is_zst(*ty)) {
                Some(ty) => (p.addr.0, self.layouts.size(ty)),
                None => (0, 0),
            };
            let entry = InnerEntry { lo, hi: lo + size, depth: t.depth, mode: t.mode };
            if entries.iter().any(|e| e.conflicts(&entry)) {
                let why = "a `lock` block locks overlapping places inside `sync` storage";
                return Err(self.check_failed(site, why, self.span));
            }
            entries.push(entry);
        }
        let writes = targets.iter().filter(|t| t.mode == InnerMode::Write).count() as u32;
        self.task_mut().inner_writes.push(writes);
        Ok(())
    }

    /// `ReleaseInner`: the inner locks of the block end.
    pub(crate) fn release_inner(&mut self) {
        self.task_mut().inner_writes.pop();
    }

    /// Whether the task holds inner write locks.
    pub(crate) fn has_inner_writes(&self) -> bool {
        self.task().inner_writes.iter().any(|w| *w > 0)
    }

    /// Why the task must not wait for another task now (`oofrt_check_no_locks`), if it must not.
    pub(crate) fn locks_held_conflict(&self) -> Option<&'static str> {
        let held = self.task().held.len();
        if self.task().serial && held == 1 {
            return Some("a task of a serial executor waits for another task, which could be queued behind it");
        }
        (held > 0).then_some("waiting while holding a lock could deadlock")
    }

    /// `CheckLockOrder`: every target comes after every lock the task holds in the lock order.
    pub(crate) fn check_lock_order(&mut self, targets: &[Place], site: InstrId) -> Run<()> {
        for p in targets {
            let key = self.lock_key(p)?;
            if !self.task().held.is_empty() && self.top_key() >= key {
                return Err(self.out_of_order(site));
            }
        }
        Ok(())
    }

    /// The panic of a lock that breaks the lock order.
    fn out_of_order(&mut self, site: InstrId) -> Stop {
        let why = "acquiring a lock that comes before a held lock in the lock order could deadlock";
        self.check_failed(site, why, self.span)
    }

    /// `CheckOpenedRoot`: the root of `opened` is the last one the task holds (`oofrt_check_opened_root`).
    pub(crate) fn check_opened_root(&mut self, opened: &Place, site: InstrId) -> Run<()> {
        let root = self.place_root(opened)?.map_or(0, |a| a.0);
        if self.top_key().root == root { Ok(()) } else { Err(self.out_of_order(site)) }
    }

    /// `CheckOpenedElement`: `opened` lies behind `beside` (`oofrt_check_opened_element`).
    pub(crate) fn check_opened_element(&mut self, opened: &Place, beside: &Place, site: InstrId) -> Run<()> {
        let (opened, beside) = (self.place(opened)?.addr, self.place(beside)?.addr);
        if opened.0 > beside.0 { Ok(()) } else { Err(self.out_of_order(site)) }
    }

    /// `CheckDistinctLocks`: the two targets of each pair are different roots.
    pub(crate) fn check_distinct_locks(&mut self, pairs: &[(Place, Place)], site: InstrId) -> Run<()> {
        for (a, b) in pairs {
            let (ra, rb) = (self.place_root(a)?, self.place_root(b)?);
            if ra.is_some() && ra == rb {
                let why = "two targets of the `lock` block are the same storage, and the block may write it";
                return Err(self.check_failed(site, why, self.span));
            }
        }
        Ok(())
    }
}

/// The mode of a root named by two targets of one block: the stronger one (`oofrt_mode_join`).
fn strongest(a: LockMode, b: LockMode) -> LockMode {
    match (a, b) {
        (LockMode::Write, _) | (_, LockMode::Write) => LockMode::Write,
        (LockMode::Frame, _) | (_, LockMode::Frame) => LockMode::Frame,
        _ => LockMode::Read,
    }
}

/// An inner lock: a byte range of a root at a depth of its ownership tree, in a mode (`oofrt_inner_entry`).
struct InnerEntry {
    lo: u64,
    hi: u64,
    depth: u32,
    mode: InnerMode,
}

impl InnerEntry {
    /// Whether the two entries exclude each other (`oofrt_inner_conflict`).
    fn conflicts(&self, other: &InnerEntry) -> bool {
        let (a, b) = (self, other);
        if a.lo == a.hi || b.lo == b.hi || a.hi <= b.lo || b.hi <= a.lo {
            return false;
        }
        let (a_in_b, b_in_a) = (b.lo <= a.lo && a.hi <= b.hi, a.lo <= b.lo && b.hi <= a.hi);
        if a_in_b && b_in_a && a.depth == b.depth {
            return !compatible(a.mode, b.mode);
        }
        if a_in_b && (!b_in_a || b.depth < a.depth) {
            return covers(b.mode, a.mode);
        }
        if b_in_a && (!a_in_b || a.depth < b.depth) {
            return covers(a.mode, b.mode);
        }
        // ranges that overlap without nesting are not places of one tree: only marks may share them
        !(matches!(a.mode, InnerMode::Intention(_)) && matches!(b.mode, InnerMode::Intention(_)))
    }
}

/// Whether two entries on the same place can be held together (`oofrt_inner_compatible`).
fn compatible(a: InnerMode, b: InnerMode) -> bool {
    match (a, b) {
        (InnerMode::Write, _) | (_, InnerMode::Write) => false,
        (InnerMode::Intention(false), _) | (_, InnerMode::Intention(false)) => true,
        _ => a == b,
    }
}

/// Whether a holder in the mode `outer` excludes an entry in the mode `inner` on a place inside its own
/// (`oofrt_inner_covers`).
fn covers(outer: InnerMode, inner: InnerMode) -> bool {
    outer == InnerMode::Write
        || (outer == InnerMode::Read && matches!(inner, InnerMode::Intention(true) | InnerMode::Write))
}
