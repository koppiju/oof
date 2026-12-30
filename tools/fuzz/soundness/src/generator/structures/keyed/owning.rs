//! The owning cache `StOCache` of the keyed scenarios: an LRU cache in the shape of the `lru` benchmark, whose
//! buckets own the entries (`[[*mut StOE]] buckets`, an entry in the bucket `bucket_of(key) = key % buckets.len`)
//! and whose entries are threaded on a recency list made of links only (`newer` / `older`, and `newest` / `oldest`
//! in the cache). Every entry owns a payload; in programs that look at the count (`st_o_drops`), its destructor
//! counts in a thread-local variable. The destructor and `move_to` are declared only where they are used: each of
//! them keeps the analysis from proving the destructions, so the programs without them test what it does prove.
//!
//! The legal operations keep what an analysis may prove without annotations: the list links of an entry point to
//! entries of the same cache's buckets, `newest` and `oldest` point into the cache's own buckets, an entry lies in
//! the bucket of its key, and the keys of a bucket are distinct. With these facts the destructions in `evict` and
//! `remove` need no checks. The operations: `put` (update, or insert with the eviction of the oldest entry at
//! capacity), `get` (moves the entry to the front), `remove` by key, `evict`, `clear`, `move_to` (an entry moves to
//! the front of the other cache), a removal that takes the owner out with `swap_remove` (`remove_swap`), a loop of
//! gets and puts in a helper (`st_oc_churn`), puts and removals through helpers, swaps of two caches, caches returned
//! by a function (`st_oc_make`) or destroyed with entries (reassigned, consumed by `st_ocache_eat`, at the end of the
//! scope). Outside sequential programs also: a get that locks a shared-mutable counter while it holds a link to the
//! entry (`get_counted`), a cache moved into a task that works on it and gives it back at the join, and a cache made
//! and destroyed inside a task (`st_oc_in_task`).
//!
//! Each breaker is a typical mistake, after which an entry is destroyed while a link still points to it — right
//! away or in the legal operations that follow (written behind it here): an eviction that forgets to unlink
//! (`bk_o_evict_keep`), an entry in the wrong bucket (`bk_o_put_misplaced`, followed by evictions), an unlink that does
//! not move `oldest` on (`bk_o_unlink_keep_end`), an unlink that repairs one neighbour only (`bk_o_unlink_half`), a second
//! entry with a key in use (`bk_o_put_twin`, followed by evictions, which then destroy the wrong one), and an entry
//! moved into the other cache's buckets but left on this cache's list (`bk_o_move_keep`, followed by a clear of the
//! other cache, or `st_oc_bk_move`, whose other cache is destroyed at its end), an entry taken out with `swap_remove`
//! without being unlinked (`bk_o_swap_keep`). In a task, the cache moved into it may be broken too.

use super::super::Checksum;
use super::Keyed;
use crate::generator::script::Writes;

/// The largest number of buckets and the largest capacity of a cache: small, so that buckets hold several entries
/// and the caches evict often.
const MAX_BUCKETS: usize = 4;
const MAX_CAPACITY: usize = 5;

/// The evictions behind a breaker whose mistake shows only when the entry is evicted: enough to empty `cache`.
fn evict_all(cache: &str) -> String {
    format!("for _ in 0..6 {{ {cache}.evict() }}")
}

/// The owning caches of one scenario, chosen when the scenario starts.
#[derive(Default)]
pub(super) struct Owning {
    /// the variables of the caches: `oa`, and in some scenarios a second cache `ob`
    caches: Vec<&'static str>,
    /// whether puts and removals go through the helpers `st_oc_put` and `st_oc_remove` (some of them)
    helpers: bool,
    /// whether the scenario may spawn tasks and lock the shared-mutable counter
    tasks: bool,
}

impl Keyed {
    /// The caches of a scenario with the owning family.
    pub(super) fn choose_owning(&mut self, tasks: bool) -> Owning {
        let caches = if self.base.rng.chance(50) { vec!["oa", "ob"] } else { vec!["oa"] };
        Owning { caches, helpers: self.base.rng.chance(50), tasks }
    }

    /// One of the owning caches, and the other one if there are two.
    fn owning_caches(&mut self) -> (&'static str, Option<&'static str>) {
        match self.owning.caches[..] {
            [c, d] if self.base.rng.chance(50) => (d, Some(c)),
            [c, d] => (c, Some(d)),
            _ => (self.owning.caches[0], None),
        }
    }

    /// A new owning cache with a random number of buckets and capacity and its first entries: made here, or
    /// returned by `st_oc_make`.
    fn construct_owning(&mut self, cache: &str, declare: bool) {
        let (count, capacity) = (self.base.rng.range(1, MAX_BUCKETS), self.base.rng.range(2, MAX_CAPACITY));
        let head = if declare { format!("mut {cache} :=") } else { format!("{cache} =") };
        let n = self.base.rng.range(0, capacity);
        if self.base.rng.chance(25) {
            self.line(format!("{head} st_oc_make({n}, {capacity})"));
            return;
        }
        self.line(format!("{head} StOCache::create({count}, {capacity})"));
        let step = self.base.rng.range(1, 2);
        self.line(format!("for i in 0..{n} {{ {cache}.put(i * {step}, i + 1) }}"));
    }

    /// The declarations of the owning caches.
    pub(super) fn declare_owning(&mut self) {
        for cache in self.owning.caches.clone() {
            self.construct_owning(cache, true);
        }
    }

    /// Whether an operation on an owning cache goes through a helper function.
    fn owning_via_helper(&mut self) -> bool {
        self.owning.helpers && self.base.rng.chance(60)
    }

    /// An operation on an owning cache that keeps its list and its buckets intact.
    pub(super) fn owning_op(&mut self) {
        let (c, other) = self.owning_caches();
        let (key, value) = (self.key(), self.below(50));
        match self.below(23) {
            0..=4 if self.owning_via_helper() => self.line(format!("st_oc_put(&mut {c}, {key}, {value})")),
            0..=4 => self.line(format!("{c}.put({key}, {value})")),
            5..=7 => self.observe(format!("((({c}.get({key}) else -1) + 1) % 100) as i32")),
            8 | 9 if self.owning_via_helper() => {
                self.line(format!("if st_oc_remove(&mut {c}, {key}) {{ cs = (cs + 1) % 1000 }}"))
            }
            8 | 9 => self.line(format!("discard {c}.remove({key})")),
            10 | 11 => self.line(format!("{c}.evict()")),
            12 => self.line(format!("{c}.clear()")),
            13 => {
                let (n, m) = (self.base.rng.range(4, 30), self.base.rng.range(1, 5));
                self.observe(format!("st_oc_churn(&mut {c}, {n}, {m})"));
            }
            14 | 15 => self.observe(format!("{c}.hash()")),
            16 => self.observe("st_o_drops()"),
            17 if other.is_some() => self.line("swap(&mut oa, &mut ob)"),
            18 if let Some(d) = other => self.line(format!("discard {c}.move_to(&mut {d}, {key})")),
            19 => self.line(format!("discard {c}.remove_swap({key})")),
            20 if self.owning.tasks => self.observe(format!("((({c}.get_counted({key}) else -1) + 1) % 100) as i32")),
            21 if self.owning.tasks => self.owning_task(c),
            22 if self.owning.tasks => {
                let (n, capacity) = (self.base.rng.range(0, 6), self.base.rng.range(2, MAX_CAPACITY));
                self.observe(format!("st_oc_in_task({n}, {capacity})"));
            }
            // the cache is destroyed with its entries
            _ => self.construct_owning(c, false),
        }
    }

    /// The cache `c` moves into a task, which works on it and gives it back at the join: puts, gets, removals,
    /// evictions and sometimes a mistake. The task does not add to the checksum of the enclosing code.
    fn owning_task(&mut self, c: &str) {
        let task = self.fresh("po");
        self.open(format!("{task} := thread::spawn"));
        self.line(format!("mut t := {c}"));
        for _ in 0..self.base.rng.range(1, 4) {
            let (key, value) = (self.key(), self.below(50));
            match self.below(5) {
                0 | 1 => self.line(format!("t.put({key}, {value})")),
                2 => self.line(format!("discard t.get_counted({key})")),
                3 => self.line(format!("discard t.remove_swap({key})")),
                _ => self.line("t.evict()"),
            }
        }
        if self.base.rng.chance(self.base.break_percent) {
            let key = self.key();
            match self.base.rng.chance(50) {
                true => self.line(format!("discard t.bk_o_swap_keep({key})")),
                false => self.line("discard t.bk_o_evict_keep()"),
            }
        }
        self.line("t");
        self.close();
        self.line(format!("{c} = {task}->join()"));
    }

    /// A typical mistake on an owning cache, and the operations after which it fails.
    pub(super) fn owning_breaker(&mut self) {
        let (c, other) = self.owning_caches();
        let (key, value) = (self.key(), self.below(50));
        let follow = self.base.rng.chance(75);
        match self.below(7) {
            0 => self.line(format!("discard {c}.bk_o_evict_keep()")),
            5 => self.line(format!("discard {c}.bk_o_swap_keep({key})")),
            1 => {
                self.line(format!("{c}.bk_o_put_misplaced({key}, {value})"));
                if follow {
                    self.line(evict_all(c));
                }
            }
            2 => self.line(format!("discard {c}.bk_o_unlink_keep_end()")),
            3 => self.line(format!("discard {c}.bk_o_unlink_half({key})")),
            4 => {
                self.line(format!("discard {c}.bk_o_put_twin()"));
                if follow {
                    self.line(evict_all(c));
                }
            }
            _ => match other {
                Some(d) => {
                    self.line(format!("discard {c}.bk_o_move_keep(&mut {d}, {key})"));
                    if follow {
                        self.line(format!("{d}.clear()"));
                    }
                }
                None => self.observe(format!("st_oc_bk_move(&mut {c}, {key})")),
            },
        }
    }

    /// The final values of the owning caches, and in some programs the count of the payload destructors (a program
    /// that never looks at it declares no destructor: [`Keyed::owning_op`] looks at it too) and the shared count of
    /// the hits of `get_counted`.
    pub(super) fn observe_owning(&mut self) {
        for cache in self.owning.caches.clone() {
            self.observe(format!("{cache}.hash()"));
        }
        if self.base.rng.chance(50) {
            self.observe("st_o_drops()");
        }
        if self.owning.tasks && self.base.rng.chance(50) {
            self.observe("st_o_hits()");
        }
    }

    /// Some of the owning caches are consumed by a function and destroyed there.
    pub(super) fn eat_owning(&mut self) {
        for cache in self.owning.caches.clone() {
            if self.base.rng.chance(35) {
                self.observe(format!("st_ocache_eat({cache})"));
            }
        }
    }
}
