//! The bucketed cache `StBCache` of the keyed scenarios: an LRU cache in the shape of a hash map of links, the
//! entries owned by a recency list (`next` owns, `prev` and `tail` link) and found through `[[&mut StBE]] buckets`,
//! one link per entry in the bucket `bucket_of(key) = key % buckets.len`.
//!
//! The legal operations keep what an analysis may prove about the index without annotations: every link points to
//! an entry of the cache's own list, a link lies in the bucket of its entry's key, the keys of a bucket are
//! distinct, and the number of buckets is fixed by the constructor (only `rehash` changes it, placing every link
//! anew). With these facts the destructions in `evict`, `remove`, `clear` and the destruction of the cache need no
//! checks. The operations: `put` (update, or insert with the eviction of the tail at capacity), `get`, `remove`,
//! `evict`, three ways to clear (a loop that replaces every bucket, a fresh array of buckets of the same length, a
//! loop that pops every link), `rehash` to another number of buckets, a loop of gets and puts in a helper
//! (`st_bc_churn`), puts and removals through helpers, swaps of two caches, and caches destroyed with entries
//! (reassigned, consumed by `st_bcache_eat`, at the end of the scope). Entries never move between caches.
//!
//! Each breaker breaks one of the facts, and then destroys an entry that a link of an index still points to —
//! right away or in the legal operations that follow (written behind it here): a second entry with a key in use
//! (`bk_put_twin`, followed by `evict`), an eviction that keeps the link (`bk_evict_keep`), a link in the wrong
//! bucket (`bk_put_misplaced`, followed by evictions), a clear that forgets bucket 0 (`bk_clear_skip`), a link
//! into another cache (`bk_cross_index`, `st_bc_bk_cross`), a key changed while indexed (`bk_rekey`, followed by
//! evictions), the link of another key taken out (`bk_unindex_wrong`), an entry moved into the list of another
//! cache with its link left behind (`bk_move_entry`, `st_bc_bk_move`), and a second link to an entry
//! (`bk_double_index`, followed by `remove`).

use super::super::Checksum;
use super::Keyed;
use crate::generator::script::Writes;

/// The largest number of buckets and the largest capacity of a cache: small, so that buckets hold several links
/// and the caches evict often.
const MAX_BUCKETS: usize = 5;
const MAX_CAPACITY: usize = 5;

/// The evictions behind a breaker whose stale link fails only when its entry is evicted: enough to empty `cache`.
fn evict_all(cache: &str) -> String {
    format!("for _ in 0..6 {{ {cache}.evict() }}")
}

/// The bucketed caches of one scenario, chosen when the scenario starts.
#[derive(Default)]
pub(super) struct Bucketed {
    /// the variables of the caches: `bc`, and in some scenarios a second cache `bd`
    caches: Vec<&'static str>,
    /// whether puts and removals go through the helpers `st_bc_put` and `st_bc_remove` (some of them)
    helpers: bool,
}

impl Keyed {
    /// The caches of a scenario with the bucketed family.
    pub(super) fn choose_bucketed(&mut self) -> Bucketed {
        let caches = if self.base.rng.chance(40) { vec!["bc", "bd"] } else { vec!["bc"] };
        Bucketed { caches, helpers: self.base.rng.chance(50) }
    }

    /// One of the caches, and the other one if there are two.
    fn caches(&mut self) -> (&'static str, Option<&'static str>) {
        match self.bucketed.caches[..] {
            [c, d] if self.base.rng.chance(50) => (d, Some(c)),
            [c, d] => (c, Some(d)),
            _ => (self.bucketed.caches[0], None),
        }
    }

    /// A new cache with a random number of buckets and capacity, and its first entries.
    fn construct(&mut self, cache: &str, declare: bool) {
        let (count, capacity) = (self.base.rng.range(1, MAX_BUCKETS), self.base.rng.range(2, MAX_CAPACITY));
        let head = if declare { format!("mut {cache} :=") } else { format!("{cache} =") };
        self.line(format!("{head} StBCache::with_capacity({count}, {capacity})"));
        let (n, step) = (self.base.rng.range(0, capacity), self.base.rng.range(1, 2));
        self.line(format!("for i in 0..{n} {{ {cache}.put(i * {step}, i + 1) }}"));
    }

    /// The declarations of the caches.
    pub(super) fn declare_bucketed(&mut self) {
        for cache in self.bucketed.caches.clone() {
            self.construct(cache, true);
        }
    }

    /// Whether an operation goes through a helper function.
    fn via_helper(&mut self) -> bool {
        self.bucketed.helpers && self.base.rng.chance(60)
    }

    /// An operation on a cache that keeps its index intact.
    pub(super) fn bucketed_op(&mut self) {
        let (c, other) = self.caches();
        let (key, value) = (self.key(), self.below(50));
        match self.below(20) {
            0..=4 if self.via_helper() => self.line(format!("st_bc_put(&mut {c}, {key}, {value})")),
            0..=4 => self.line(format!("{c}.put({key}, {value})")),
            5 | 6 => self.observe(format!("((({c}.get({key}) else -1) + 1) % 100) as i32")),
            7..=9 if self.via_helper() => {
                self.line(format!("if st_bc_remove(&mut {c}, {key}) {{ cs = (cs + 1) % 1000 }}"))
            }
            7..=9 => self.line(format!("discard {c}.remove({key})")),
            10 => self.line(format!("{c}.evict()")),
            11 => {
                let clear = ["clear", "clear_fresh", "drain"][self.below(3)];
                self.line(format!("{c}.{clear}()"));
            }
            12 => {
                let count = self.base.rng.range(1, MAX_BUCKETS);
                self.line(format!("{c}.rehash({count})"));
            }
            13 => {
                let (n, m) = (self.base.rng.range(4, 30), self.base.rng.range(1, 5));
                self.observe(format!("st_bc_churn(&mut {c}, {n}, {m})"));
            }
            14 | 15 => self.observe(format!("{c}.hash()")),
            16 if other.is_some() => self.line("swap(&mut bc, &mut bd)"),
            // the cache is destroyed with its entries
            _ => self.construct(c, false),
        }
    }

    /// A write that breaks a fact about the index of a cache, and the operations after which it fails.
    pub(super) fn bucketed_breaker(&mut self) {
        let (c, other) = self.caches();
        let (key, value, wrong) = (self.key(), self.below(50), self.key());
        let follow = self.base.rng.chance(75);
        match self.below(9) {
            0 => {
                self.line(format!("discard {c}.bk_put_twin()"));
                if follow {
                    self.line(format!("{c}.evict()"));
                }
            }
            1 => self.line(format!("discard {c}.bk_evict_keep()")),
            2 => {
                self.line(format!("{c}.bk_put_misplaced({key}, {value})"));
                if follow {
                    self.line(evict_all(c));
                }
            }
            3 => self.line(format!("{c}.bk_clear_skip()")),
            4 => match other {
                Some(d) => self.line(format!("discard {c}.bk_cross_index(&mut {d}, {key})")),
                None => self.observe(format!("st_bc_bk_cross(&mut {c}, {key})")),
            },
            5 => {
                self.line(format!("discard {c}.bk_rekey({key}, {})", key + 1));
                if follow {
                    self.line(evict_all(c));
                }
            }
            6 => self.line(format!("discard {c}.bk_unindex_wrong({key}, {wrong})")),
            7 => match other {
                Some(d) => self.line(format!("discard {c}.bk_move_entry(&mut {d}, {key})")),
                None => self.observe(format!("st_bc_bk_move(&mut {c}, {key})")),
            },
            _ => {
                self.line(format!("discard {c}.bk_double_index({key})"));
                if follow {
                    self.line(format!("discard {c}.remove({key})"));
                }
            }
        }
    }

    /// The final values of the caches.
    pub(super) fn observe_bucketed(&mut self) {
        for cache in self.bucketed.caches.clone() {
            self.observe(format!("{cache}.hash()"));
        }
    }

    /// Some of the caches are consumed by a function and destroyed there.
    pub(super) fn eat_bucketed(&mut self) {
        for cache in self.bucketed.caches.clone() {
            if self.base.rng.chance(35) {
                self.observe(format!("st_bcache_eat({cache})"));
            }
        }
    }
}
