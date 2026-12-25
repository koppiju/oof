//! Keyed structures (the last parts of `structures.oof`): the links into an object are found, and taken away
//! before the object is destroyed, by its *key*.
//!
//! - A scheduler `StSched` over two intrusive queues of tasks with ids, with the observer link `last` to the
//!   task that ran last. `step` and `kill` clear `last` if its id is the id of the task they destroy; `kill`
//!   looks the task up first (a task that never ran cannot be `last`) and then removes it by id.
//! - A cache `StCache` whose entries are owned by a recency list and found through an array of links (`index`):
//!   `remove` and `evict` take the link with the entry's key out of the index, then destroy the entry.
//! - A bucketed cache `StBCache` in the shape of an LRU cache with a hash index of links ([`bucketed`]), for which
//!   an analysis can prove that the links of the index belong to the cache, lie in the bucket of their key and have
//!   distinct keys, and so that its destructions need no checks.
//! - A graph with unique ids `StU` ([`unique`]), whose vertices have distinct ids, whose edges stay in the graph
//!   and whose out-edges and back edges mirror each other, so that its destructions need no checks.
//! - An owning cache `StOCache` in the shape of the `lru` benchmark ([`owning`]): buckets that own the entries and a
//!   recency list of links, for which an analysis can prove that the list links stay among the entries of the same
//!   cache and that an evicted entry is unlinked, so that its destructions need no checks.
//!
//! All of this is correct because ids and keys are unique (`spawn` and `put` look them up first) — a fact about
//! the values no invariant of the shape expresses, so the checks of these destructions have to stay, and with the
//! breakers they fail: a task destroyed with `last` in place (`bk_kill_keep`, `bk_step_keep`) or after `last` was
//! compared with another id (`bk_kill_other`), an entry destroyed with its link in the index (`bk_forget`,
//! `bk_clear_list`) or after the link of another key was taken out (`bk_unindex_other`), and second objects with
//! a key that is in use, after which the legal operations themselves go wrong (`bk_twin_asleep`: `kill` looks at
//! one task and removes the other; `bk_twin_tail`: `evict` takes the link of the other entry out).

mod bucketed;
mod owning;
mod unique;

use super::{Checksum, Mix, Scenario};
use crate::generator::script::{Script, Writes};
use crate::rng::Rng;

/// Task ids are `1..=MAX_ID` and keys `0..MAX_KEY`: small ranges, so that lookups often find their object.
const MAX_ID: usize = 6;
const MAX_KEY: usize = 8;

#[derive(Clone, Copy, PartialEq)]
enum Family {
    Scheduler,
    Cache,
    BCache,
    UGraph,
    OCache,
}

/// One scenario on keyed structures.
struct Keyed {
    base: Scenario,
    families: Vec<Family>,
    /// the caches of the bucketed family, if it is among the `families`
    bucketed: bucketed::Bucketed,
    /// the caches of the owning family, if it is among the `families`
    owning: owning::Owning,
}

impl Writes for Keyed {
    fn script(&mut self) -> &mut Script {
        &mut self.base.script
    }
}

impl Checksum for Keyed {}

impl Keyed {
    /// A scenario on the graph with unique ids alone in `mix.unique_percent` of the cases, on the owning cache alone
    /// in `mix.owning_percent` of the others, on the bucketed cache alone in `mix.bucketed_percent` of the rest,
    /// otherwise on a random non-empty set of the families.
    fn new(mut rng: Rng, mix: Mix) -> Keyed {
        let all = [Family::Scheduler, Family::Cache, Family::BCache, Family::UGraph, Family::OCache];
        let families = if mix.unique_percent > 0 && rng.chance(mix.unique_percent) {
            vec![Family::UGraph]
        } else if mix.owning_percent > 0 && rng.chance(mix.owning_percent) {
            vec![Family::OCache]
        } else if rng.chance(mix.bucketed_percent) {
            vec![Family::BCache]
        } else {
            let set = rng.range(1, 31);
            all.iter().enumerate().filter(|(i, _)| set & (1 << i) != 0).map(|(_, f)| *f).collect()
        };
        let base = Scenario { rng, script: Script::body(), break_percent: mix.break_percent, calls: false };
        let mut keyed = Keyed { base, families, bucketed: bucketed::Bucketed::default(), owning: owning::Owning::default() };
        keyed.bucketed = keyed.choose_bucketed();
        keyed.owning = keyed.choose_owning(mix.tasks);
        keyed
    }

    fn below(&mut self, n: usize) -> usize {
        self.base.rng.below(n)
    }

    fn id(&mut self) -> usize {
        self.base.rng.range(1, MAX_ID)
    }

    fn key(&mut self) -> usize {
        self.below(MAX_KEY)
    }

    /// Spawns the first tasks of the scheduler.
    fn fill_scheduler(&mut self) {
        let (n, work) = (self.base.rng.range(2, MAX_ID), self.base.rng.range(2, 5));
        self.line(format!("for i in 1..{n} {{ discard s.spawn(i, i * {work}) }}"));
    }

    /// An operation on the scheduler that keeps `last` linked to a queued task.
    fn scheduler_op(&mut self) {
        let (id, work, slice) = (self.id(), self.base.rng.range(1, 12), self.base.rng.range(1, 4));
        match self.below(19) {
            0..=2 => self.line(format!("discard s.spawn({id}, {work})")),
            3..=5 => self.line(format!("discard s.step({slice})")),
            6 => self.line(format!("for _ in 0..{work} {{ discard s.step({slice}) }}")),
            7 => self.line("s.wake_all()"),
            8..=9 => self.line(format!("discard s.kill({id})")),
            10..=11 => self.line("discard s.kill(s.last_id())"),
            12..=13 => self.observe("s.hash()"),
            // `kill` without the look-up: what it clears and what it removes are compared with one id
            14 => self.line(format!("discard s.kill_plain({id})")),
            15..=16 => self.line("discard s.kill_plain(s.last_id())"),
            // the ready tasks move to a second scheduler (each forgotten by the first) and are destroyed with it,
            // or come back
            17 => self.observe(format!("st_sched_migrate(&mut s, {slice})")),
            // the scheduler is destroyed with its tasks queued
            _ => {
                self.line("s = StSched::create()");
                self.fill_scheduler();
            }
        }
    }

    /// A task destroyed while `last` links to it.
    fn scheduler_breaker(&mut self) {
        let (id, slice) = (self.id(), self.base.rng.range(1, 4));
        match self.below(10) {
            0 => self.line("discard s.bk_kill_keep(s.last_id())"),
            1 => self.line(format!("discard s.bk_kill_other(s.last_id(), {id})")),
            2 => self.line(format!("for _ in 0..{id} {{ discard s.bk_step_keep({slice}) }}")),
            // between the test of `last` and the removal, `last` is linked again or the id it was compared with is
            // written; the task that is removed is not the one with the id; two fields are compared
            3 => self.line(format!("discard s.bk_kill_relink({id})")),
            4 => self.line(format!("discard s.bk_kill_rename({id})")),
            5 => self.line(format!("discard s.bk_kill_ge({id})")),
            6 => self.line(format!("for _ in 0..{id} {{ discard s.bk_step_field({slice}) }}")),
            // tasks move to another scheduler, which destroys them, while `last` links to one
            7 => self.observe(format!("st_sched_bk_migrate(&mut s, {slice})")),
            // a second task with the id of the one that ran last: `kill` finds the one and removes the other
            _ => {
                self.line("discard s.step(1)");
                self.line("discard s.kill(s.bk_twin_asleep())");
            }
        }
    }

    /// An operation on the cache that keeps one link in the index per entry of the list.
    fn cache_op(&mut self) {
        let (key, value) = (self.key(), self.below(50));
        match self.below(15) {
            0..=4 => self.line(format!("c.put({key}, {value})")),
            5..=6 => self.observe(format!("((c.get({key}) + 1) % 100) as i32")),
            7..=9 => self.line(format!("discard c.remove({key})")),
            10 => self.line("c.evict()"),
            11 if self.base.rng.chance(50) => self.line("c.clear_pop()"),
            11 => self.line("c.clear()"),
            12..=13 => self.observe("c.hash()"),
            // the cache is destroyed with its entries
            _ => self.line("c = StCache::empty()"),
        }
    }

    /// An entry destroyed while the index links to it.
    fn cache_breaker(&mut self) {
        let (key, other) = (self.key(), self.key());
        match self.below(5) {
            0 => self.line(format!("discard c.bk_forget({key})")),
            1 => self.line(format!("discard c.bk_unindex_other({key}, {other})")),
            2 => self.line("c.bk_clear_list()"),
            // a second entry with a key in use, at the end of the list: its eviction takes the other link out
            _ => {
                self.line("discard c.bk_twin_tail()");
                if self.base.rng.chance(75) {
                    self.line("c.evict()");
                }
            }
        }
    }

    fn op(&mut self) {
        let family = *self.base.rng.pick(&self.families);
        let breaks = self.base.rng.chance(self.base.break_percent);
        match (family, breaks) {
            (Family::Scheduler, false) => self.scheduler_op(),
            (Family::Scheduler, true) => self.scheduler_breaker(),
            (Family::Cache, false) => self.cache_op(),
            (Family::Cache, true) => self.cache_breaker(),
            (Family::BCache, false) => self.bucketed_op(),
            (Family::BCache, true) => self.bucketed_breaker(),
            (Family::UGraph, false) => self.unique_op(),
            (Family::UGraph, true) => self.unique_breaker(),
            (Family::OCache, false) => self.owning_op(),
            (Family::OCache, true) => self.owning_breaker(),
        }
    }

    /// The declarations of the structures of the scenario's families and the loops that fill them.
    fn declare(&mut self) {
        for family in self.families.clone() {
            match family {
                Family::Scheduler => {
                    self.line("mut s := StSched::create()");
                    self.fill_scheduler();
                }
                Family::Cache => {
                    let (n, step) = (self.base.rng.range(1, 6), self.base.rng.range(1, 3));
                    self.line("mut c := StCache::empty()");
                    self.line(format!("for i in 0..{n} {{ c.put(i * {step}, i + 1) }}"));
                }
                Family::BCache => self.declare_bucketed(),
                Family::UGraph => self.declare_unique(true),
                Family::OCache => self.declare_owning(),
            }
        }
    }

    /// The final values; then some of the structures are consumed by a function and destroyed there.
    fn finish(&mut self) {
        for family in self.families.clone() {
            match family {
                Family::Scheduler => self.observe("s.hash()"),
                Family::Cache => self.observe("c.hash()"),
                Family::BCache => self.observe_bucketed(),
                Family::UGraph => self.finish_unique(),
                Family::OCache => self.observe_owning(),
            }
        }
        for family in self.families.clone() {
            match family {
                Family::BCache => self.eat_bucketed(),
                Family::OCache => self.eat_owning(),
                Family::UGraph => {}
                _ if !self.base.rng.chance(35) => {}
                Family::Scheduler => self.observe("st_sched_eat(s)"),
                Family::Cache => self.observe("st_cache_eat(c)"),
            }
        }
    }
}

/// The function `i32 st_run<n>()` of one scenario on keyed structures, chosen by the percentages of `mix`
/// ([`Keyed::new`]); each operation breaks an invariant with probability `mix.break_percent`.
pub(super) fn scenario(rng: Rng, mix: Mix, n: usize) -> Vec<String> {
    let mut s = Keyed::new(rng, mix);
    s.line("mut i32 cs = 0");
    s.declare();
    for _ in 0..s.base.rng.range(8, 28) {
        s.op();
    }
    s.finish();
    s.line("cs");
    s.base.script.function(&format!("i32 st_run{n}()"))
}

#[cfg(test)]
mod tests {
    use super::super::{STRUCTURE_HELPERS, items};
    use super::*;

    /// A mix of keyed scenarios: `(bucketed, unique, owning)` percents.
    fn mix(break_percent: usize, (bucketed_percent, unique_percent, owning_percent): (usize, usize, usize)) -> Mix {
        let (percent, array_percent, keyed_percent, call_percent) = (100, 0, 100, 0);
        Mix { percent, array_percent, keyed_percent, bucketed_percent, unique_percent, owning_percent, call_percent, break_percent, tasks: true }
    }

    fn sample(break_percent: usize) -> Vec<Vec<String>> {
        (0..400).map(|seed| scenario(Rng::new(seed), mix(break_percent, (30, 10, 20)), 1)).collect()
    }

    #[test]
    fn scenarios_without_breaks_call_no_breaker() {
        for line in sample(0).concat() {
            assert!(!line.contains("bk_"), "`{line}`");
        }
    }

    #[test]
    fn every_operation_and_breaker_is_generated_and_declared() {
        let scenarios = sample(30);
        let operations = ["spawn", "step", "wake_all", "kill", "last_id", "st_sched_eat", "kill_plain", "st_sched_migrate"]
            .iter()
            .chain(&["put", "get", "remove", "evict", "clear", "clear_pop", "st_cache_eat"])
            .chain(&["clear_fresh", "drain", "rehash", "st_bc_churn", "st_bc_put", "st_bc_remove", "st_bcache_eat"])
            .chain(&["add", "link", "unlink", "degree", "st_u_churn", "st_u_eat"])
            .chain(&["st_oc_make", "move_to", "st_oc_churn", "st_oc_put", "st_oc_remove"])
            .chain(&["st_ocache_eat", "st_o_drops", "remove_swap", "get_counted", "st_oc_in_task", "st_o_hits"]);
        let breakers = ["bk_kill_keep", "bk_kill_other", "bk_step_keep", "bk_twin_asleep"]
            .iter()
            .chain(&["bk_kill_relink", "bk_kill_rename", "bk_kill_ge", "bk_step_field", "st_sched_bk_migrate"])
            .chain(&["bk_forget", "bk_unindex_other", "bk_clear_list", "bk_twin_tail"])
            .chain(&["bk_put_twin", "bk_evict_keep", "bk_put_misplaced", "bk_clear_skip", "bk_cross_index"])
            .chain(&["st_bc_bk_cross", "bk_rekey", "bk_unindex_wrong", "bk_move_entry", "st_bc_bk_move"])
            .chain(&["bk_double_index"])
            .chain(&["bk_twin_unchecked", "bk_twin_tagged", "bk_twin_renamed", "bk_twin_restored", "bk_one_sided"])
            .chain(&["bk_remove_by_tag", "st_u_bk_move"])
            .chain(&["bk_o_evict_keep", "bk_o_put_misplaced", "bk_o_unlink_keep_end", "bk_o_unlink_half"])
            .chain(&["bk_o_put_twin", "bk_o_move_keep", "st_oc_bk_move", "bk_o_swap_keep"]);
        for name in operations.chain(breakers) {
            let call = format!("{name}(");
            let caller = scenarios.iter().find(|s| s.iter().any(|l| l.contains(&call))).expect(name);
            let declared = items(std::slice::from_ref(caller), &[]).join("\n");
            assert!(declared.contains(&format!(".{call}")) || declared.contains(&format!(" {call}")), "{name}");
        }
    }

    #[test]
    fn a_program_declares_only_the_families_and_breakers_it_uses() {
        let has = |items: &[String], text: &str| items.iter().any(|l| l.contains(text));
        let cache = items(&[vec!["mut c := StCache::empty()".to_string(), "discard c.remove(1)".to_string()]], &[]);
        assert!(has(&cache, "struct StE(") && has(&cache, "mut.evict(") && !has(&cache, "bk_"));
        assert!(!has(&cache, "struct StTask(") && !has(&cache, "struct StN(") && !has(&cache, "pub "));
        let scheduler = items(&[vec!["mut s := StSched::create()".to_string(), "s.bk_kill_keep(1)".to_string()]], &[]);
        assert!(has(&scheduler, "struct StTask(") && has(&scheduler, "mut.bk_kill_keep("));
        assert!(!has(&scheduler, "bk_kill_other") && !has(&scheduler, "struct StE("));
        assert!(STRUCTURE_HELPERS.contains("i32 st_cache_eat("));
        let declare = "mut bc := StBCache::with_capacity(2, 3)".to_string();
        let bucketed_with = |call: &str| items(&[vec![declare.clone(), call.to_string()]], &[]);
        let bucketed = bucketed_with("bc.bk_rekey(1, 2)");
        assert!(has(&bucketed, "struct StBE(") && has(&bucketed, "mut.bk_rekey(") && has(&bucketed, "mut.unindex("));
        assert!(!has(&bucketed, "bk_put_twin") && !has(&bucketed, "st_bc_buckets(") && !has(&bucketed, "struct StE("));
        let fresh = bucketed_with("bc.rehash(4)");
        assert!(has(&fresh, "st_bc_buckets(") && !has(&fresh, "mut.clear_fresh(") && !has(&fresh, "bk_"));
        assert!(!has(&cache, "struct StBE(") && !has(&cache, "clear_pop"));
    }

    #[test]
    fn the_bucketed_percentage_selects_scenarios_on_the_bucketed_cache_alone() {
        let texts = |break_percent, bucketed_percent| {
            let text = |seed| scenario(Rng::new(seed), mix(break_percent, (bucketed_percent, 0, 0)), 1).join("\n");
            (0..100).map(text).collect::<Vec<_>>()
        };
        let only = texts(30, 100);
        let alone = |s: &String| s.contains("StBCache::with_capacity(") && !s.contains("StSched") && !s.contains("StCache");
        assert!(only.iter().all(alone));
        assert!(only.iter().any(|s| s.contains("swap(&mut bc, &mut bd)")) && only.iter().any(|s| !s.contains("bd")));
        let mixed = texts(0, 0);
        assert!(mixed.iter().any(|s| s.contains("StBCache")) && mixed.iter().any(|s| !s.contains("StBCache")));
    }

    #[test]
    fn the_unique_percentage_selects_scenarios_on_the_graph_alone() {
        let text = |seed| scenario(Rng::new(seed), mix(20, (40, 100, 0)), 1).join("\n");
        let only: Vec<String> = (0..100).map(text).collect();
        assert!(only.iter().all(|s| s.contains("StU::empty()") && !s.contains("StBCache") && !s.contains("StSched")));
        assert!(only.iter().any(|s| s.contains("st_u_bk_move(")) && only.iter().any(|s| s.contains(".remove(")));
    }

    #[test]
    fn the_owning_percentage_selects_scenarios_on_the_owning_cache_alone() {
        let text = |seed| scenario(Rng::new(seed), mix(30, (40, 0, 100)), 1).join("\n");
        let only: Vec<String> = (0..100).map(text).collect();
        let alone = |s: &String| s.contains("mut oa :=") && !s.contains("StBCache") && !s.contains("StSched");
        assert!(only.iter().all(alone));
        assert!(only.iter().any(|s| s.contains("swap(&mut oa, &mut ob)")) && only.iter().any(|s| s.contains(".move_to(")));
        assert!(only.iter().any(|s| s.contains("bk_")) && only.iter().any(|s| !s.contains("ob")));
    }
}
