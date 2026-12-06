//! Keyed structures (the last parts of `structures.oof`): the links into an object are found, and taken away
//! before the object is destroyed, by its *key*.
//!
//! - A scheduler `StSched` over two intrusive queues of tasks with ids, with the observer link `last` to the
//!   task that ran last. `step` and `kill` clear `last` if its id is the id of the task they destroy; `kill`
//!   looks the task up first (a task that never ran cannot be `last`) and then removes it by id.
//! - A cache `StCache` whose entries are owned by a recency list and found through an array of links (`index`):
//!   `remove` and `evict` take the link with the entry's key out of the index, then destroy the entry.
//!
//! All of this is correct because ids and keys are unique (`spawn` and `put` look them up first) — a fact about
//! the values no invariant of the shape expresses, so the checks of these destructions have to stay, and with the
//! breakers they fail: a task destroyed with `last` in place (`bk_kill_keep`, `bk_step_keep`) or after `last` was
//! compared with another id (`bk_kill_other`), an entry destroyed with its link in the index (`bk_forget`,
//! `bk_clear_list`) or after the link of another key was taken out (`bk_unindex_other`), and second objects with
//! a key that is in use, after which the legal operations themselves go wrong (`bk_twin_asleep`: `kill` looks at
//! one task and removes the other; `bk_twin_tail`: `evict` takes the link of the other entry out).

use super::{Checksum, Scenario};
use crate::generator::script::{Script, Writes};
use crate::rng::Rng;

/// Task ids are `1..=MAX_ID` and keys `0..MAX_KEY`: small ranges, so that lookups often find their object.
const MAX_ID: usize = 6;
const MAX_KEY: usize = 8;

#[derive(Clone, Copy, PartialEq)]
enum Family {
    Scheduler,
    Cache,
}

/// One scenario on keyed structures.
struct Keyed {
    base: Scenario,
    families: Vec<Family>,
}

impl Writes for Keyed {
    fn script(&mut self) -> &mut Script {
        &mut self.base.script
    }
}

impl Checksum for Keyed {}

impl Keyed {
    fn new(mut rng: Rng, break_percent: usize) -> Keyed {
        let families = match rng.below(3) {
            0 => vec![Family::Scheduler],
            1 => vec![Family::Cache],
            _ => vec![Family::Scheduler, Family::Cache],
        };
        Keyed { base: Scenario { rng, script: Script::body(), break_percent, calls: false }, families }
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
            }
        }
    }

    /// The final values; then some of the structures are consumed by a function and destroyed there.
    fn finish(&mut self) {
        for family in self.families.clone() {
            self.observe(match family {
                Family::Scheduler => "s.hash()",
                Family::Cache => "c.hash()",
            });
        }
        for family in self.families.clone() {
            if self.base.rng.chance(35) {
                self.observe(match family {
                    Family::Scheduler => "st_sched_eat(s)",
                    Family::Cache => "st_cache_eat(c)",
                });
            }
        }
    }
}

/// The function `i32 st_run<n>()` of one scenario on keyed structures.
pub(super) fn scenario(rng: Rng, break_percent: usize, n: usize) -> Vec<String> {
    let mut s = Keyed::new(rng, break_percent);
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

    fn sample(break_percent: usize) -> Vec<Vec<String>> {
        (0..300).map(|seed| scenario(Rng::new(seed), break_percent, 1)).collect()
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
            .chain(&["put", "get", "remove", "evict", "clear", "st_cache_eat"]);
        let breakers = ["bk_kill_keep", "bk_kill_other", "bk_step_keep", "bk_twin_asleep"]
            .iter()
            .chain(&["bk_kill_relink", "bk_kill_rename", "bk_kill_ge", "bk_step_field", "st_sched_bk_migrate"])
            .chain(&["bk_forget", "bk_unindex_other", "bk_clear_list", "bk_twin_tail"]);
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
    }
}
