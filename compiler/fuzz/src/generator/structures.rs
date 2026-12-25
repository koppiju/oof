//! Intrusive structures used through their operations (`structures.oof`): a doubly linked list `StL` whose `next`
//! owns and whose `prev` and `tail` link, and a binary search tree `StTree` with parent links, both written like
//! the programs of users (the list's `push_back` is the two-line shape `t.next = new ..; this.tail = t.next`).
//!
//! Each scenario is a function `i32 st_runN()` of its own, called from `main`: two lists and a tree, and a random
//! sequence of operations on them — pushes and pops at both ends, inserts behind and removals of a node found by
//! its value, splices, clears, tree inserts, removals with the successor, rotations, promotions to the root, and
//! walks along `prev` and `parent`. The operations keep the invariants of the structures ("`head` and `tail` are
//! `none` together", "the tail has no successor", "`prev` and `parent` mirror the owners", "no link from outside
//! points to a node"), which is what an analysis may rely on to prove the checks of the destructions and
//! overwrites inside them.
//!
//! With a small probability ([`super::Limits::structure_break_percent`], per operation) a scenario does a write
//! that *breaks* an invariant instead: two lists share a tail, a tail or a `prev` goes stale, a node is removed
//! through the other list, a list loses its head but keeps its tail, a child keeps the parent link to a removed
//! node, a rotation leaves the parent links behind, a parent link is redirected, a subtree is grafted into
//! another tree. After such a write the proofs that rest on the invariant are wrong for this run: the checks must
//! still be there and fail identically in all configurations, and nothing may be read through a dangling link.
//!
//! Further shapes: a list reversed in place by a loop that takes it apart, a removal by a search with a trailing
//! cursor, a link to the target of the optional head with a branch on `none`, rotations through links to the
//! root, to a field of a node and to a variable that owns a detached subtree, and values with a link to
//! themselves that are moved out of the storage the link points to (legal once the link is cleared) — each with
//! breakers; objects that own others through a growable array, one of which an object outside links to (and is
//! linked back from), destroyed with the outside link cleared or (a breaker) left behind. These functions are optional parts of `structures.oof`: a program declares those its scenarios call
//! ([`items`]).
//!
//! A part ([`Limits::structure_array_percent`](super::Limits::structure_array_percent)) of the scenarios works on
//! structures that own their objects through growable arrays instead: an n-ary tree, a graph and a bag of
//! mirrored pairs ([`owned_arrays`]).
//!
//! A part ([`Limits::structure_call_percent`](super::Limits::structure_call_percent)) of the scenarios on these
//! structures also takes objects out and puts them back *across calls* ([`across_calls`]); another part
//! ([`Limits::structure_keyed_percent`](super::Limits::structure_keyed_percent)) works on structures whose links
//! are taken away by key ([`keyed`]). Some programs
//! ([`Limits::structure_pub_percent`](super::Limits::structure_pub_percent)) declare `pub` functions that nothing
//! calls and that would break an invariant ([`decoys`]).
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

mod across_calls;
mod keyed;
mod owned_arrays;

use super::Limits;
use super::script::{Script, Writes};
use crate::rng::Rng;

/// The items of the programs with structure scenarios ([`items`]).
const STRUCTURE_HELPERS: &str = include_str!("structures.oof");

/// Whether a scenario calls the function `name`.
fn calls(scenarios: &[Vec<String>], name: &str) -> bool {
    let call = format!("{name}(");
    scenarios.iter().flatten().any(|line| line.contains(&call))
}

/// The declarations of the structure items for a program with the given scenario functions, without the comment
/// lines of the file: all of them but the optional parts (`//? name ..` up to the next `//?` or `//.`) none of
/// whose functions a scenario calls or is among the `decoys`. The structures themselves are such parts, named by
/// their constructors.
pub(super) fn items(scenarios: &[Vec<String>], decoys: &[&str]) -> Vec<String> {
    let called = |name: &str| decoys.contains(&name) || calls(scenarios, name);
    let mut wanted = true;
    let mut out = Vec::new();
    for line in STRUCTURE_HELPERS.lines() {
        match line.trim().strip_prefix("//") {
            Some(".") => wanted = true,
            Some(part) if part.starts_with('?') => wanted = part[1..].split_whitespace().any(called),
            Some(_) => {}
            None if wanted => out.push(line.to_string()),
            None => {}
        }
    }
    out
}

/// The largest value stored in a list and the largest key of a tree: small, so that searches often find a node.
const MAX_VALUE: usize = 7;

/// `pub` functions that break an invariant of the structure made by the constructor in front of them (parts of
/// `structures.oof`). Nothing calls them, but code that is not there yet may: with one of them declared, the
/// checks the invariant would have proven have to stay — and since it does not run, none of them fails.
const DECOYS: [(&str, &[&str]); 8] = [
    ("StL::empty", &["pub_steal", "pub_cut", "st_pub_share"]),
    ("StTree::empty", &["pub_graft", "pub_aim"]),
    ("StKTree::create", &["pub_loose"]),
    ("StG::empty", &["pub_cut_vertex"]),
    ("StBag::empty", &["pub_lose"]),
    ("StSched::create", &["pub_kill"]),
    ("StCache::empty", &["pub_forget"]),
    ("StBCache::with_capacity", &["pub_unlist"]),
];

/// The unused `pub` functions ([`DECOYS`]) that the program with the given seed and scenarios declares: one or two
/// for the structures it uses in `percent` of the programs, none in the others.
pub(super) fn decoys(seed: u64, percent: usize, scenarios: &[Vec<String>]) -> Vec<&'static str> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x50);
    let mut available: Vec<&'static str> = DECOYS
        .iter()
        .filter(|(constructor, _)| calls(scenarios, constructor))
        .flat_map(|(_, names)| names.iter().copied())
        .collect();
    if available.is_empty() || !rng.chance(percent) {
        return Vec::new();
    }
    let count = rng.range(1, 2).min(available.len());
    (0..count).map(|_| available.swap_remove(rng.below(available.len()))).collect()
}

/// How the structure scenarios of a program are chosen: the percentages of [`Limits`].
#[derive(Clone, Copy)]
pub(super) struct Mix {
    /// programs with structure scenarios
    pub percent: usize,
    /// scenarios on structures with arrays of owners ([`owned_arrays`])
    pub array_percent: usize,
    /// scenarios on keyed structures ([`keyed`])
    pub keyed_percent: usize,
    /// keyed scenarios on the bucketed cache alone
    pub bucketed_percent: usize,
    /// keyed scenarios on the graph with unique ids alone
    pub unique_percent: usize,
    /// keyed scenarios on the owning cache alone
    pub owning_percent: usize,
    /// scenarios on lists and trees that also work across calls ([`across_calls`])
    pub call_percent: usize,
    /// operations that break an invariant
    pub break_percent: usize,
    /// whether the scenarios may spawn tasks and lock shared-mutable storage (not in sequential programs)
    pub tasks: bool,
}

impl Mix {
    pub(super) fn of(limits: &Limits) -> Mix {
        Mix {
            percent: limits.structure_percent,
            array_percent: limits.structure_array_percent,
            keyed_percent: limits.structure_keyed_percent,
            bucketed_percent: limits.structure_bucketed_percent,
            unique_percent: limits.structure_unique_percent,
            owning_percent: limits.structure_owning_percent,
            call_percent: limits.structure_call_percent,
            break_percent: limits.structure_break_percent,
            tasks: !limits.sequential,
        }
    }
}

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    script: Script,
    /// the probability, in percent, that an operation breaks an invariant
    break_percent: usize,
    /// whether objects are also taken out and put back across calls ([`across_calls`])
    calls: bool,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

/// A scenario that adds the values it sees to its checksum `cs`.
trait Checksum: Writes {
    /// Adds the value of an `i32` expression to the checksum.
    fn observe(&mut self, expr: impl AsRef<str>) {
        self.line(format!("cs = (cs + {}) % 1000", expr.as_ref()));
    }
}

impl Checksum for Scenario {}

impl Scenario {
    /// The two lists in a random order: the one an operation works on, and the other one.
    fn lists(&mut self) -> (&'static str, &'static str) {
        if self.rng.chance(50) { ("a", "b") } else { ("b", "a") }
    }

    fn value(&mut self) -> usize {
        self.rng.below(MAX_VALUE + 1)
    }

    /// An operation on a list that keeps its invariants.
    fn list_op(&mut self) {
        let (l, other) = self.lists();
        let (v, w) = (self.value(), self.value());
        match self.rng.below(28) {
            0..=3 => self.line(format!("{l}.push_back({v})")),
            4 | 5 => self.line(format!("{l}.push_front({v})")),
            6 | 7 => self.observe(format!("({l}.pop_front() else 0)")),
            8 | 9 => self.observe(format!("({l}.pop_back() else 0)")),
            10 | 11 => self.line(format!("if some(n) = {l}.find({v}) {{ {l}.insert_after(n, {w}) }}")),
            12 | 13 => self.line(format!("if some(n) = {l}.find({v}) {{ {l}.remove(n) }}")),
            14 => self.line(format!("{l}.append(&mut {other})")),
            15 => self.line(format!("{l}.clear()")),
            16 => self.line(format!("swap(&mut {l}, &mut {other})")),
            17 => self.line(format!("{l} = StL::empty()")),
            18 => self.observe(format!("{l}.sum()")),
            19 => self.observe(format!("{l}.back()")),
            // a loop that takes the list apart, a search with a trailing cursor, walks with a mutable cursor,
            // and a link to the target of the optional head
            20 => self.line(format!("{l}.reverse()")),
            21 => self.line(format!("{l}.reverse_lazy()")),
            22 | 23 => self.line(format!("if {l}.remove_value({v}) {{ cs = (cs + 1) % 1000 }}")),
            24 => self.observe(format!("{l}.bump()")),
            25 | 26 => self.observe(format!("{l}.first_or({v})")),
            _ => self.line(format!("{l}.ensure_head({v})")),
        }
    }

    /// An operation on the tree that keeps its invariants.
    fn tree_op(&mut self) {
        let key = self.value() * 2 + self.rng.below(2);
        let (left, of_left) = (self.rng.chance(50), self.rng.chance(50));
        match self.rng.below(17) {
            0..=4 => self.line(format!("t.insert({key})")),
            5 | 6 => self.line(format!("t.remove({key})")),
            7 | 8 => self.line(format!("t.rotate_at({key}, {left})")),
            9 => self.line(format!("t.promote({key})")),
            10 => self.line("t = StTree::empty()"),
            11 => self.observe("t.walk()"),
            // rotations through a link to the root, to a field of a node, and to a variable that owns the subtree
            12 => self.line(format!("t.rot_root({left})")),
            13 | 14 => self.line(format!("t.rot_child({left}, {of_left}, {key})")),
            _ => self.line(format!("t.rot_detached({left}, {key})")),
        }
    }

    /// A value with a link to itself (or to its own field, or in an object it owns) is moved out of the storage
    /// the link points to. `clear`: the link is cleared first; otherwise the check of the move must fail.
    fn self_link(&mut self, clear: bool) {
        let v = self.value();
        let shape = ["st_self_heap", "st_self_inner", "st_self_ret", "st_self_field"][self.rng.below(4)];
        self.observe(format!("{shape}({v}, {clear})"));
    }

    /// Objects that own others through a growable array, one of which is linked from outside and links back, are
    /// destroyed. `clear`: the outside link is cleared first; otherwise the check of the destruction must fail.
    fn owned_array(&mut self, clear: bool) {
        let v = self.value();
        let shape = ["st_bag", "st_kids"][self.rng.below(2)];
        self.observe(format!("{shape}({v}, {clear})"));
    }

    /// A write that breaks an invariant of a list or of the tree.
    fn breaker(&mut self) {
        let (l, other) = self.lists();
        let (v, key) = (self.value(), self.value() * 2);
        let left = self.rng.chance(50);
        match self.rng.below(23) {
            // two lists share a tail; a tail that is not the last node; a tail without a head
            0 => self.line(format!("{l}.bk_share_tail(&mut {other})")),
            1 => self.line(format!("{l}.bk_stale_tail()")),
            2 => self.line(format!("{l}.bk_drop_head()")),
            // `prev` links that do not mirror `next`: into the other list, to a removed node
            3 => self.line(format!("{l}.bk_cross_prev(&mut {other})")),
            4 => self.line(format!("if some(n) = {l}.find({v}) {{ {l}.bk_remove(n) }}")),
            5 => self.observe(format!("({l}.bk_pop_back() else 0)")),
            // a node handled by the list it is not in; a splice that leaves the old tail behind
            6 => self.line(format!("if some(n) = {l}.find({v}) {{ {other}.remove(n) }}")),
            7 => self.line(format!("if some(n) = {l}.find({v}) {{ {other}.insert_after(n, {v}) }}")),
            8 => self.line(format!("{l}.bk_append(&mut {other})")),
            // parent links that do not mirror the owners
            9 => self.line(format!("t.bk_remove_key({key})")),
            10 => self.line(format!("t.bk_rotate_at({key}, {left})")),
            11 => self.line(format!("t.bk_parent({key}, {})", v * 2 + 1)),
            12 => self.line("t.bk_drop_root()"),
            13 => self.line("t.bk_graft(&mut u)"),
            // a reversal that stores the wrong chain, or pushes while the list is taken apart; a cursor removal
            // that leaves the tail behind; a foreign tail taken on the path of an empty list
            14 => self.line(format!("{l}.bk_reverse_lose()")),
            15 => self.line(format!("{l}.bk_reverse_push({v})")),
            16 => self.line(format!("if {l}.bk_remove_value({v}) {{ cs = (cs + 1) % 1000 }}")),
            17 => {
                self.line(format!("{l}.clear()"));
                self.line(format!("{l}.bk_sneak(&mut {other})"));
            }
            // writes through a link to an owner slot: a child hoisted with its parent link left behind, a
            // subtree overwritten while a parent link points into it
            18 => self.line(format!("t.bk_hoist({key})")),
            19 => self.line(format!("t.bk_overwrite({key})")),
            20 => self.owned_array(false),
            _ => self.self_link(false),
        }
    }

    fn op(&mut self) {
        if self.rng.chance(self.break_percent) {
            if self.calls && self.rng.chance(across_calls::BREAKER_SHARE) {
                self.call_breaker()
            } else {
                self.breaker()
            }
        } else if self.calls && self.rng.chance(across_calls::SHARE) {
            self.call_op()
        } else if self.rng.chance(5) {
            self.self_link(true)
        } else if self.rng.chance(4) {
            self.owned_array(true)
        } else if self.rng.chance(60) {
            self.list_op()
        } else {
            self.tree_op()
        }
    }
}

/// The scenario functions `st_run1`, .. of the program with the given seed: one or two in `mix.percent` of the
/// programs, none in the others; `mix.keyed_percent` of them on the keyed structures ([`keyed`]), of the others
/// `mix.array_percent` on the structures with arrays of owners ([`owned_arrays`]) and the rest on the lists and
/// the search tree — `mix.call_percent` of these two kinds with objects that are taken out and put back across
/// calls ([`across_calls`]). Each of their operations breaks an invariant with probability `mix.break_percent`.
pub(super) fn scenarios(seed: u64, mix: Mix) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x57);
    // streams of their own, so that the scenarios on lists and trees of a seed do not depend on the choices
    let mut family = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x4B);
    let mut shape = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x43);
    let count = if rng.chance(mix.percent) { rng.range(1, 2) } else { 0 };
    (1..=count)
        .map(|n| {
            let stream = Rng::new(rng.next_u64());
            let arrays = family.chance(mix.array_percent);
            let (keyed, calls) = (shape.chance(mix.keyed_percent), shape.chance(mix.call_percent));
            if keyed {
                keyed::scenario(stream, mix, n)
            } else if arrays {
                owned_arrays::scenario(stream, calls, mix.break_percent, n)
            } else {
                scenario(stream, calls, mix.break_percent, n)
            }
        })
        .collect()
}

/// The function `i32 st_run<n>()` of one scenario.
fn scenario(rng: Rng, calls: bool, break_percent: usize, n: usize) -> Vec<String> {
    let mut s = Scenario { rng, script: Script::body(), break_percent, calls };
    s.line("mut i32 cs = 0");
    // the declaration order decides the order of destruction at the end of the scope
    let mut decls = ["mut a := StL::empty()", "mut b := StL::empty()", "mut t := StTree::empty()"];
    decls.rotate_left(s.rng.below(3));
    for decl in decls {
        s.line(decl);
    }
    // a second tree, which only grafts use (of a breaker, and of a subtree that was held across calls)
    s.line("mut u := StTree::empty()");
    if calls {
        s.declare_held();
    }
    let (list_len, tree_len) = (s.rng.range(1, 4), s.rng.range(2, 8));
    s.line(format!("for i in 0..{list_len} {{ a.push_back(i); b.push_front(i + 2) }}"));
    s.line(format!("for i in 0..{tree_len} {{ t.insert((i * 5) % 16); u.insert(i * 3) }}"));
    for _ in 0..s.rng.range(8, 28) {
        s.op();
    }
    s.observe("a.sum() + b.back() + t.walk() + u.walk()");
    // sometimes a list is consumed by a function, so that it is destroyed there and before the other one
    if s.rng.chance(30) {
        s.observe("st_consume(a)");
    }
    s.line("cs");
    s.script.function(&format!("i32 st_run{n}()"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Scenarios in every program: on the lists and the search tree only, `call_percent` of them with the shapes
    /// across calls.
    fn mix(call_percent: usize, break_percent: usize) -> Mix {
        Mix { percent: 100, array_percent: 0, keyed_percent: 0, bucketed_percent: 0, unique_percent: 0, owning_percent: 0, call_percent, break_percent, tasks: false }
    }

    #[test]
    fn scenarios_without_breaks_call_no_breaker() {
        for seed in 0..100 {
            for line in scenarios(seed, mix(50, 0)).concat() {
                let moved_linked = (line.contains("st_self_") || line.contains("st_bag(") || line.contains("st_kids("))
                    && line.contains(", false)");
                assert!(!line.contains("bk_") && !moved_linked, "seed {seed}: `{line}`");
            }
        }
    }

    #[test]
    fn every_breaker_is_generated() {
        let sample = (0..300).flat_map(|seed| scenarios(seed, mix(50, 30)).concat()).collect::<Vec<_>>().join("\n");
        for breaker in [
            ".bk_share_tail(&mut ",
            ".bk_stale_tail()",
            ".bk_drop_head()",
            ".bk_cross_prev(&mut ",
            ".bk_remove(n)",
            ".bk_pop_back()",
            ".bk_append(&mut ",
            "t.bk_remove_key(4)",
            "t.bk_rotate_at(",
            ", false)",
            "t.bk_parent(",
            "t.bk_drop_root()",
            "t.bk_graft(&mut u)",
            ".bk_reverse_lose()",
            ".bk_reverse_push(",
            ".bk_remove_value(",
            ".bk_sneak(&mut ",
            "t.bk_hoist(",
            "t.bk_overwrite(",
            "st_self_heap(",
            "st_self_inner(",
            "st_self_ret(",
            "st_self_field(",
            "st_bag(",
            "st_kids(",
            ".bk_take_back()",
            "hsub = t.bk_take_sub(",
            "t.bk_hold_wipe(",
            "t.bk_hold_call(",
            "st_t_bk_keep(x, &mut t)",
            "t.bk_rehang(",
        ] {
            assert!(sample.contains(breaker), "no `{breaker}` in the sample");
        }
        // the helpers define what the scenarios call
        for name in ["bk_share_tail", "bk_stale_tail", "bk_drop_head", "bk_cross_prev", "bk_remove", "bk_pop_back"]
            .iter()
            .chain(&["bk_append", "bk_parent", "bk_drop_root", "bk_graft", "st_consume"])
            .chain(&["bk_remove_key", "bk_unlink", "bk_rotate_at", "st_rot_left_bk", "st_rot_right_bk"])
            .chain(&["bk_reverse_lose", "bk_reverse_push", "bk_remove_value", "bk_sneak", "bk_hoist", "bk_overwrite"])
            .chain(&["bk_take_back", "bk_take_sub", "bk_hold_wipe", "bk_hold_call", "st_t_bk_keep", "bk_rehang"])
        {
            assert!(STRUCTURE_HELPERS.contains(&format!("{name}(")), "`{name}` is not declared");
        }
    }

    #[test]
    fn every_new_operation_is_generated() {
        let sample = (0..300).flat_map(|seed| scenarios(seed, mix(50, 0)).concat()).collect::<Vec<_>>().join("\n");
        for op in [
            ".reverse()",
            ".reverse_lazy()",
            ".remove_value(",
            ".bump()",
            ".first_or(",
            ".ensure_head(",
            "t.rot_root(",
            "t.rot_child(",
            "t.rot_detached(",
            "st_self_heap(",
            "st_self_inner(",
            "st_self_ret(",
            "st_self_field(",
            "st_bag(",
            "st_kids(",
            ".take_front()",
            ".put_back(x)",
            ".put_front(x)",
            "st_n_set(",
            "st_n_peek(",
            ".roll(",
            "st_l_carry(",
            "t.hold_nop(",
            "t.hold_weigh(",
            "t.hold_touch(",
            "t.hold_put(",
            "t.regraft(",
            "t.take_sub(",
            ".graft_sub(x)",
            "st_t_weigh(s)",
        ] {
            assert!(sample.contains(op), "no `{op}` in the sample");
        }
    }

    #[test]
    fn a_program_declares_the_optional_parts_it_calls() {
        let line = |text: &str| vec![vec![text.to_string()]];
        let has = |items: &[String], text: &str| items.iter().any(|l| l.contains(text));
        let plain = items(&line("mut a := StL::empty()"), &[]);
        assert!(has(&plain, "u0 mut.push_back(") && !has(&plain, "mut.reverse(") && !has(&plain, "struct StS"));
        assert!(!has(&plain, "struct StT(") && !has(&plain, "struct StK(") && !has(&plain, "st_consume("));
        assert!(plain.iter().all(|l| !l.trim_start().starts_with("//")));
        let reversing = items(&line("mut a := StL::empty(); a.reverse()"), &[]);
        assert!(has(&reversing, "u0 mut.reverse(") && !has(&reversing, "bk_reverse_lose"));
        // a part with several names: the function a breaker calls, the struct of the self-linked values
        let hoisting = items(&line("mut t := StTree::empty(); t.bk_hoist(4)"), &[]);
        assert!(has(&hoisting, "u0 st_hoist(") && has(&hoisting, "u0 mut.bk_hoist(") && !has(&hoisting, "u0 st_put("));
        let moving = items(&line("cs = (cs + st_self_ret(1, true)) % 1000"), &[]);
        assert!(has(&moving, "struct StS(") && has(&moving, "StS st_self_make(") && !has(&moving, "st_self_heap("));
        // every optional function can be asked for
        for scenario in (0..200).map(|seed| scenarios(seed, mix(0, 30))) {
            let declared = items(&scenario, &[]).join("\n");
            for l in scenario.concat() {
                for name in ["reverse", "bk_sneak", "rot_detached", "st_self_field", "bk_overwrite", "st_bag", "st_kids"] {
                    assert!(!l.contains(&format!("{name}(")) || declared.contains(&format!(" {name}(")) || declared.contains(&format!(".{name}(")), "`{name}` is called but not declared");
                }
            }
        }
    }

    /// Whether the line of `structures.oof` is the head of the function or method `name`.
    fn declares(line: &str, name: &str) -> bool {
        let words: Vec<&str> = line.split_whitespace().collect();
        let statement = ["if", "while", "for", "discard", "return", "mut", "else"];
        let heads = [format!("{name}("), format!("mut.{name}("), format!(".{name}(")];
        !line.contains(" = ")
            && !line.contains(":=")
            && words.first().is_some_and(|first| !statement.contains(first))
            && words.iter().skip(1).any(|word| heads.iter().any(|head| word.starts_with(head)))
    }

    /// The names in front of the `(` of the line: what it calls (or declares).
    fn callees(line: &str) -> impl Iterator<Item = &str> {
        let name = |at: usize| {
            let before = line[..at].trim_end_matches(|c: char| c.is_alphanumeric() || c == '_');
            &line[before.len()..at]
        };
        line.match_indices('(').map(move |(at, _)| name(at)).filter(|name| !name.is_empty())
    }

    #[test]
    fn a_program_declares_what_its_scenarios_and_their_helpers_call() {
        let all = Mix { percent: 100, array_percent: 40, keyed_percent: 25, bucketed_percent: 30, unique_percent: 20, owning_percent: 0, call_percent: 60, break_percent: 30, tasks: true };
        assert!(declares("    ?*mut StT mut.take_sub(i32 key) {", "take_sub") && declares("u0 st_nop() {}", "st_nop"));
        assert!(!declares("        if look { v = st_n_peek(&*node) } else { st_nop() }", "st_nop"));
        for seed in 0..400 {
            let scenario = scenarios(seed, all);
            let lines = items(&scenario, &decoys(seed, 50, &scenario));
            let text = lines.join("\n");
            assert_eq!(text.matches('{').count(), text.matches('}').count(), "seed {seed}");
            for callee in scenario.concat().iter().chain(&lines).flat_map(|line| callees(line)) {
                let optional = STRUCTURE_HELPERS.lines().any(|l| declares(l, callee));
                assert!(
                    !optional || lines.iter().any(|l| declares(l, callee)),
                    "seed {seed}: `{callee}` is called but not declared"
                );
            }
        }
    }

    #[test]
    fn breakers_and_decoys_are_declared_only_on_purpose() {
        let legal = Mix { percent: 100, array_percent: 40, keyed_percent: 25, bucketed_percent: 30, unique_percent: 20, owning_percent: 0, call_percent: 60, break_percent: 0, tasks: true };
        let mut with_decoys = 0;
        for seed in 0..300 {
            let scenario = scenarios(seed, legal);
            let plain = items(&scenario, &[]).join("\n");
            // (an implicit destructor is `pub` by the rules of the language, not a decoy)
            let exported = |l: &str| l.contains("pub ") && !l.trim_start().starts_with("@implicit pub u0 drop(");
            assert!(!plain.contains("bk_") && !plain.lines().any(exported), "seed {seed}");
            let chosen = decoys(seed, 40, &scenario);
            let lines = items(&scenario, &chosen);
            assert_eq!(lines.iter().filter(|l| l.trim_start().starts_with("pub ")).count(), chosen.len());
            assert!(scenario.concat().iter().all(|l| !l.contains("pub_")), "seed {seed}: a decoy is called");
            with_decoys += usize::from(!chosen.is_empty());
        }
        assert!((60..=180).contains(&with_decoys), "{with_decoys} of 300 programs with decoys");
        assert!(decoys(1, 100, &[]).is_empty() && decoys(1, 0, &scenarios(1, legal)).is_empty());
        for (constructor, names) in DECOYS {
            assert!(STRUCTURE_HELPERS.contains(&format!("//? {constructor}\n")), "{constructor}");
            for name in names {
                assert!(STRUCTURE_HELPERS.contains(&format!("//? {name}\n")), "{name}");
            }
        }
    }

    #[test]
    fn the_shapes_across_calls_and_the_keyed_structures_are_off_at_zero() {
        let old = Mix { percent: 100, array_percent: 40, keyed_percent: 0, bucketed_percent: 50, unique_percent: 0, owning_percent: 0, call_percent: 0, break_percent: 10, tasks: false };
        let text = (0..200).flat_map(|seed| scenarios(seed, old).concat()).collect::<Vec<_>>().join("\n");
        for new in ["hsub", "hn ", "take_kid(", "recycle", "st_k_hold", "st_k_carry", "StSched", "StCache", "StBCache", "bk_grab"] {
            assert!(!text.contains(new), "`{new}` without the shapes");
        }
    }
}
