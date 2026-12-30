//! Structures that own their objects through growable arrays (parts of `structures.oof`): an n-ary tree
//! `StKTree` whose nodes own their children in `[*mut StK] kids` and link back with `parent`, a graph `StG` that
//! owns its vertices in `verts` while the edges are arrays of links (`out`, and `inc` as back edges), and a bag
//! `StBag` whose pairs are mirrored with peers that live outside the bag (`pair.peer` / `peer.pair`).
//!
//! A scenario works on one to three of these families. The operations move owners through the arrays in every
//! way an analysis has to follow (`push`, `pop`, `swap_remove`, reads by index, `replace` of an element, a whole
//! array moved or swapped, a push by a helper that only gets a link to the array) and keep the invariants:
//! "the parent link of a node in `q.kids` is `none` or `q`", "no link from outside points into a subtree, a
//! vertex or a pair that is destroyed". A detached subtree lives in the variable `held` across other operations
//! and is put back or dropped; links to vertices live in the array `pins` and are taken out before a vertex dies.
//! In a part of the scenarios the tree also loses and gets children through helpers, across calls
//! ([`super::across_calls`]).
//!
//! Only a random part of the optional operations is used by one scenario (its *repertoire*, of a size that differs
//! from scenario to scenario: none of them, a few, most), so that programs differ in the functions an analysis
//! has to follow, and one operation it cannot follow does not cost every program its invariants.
//!
//! The breakers leave a link behind that the invariant excludes — a parent link to the old or to a wrong node, an
//! edge to a removed vertex, a pinned vertex, the `pair` link of a peer — and, most of the time, destroy its target
//! right away (otherwise a later operation or the end of the scope may).

use super::{Checksum, Scenario, across_calls};
use crate::generator::script::{Script, Writes};
use crate::rng::Rng;

/// The ids of tree nodes are `1..=MAX_NODE`, those of vertices and pairs `0..MAX_SMALL`: small ranges, so that
/// searches often find their object.
const MAX_NODE: usize = 12;
const MAX_SMALL: usize = 7;

/// The optional operations (parts of `structures.oof`) a scenario may have in its repertoire.
const OPTIONAL: [&str; 20] = [
    "find_iter",
    "path_of",
    "adopt_all",
    "swap_kids",
    "replace_child",
    "push_via",
    "cycle_kids",
    "pop_kid",
    "st_k_move",
    "st_k_local",
    "st_k_reset",
    "bfs",
    "remove_last",
    "st_g_pin",
    "st_g_collect",
    "pass",
    "retarget",
    "renew",
    "st_bag_scope",
    "st_peer_free",
];

/// Optional operations that are statements of the scenario itself: `swap` of the two trees or bags, and the
/// subtree in `held` taken out with `replace` (instead of a move out of the variable).
const STATEMENTS: [&str; 3] = ["swap_trees", "swap_bags", "replace_held"];

/// The probabilities, in percent, that an optional operation is in the repertoire of a scenario: one of them per
/// scenario.
const REPERTOIRE_PERCENTS: [usize; 4] = [0, 10, 30, 60];

#[derive(Clone, Copy, PartialEq)]
enum Family {
    Tree,
    Graph,
    Bag,
}

/// One scenario on structures with arrays of owners.
pub(super) struct Arrays {
    base: Scenario,
    families: Vec<Family>,
    repertoire: Vec<&'static str>,
}

impl Writes for Arrays {
    fn script(&mut self) -> &mut Script {
        &mut self.base.script
    }
}

impl Checksum for Arrays {}

impl Arrays {
    fn new(mut rng: Rng, calls: bool, break_percent: usize) -> Arrays {
        let mut families = Vec::new();
        for (family, percent) in [(Family::Tree, 65), (Family::Graph, 40), (Family::Bag, 35)] {
            if rng.chance(percent) {
                families.push(family);
            }
        }
        if families.is_empty() {
            families.push(Family::Tree);
        }
        let percent = *rng.pick(&REPERTOIRE_PERCENTS);
        let repertoire = OPTIONAL.into_iter().chain(STATEMENTS).filter(|_| rng.chance(percent)).collect();
        Arrays { base: Scenario { rng, script: Script::body(), break_percent, calls }, families, repertoire }
    }

    fn has(&self, optional: &str) -> bool {
        self.repertoire.contains(&optional)
    }

    pub(super) fn below(&mut self, n: usize) -> usize {
        self.base.rng.below(n)
    }

    pub(super) fn chance(&mut self, percent: usize) -> bool {
        self.base.rng.chance(percent)
    }

    /// The two trees in a random order, each with the id of its root.
    pub(super) fn trees(&mut self) -> ((&'static str, usize), (&'static str, usize)) {
        if self.chance(65) { (("k", 1), ("k2", 2)) } else { (("k2", 2), ("k", 1)) }
    }

    pub(super) fn node(&mut self) -> usize {
        1 + self.below(MAX_NODE)
    }

    /// The id of a node near the root: one that often has children.
    pub(super) fn inner_node(&mut self) -> usize {
        1 + self.below(MAX_NODE / 2)
    }

    fn small(&mut self) -> usize {
        self.below(MAX_SMALL)
    }

    /// The two bags in a random order, and one of the peers.
    fn bags(&mut self) -> (&'static str, &'static str, &'static str) {
        let peer = if self.chance(50) { "p1" } else { "p2" };
        if self.chance(65) { ("bag", "bag2", peer) } else { ("bag2", "bag", peer) }
    }

    /// Adds nodes below the root of the tree `t` (a new tree, most of the time).
    fn refill(&mut self, t: &str) {
        if self.chance(80) {
            let (n, step) = (self.base.rng.range(4, 9), self.base.rng.range(2, 3));
            self.line(format!(
                "for i in 3..{n} {{ discard {t}.add(i / {step}, i); discard {t}.add(i % {step} + 1, i + 4) }}"
            ));
        }
    }

    /// An operation on a tree that keeps its invariants.
    fn tree_op(&mut self) {
        let ((t, root), (other, _)) = self.trees();
        let (id, at) = (self.node(), self.node());
        match self.below(34) {
            0..=1 => self.line(format!("discard {t}.reparent({id}, {at})")),
            2..=3 => self.line(format!("discard {t}.remove({id})")),
            4 => self.line(format!("discard {t}.merge({id}, {at})")),
            5 => self.observe(format!("{t}.hash()")),
            // a detached subtree in a variable: taken out, looked at, put back (into either tree), dropped
            6..=8 => self.line(format!("if held == none {{ held = {t}.detach({id}) }}")),
            9 if self.has("replace_held") => {
                self.line(format!("if some(sub) = replace(&mut held, none) {{ discard {t}.attach({at}, sub) }}"))
            }
            9..=10 => {
                self.line(format!("if some(sub) = held {{ discard {t}.attach({at}, sub) }}"));
                self.line("held = none");
            }
            11 => self.line("held = none"),
            12 => self.line("if some(h) = &held { cs = (cs + h.hash()) % 1000 }"),
            // the whole tree is destroyed
            13 => {
                self.line(format!("{t} = StKTree::create({root})"));
                self.refill(t);
            }
            14 if self.has("swap_trees") => self.line("swap(&mut k, &mut k2)"),
            15 if self.has("st_k_reset") => {
                self.line(format!("st_k_reset(&mut {t}, {root})"));
                self.refill(t);
            }
            16 if self.has("find_iter") => self.observe(format!("{t}.find_iter({id})")),
            17 if self.has("path_of") => self.observe(format!("{t}.path_of({id})")),
            // whole arrays of children moved and swapped, with the parent links fixed afterwards
            18 if self.has("adopt_all") => self.line(format!("discard {t}.adopt_all({id}, {at})")),
            19 if self.has("swap_kids") => self.line(format!("discard {t}.swap_kids({id}, {at})")),
            // elements replaced, pushed through a link to the array, taken out and pushed again, popped
            20 if self.has("replace_child") => self.line(format!("discard {t}.replace_child({at}, {id})")),
            21..=22 if self.has("push_via") => self.line(format!("discard {t}.push_via({at}, {id})")),
            23 if self.has("cycle_kids") => self.line(format!("{t}.cycle_kids({at})")),
            24 if self.has("pop_kid") => self.observe(format!("{t}.pop_kid({at})")),
            25..=26 if self.has("st_k_move") => {
                self.line(format!("discard st_k_move(&mut {t}, &mut {other}, {id}, {at})"))
            }
            // a detached subtree in a free array while its tree is destroyed
            27 if self.has("st_k_local") => {
                self.observe(format!("st_k_local(&mut {t}, {id})"));
                self.refill(t);
            }
            _ => self.line(format!("discard {t}.add({at}, {id})")),
        }
    }

    /// Destroys the node `wrong` of the tree `t` (with its subtree) or the whole tree — or, rarely, nothing: then
    /// a later operation or the end of the scope finds the link a breaker left behind.
    pub(super) fn destroy(&mut self, t: &str, root: usize, wrong: usize) {
        match self.below(8) {
            0..=3 => self.line(format!("discard {t}.remove({wrong})")),
            4 => self.line(format!("st_k_reset(&mut {t}, {root})")),
            5 => self.line(format!("{t} = StKTree::create({root})")),
            _ => {}
        }
    }

    /// A write that leaves a parent link behind which does not mirror the arrays of children, and (most of the
    /// time) the destruction of the node it points to.
    fn tree_breaker(&mut self) {
        let ((t, root), _) = self.trees();
        let (id, at, wrong) = (self.node(), self.node(), self.node());
        match self.below(9) {
            // a detached subtree in a variable keeps the link to its old parent, which is destroyed (by an
            // operation of the caller or inside a function it calls)
            0..=1 => {
                self.line(format!("if held == none {{ held = {t}.bk_detach({id}) }}"));
                self.destroy(t, root, wrong);
            }
            // a child in one node's array with the parent link to another node
            2 => {
                self.line(format!("discard {t}.bk_reparent({id}, {at}, {wrong})"));
                self.destroy(t, root, wrong);
            }
            // a whole array of children moved or swapped, the parent links still point to the old holders
            3 => {
                self.line(format!("discard {t}.bk_take_kids({id}, {at})"));
                self.destroy(t, root, id);
            }
            4 => {
                self.line(format!("discard {t}.bk_swap_kids({id}, {at})"));
                self.destroy(t, root, id);
            }
            // an element replaced by, or pushed through a link to the array as, a node whose parent link points
            // elsewhere
            5 => {
                self.line(format!("discard {t}.bk_replace_child({at}, {id}, {wrong})"));
                self.destroy(t, root, wrong);
            }
            6 => {
                self.line(format!("discard {t}.bk_push_via({at}, {id}, {wrong})"));
                self.destroy(t, root, wrong);
            }
            // a subtree in a free array, or in the variable, with a parent link into the tree that is destroyed
            7 => self.observe(format!("st_k_bk_local(&mut {t}, {id})")),
            _ => {
                self.line(format!("if held == none {{ held = {t}.detach({id}) }}"));
                self.line(format!("if some(h) = &mut held {{ st_k_bk_aim(h, &mut {t}, {wrong}) }}"));
                self.destroy(t, root, wrong);
            }
        }
    }

    /// Takes the links to vertices out of `pins`: before a vertex is destroyed.
    fn unpin(&mut self) {
        self.observe("st_g_unpin(&mut pins)");
    }

    /// An operation on the graph that keeps its invariants.
    fn graph_op(&mut self) {
        let (v, w) = (self.small(), self.small());
        match self.below(22) {
            0..=1 => self.line(format!("g.add_vertex({v})")),
            2..=3 => self.line(format!("discard g.remove_edge({v}, {w})")),
            4..=5 => {
                self.unpin();
                self.line(format!("discard g.remove_vertex({v})"));
            }
            6 => self.observe("g.hash()"),
            7 => {
                self.unpin();
                self.line("g = StG::empty()");
            }
            8 => self.unpin(),
            9 if self.has("bfs") => self.observe(format!("g.bfs({v})")),
            10 if self.has("remove_last") => {
                self.unpin();
                self.line("discard g.remove_last()");
            }
            // links to vertices in an array of the scenario, and in a local array of a function
            11..=13 if self.has("st_g_pin") => self.line(format!("st_g_pin(&mut pins, &mut g, {v})")),
            14 if self.has("st_g_collect") => self.observe(format!("st_g_collect(&mut g, {v})")),
            _ => self.line(format!("discard g.add_edge({v}, {w})")),
        }
    }

    /// A vertex destroyed while an edge or a pinned link still points to it.
    fn graph_breaker(&mut self) {
        let v = self.small();
        match self.below(7) {
            0..=1 => self.line(format!("discard g.bk_remove_vertex({v})")),
            2 => self.line(format!("discard g.bk_remove_source({v})")),
            3 => {
                self.line(format!("st_g_pin(&mut pins, &mut g, {v})"));
                self.line(format!("discard g.remove_vertex({v})"));
            }
            4 => {
                self.line(format!("st_g_pin(&mut pins, &mut g, {v})"));
                self.line("g = StG::empty()");
            }
            5 => self.observe(format!("st_g_bk_collect(&mut g, {v})")),
            // a second vertex with the id `v` and an edge to it: the removal by id unlinks an edge to the other one
            _ => {
                let from = self.small();
                self.line(format!("discard g.bk_twin({v}, {from})"));
                self.line(format!("discard g.remove_vertex({v})"));
            }
        }
    }

    /// An operation on a bag and a peer that keeps `pair.peer` and `peer.pair` mirrored.
    fn bag_op(&mut self) {
        let (bag, other, peer) = self.bags();
        let id = self.small();
        match self.below(22) {
            0..=1 => self.line(format!("{bag}.add_single({id})")),
            2..=4 => self.line(format!("discard {bag}.unpair({id})")),
            5 => self.line(format!("{bag}.clear()")),
            6..=7 => self.observe(format!("{bag}.hash() + st_peer_hash(&*{peer})")),
            // the bag is destroyed after its pairs were unlinked from their peers
            8 => {
                self.line(format!("{bag}.clear()"));
                self.line(format!("{bag} = StBag::empty()"));
            }
            9 if self.has("swap_bags") => self.line("swap(&mut bag, &mut bag2)"),
            10..=11 if self.has("pass") => self.line(format!("discard {bag}.pass(&mut {other}, {id})")),
            12..=13 if self.has("retarget") => self.line(format!("discard {bag}.retarget(&mut *{peer}, {id})")),
            14 if self.has("renew") => self.line(format!("discard {bag}.renew({id})")),
            15 if self.has("st_bag_scope") => self.observe(format!("st_bag_scope(&mut *{peer}, {id})")),
            // the peer is destroyed after its pair was unlinked from it
            16 if self.has("st_peer_free") => {
                self.line(format!("st_peer_free(&mut *{peer})"));
                self.line(format!("{peer} = new StPeer({id}, none)"));
            }
            _ => self.line(format!("discard {bag}.add(&mut *{peer}, {id})")),
        }
    }

    /// A pair or a peer destroyed while the other one still links to it.
    fn bag_breaker(&mut self) {
        let (bag, _, peer) = self.bags();
        let id = self.small();
        match self.below(7) {
            0 => self.line(format!("discard {bag}.bk_drop()")),
            1 => self.line(format!("discard {bag}.bk_unpair({id})")),
            2 => self.line(format!("discard {bag}.bk_renew({id})")),
            3..=4 => self.observe(format!("st_bag_bk_scope(&mut *{peer}, {id})")),
            5 => self.line(format!("{bag} = StBag::empty()")),
            _ => self.line(format!("{peer} = new StPeer({id}, none)")),
        }
    }

    fn op(&mut self) {
        let family = *self.base.rng.pick(&self.families);
        let breaks = self.chance(self.base.break_percent);
        let share = if breaks { across_calls::BREAKER_SHARE } else { across_calls::SHARE };
        let across = family == Family::Tree && self.base.calls && self.chance(share);
        match (family, breaks) {
            (Family::Tree, false) if across => self.tree_call_op(),
            (Family::Tree, true) if across => self.tree_call_breaker(),
            (Family::Tree, false) => self.tree_op(),
            (Family::Tree, true) => self.tree_breaker(),
            (Family::Graph, false) => self.graph_op(),
            (Family::Graph, true) => self.graph_breaker(),
            (Family::Bag, false) => self.bag_op(),
            (Family::Bag, true) => self.bag_breaker(),
        }
    }

    /// The declarations of the structures of the scenario's families, in a random order (which decides the order
    /// of their destruction at the end of the scope), and the loops that fill them.
    fn declare(&mut self) {
        let mut decls = Vec::new();
        for family in self.families.clone() {
            decls.extend(match family {
                Family::Tree => {
                    vec!["mut k := StKTree::create(1)", "mut k2 := StKTree::create(2)", "mut ?*mut StK held = none"]
                }
                Family::Graph => vec!["mut g := StG::empty()", "mut pins := new [&mut StV]"],
                Family::Bag => {
                    vec![
                        "mut p1 := new StPeer(1, none)",
                        "mut bag := StBag::empty()",
                        "mut p2 := new StPeer(2, none)",
                        "mut bag2 := StBag::empty()",
                    ]
                }
            });
        }
        let first = self.below(decls.len());
        decls.rotate_left(first);
        if self.chance(50) {
            decls.reverse();
        }
        for decl in decls {
            self.line(decl);
        }
        for family in self.families.clone() {
            let n = self.base.rng.range(3, 7);
            match family {
                Family::Tree => self.line(format!(
                    "for i in 2..{} {{ discard k.add(i / 2, i); discard k2.add(i / 3 + 2, i + 1) }}",
                    n + 4
                )),
                Family::Graph => {
                    self.line(format!("for i in 0..{n} {{ g.add_vertex(i) }}"));
                    self.line(format!("for i in 0..{n} {{ discard g.add_edge(i, (i + 1) % {n}); discard g.add_edge(i, (i * 2) % {n}) }}"));
                }
                Family::Bag => {
                    self.line(format!("for i in 0..{} {{ bag.add_single(i); bag2.add_single(i + 3) }}", n - 2))
                }
            }
        }
    }

    /// The final values, and the links between the structures and the variables beside them taken out; then some
    /// of the structures are consumed by a function, so that they are destroyed there and before the others. A
    /// scenario with breakers sometimes leaves the links in place: what is consumed is then destroyed under them
    /// (what lives to the end of the scope is destroyed together with the variables that link to it).
    fn finish(&mut self) {
        let tidy = !self.chance(self.base.break_percent);
        for family in self.families.clone() {
            match family {
                Family::Tree => self.observe("k.hash() + k2.hash()"),
                Family::Graph => {
                    if tidy {
                        self.unpin();
                    }
                    self.observe("g.hash()");
                }
                Family::Bag => {
                    self.observe("bag.hash() + bag2.hash() + st_peer_hash(&*p1) + st_peer_hash(&*p2)");
                    if tidy {
                        self.line("bag.clear()");
                        self.line("bag2.clear()");
                    }
                }
            }
        }
        for family in self.families.clone() {
            if self.chance(35) {
                self.observe(match family {
                    Family::Tree => "st_k_eat(k)",
                    Family::Graph => "st_g_eat(g)",
                    Family::Bag => "st_bag_eat(bag)",
                });
            }
        }
    }
}

/// The function `i32 st_run<n>()` of one scenario on structures with arrays of owners.
pub(super) fn scenario(rng: Rng, calls: bool, break_percent: usize, n: usize) -> Vec<String> {
    let mut s = Arrays::new(rng, calls, break_percent);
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
        (0..600).map(|seed| scenario(Rng::new(seed), seed % 3 == 0, break_percent, 1)).collect()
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
        let text = scenarios.concat().join("\n");
        let operations = ["add", "reparent", "remove", "merge", "detach", "attach", "add_vertex", "add_edge"]
            .iter()
            .chain(&["remove_edge", "remove_vertex", "st_g_unpin", "add_single", "unpair", "clear", "st_peer_hash"])
            .chain(&["st_k_eat", "st_g_eat", "st_bag_eat"])
            .chain(&["recycle", "take_kid", "adopt_kid", "st_k_hold", "st_k_carry"])
            .chain(&OPTIONAL);
        let breakers = ["bk_detach", "bk_reparent", "bk_take_kids", "bk_swap_kids", "bk_replace_child", "bk_push_via"]
            .iter()
            .chain(&["st_k_bk_local", "st_k_bk_aim", "bk_remove_vertex", "bk_remove_source", "st_g_bk_collect"])
            .chain(&["bk_drop", "bk_unpair", "bk_renew", "st_bag_bk_scope", "bk_twin"])
            .chain(&["bk_grab_kid", "bk_grab_wipe", "st_k_bk_hold", "st_k_bk_keep", "bk_move_kid", "bk_kids_local"]);
        for name in operations.chain(breakers) {
            let call = format!("{name}(");
            assert!(text.contains(&call), "no `{call}` in the sample");
            assert!(
                STRUCTURE_HELPERS.contains(&format!(" {call}")) || STRUCTURE_HELPERS.contains(&format!(".{call}")),
                "`{name}` is not declared"
            );
            // a program that calls it declares it
            let caller = scenarios.iter().find(|s| s.iter().any(|l| l.contains(&call))).expect("a caller");
            let declared = items(std::slice::from_ref(caller), &[]).join("\n");
            assert!(
                declared.contains(&format!(" {call}")) || declared.contains(&format!(".{call}")),
                "`{name}` is called but not declared"
            );
        }
        for statement in
            ["swap(&mut k, &mut k2)", "swap(&mut bag, &mut bag2)", "= replace(&mut held, none)", "= held {"]
        {
            assert!(text.contains(statement), "no `{statement}` in the sample");
        }
    }

    #[test]
    fn a_program_declares_only_the_families_and_parts_it_uses() {
        let has = |items: &[String], text: &str| items.iter().any(|l| l.contains(text));
        let tree = items(&[vec!["mut k := StKTree::create(1)".to_string()]], &[]);
        assert!(has(&tree, "struct StK(") && has(&tree, "mut.detach(") && !has(&tree, "mut.swap_kids("));
        assert!(!has(&tree, "struct StV(") && !has(&tree, "struct StPair(") && !has(&tree, "struct StN("));
        let graph =
            items(&[vec!["mut g := StG::empty()".to_string(), "st_g_pin(&mut pins, &mut g, 1)".to_string()]], &[]);
        assert!(has(&graph, "struct StV(") && has(&graph, "u0 st_g_pin(") && !has(&graph, "st_g_collect("));
        assert!(!has(&graph, "struct StK(") && !has(&graph, "bk_remove_vertex"));
        // the breaker in a free array needs the detach that leaves the parent link
        let local =
            items(&[vec!["mut k := StKTree::create(1)".to_string(), "st_k_bk_local(&mut k, 3)".to_string()]], &[]);
        assert!(has(&local, "mut.bk_detach(") && has(&local, "i32 st_k_bk_local(") && !has(&local, "i32 st_k_local("));
        // the braces of the declared items balance
        for scenario in sample(30).iter().take(60) {
            let text = items(std::slice::from_ref(scenario), &[]).join("\n");
            assert_eq!(text.matches('{').count(), text.matches('}').count());
        }
    }
}
