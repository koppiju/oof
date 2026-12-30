//! The graph with unique ids `StU` of the keyed scenarios: vertices in an array of owners, found by their id; every
//! vertex with its out-edges and back edges as arrays of links (`[&mut StUV] out, inc`).
//!
//! The legal operations keep what an analysis may prove without annotations: the ids of the vertices of a graph are
//! distinct (`add` looks the id up first), every edge leads to a vertex of the same graph, and the out-edges and the
//! back edges mirror each other. With these facts `st_u_unlink(p.out, id)` removes exactly the edge to the vertex
//! `id`, and `remove` destroys a vertex no edge points to: its destruction needs no check. The operations: `add`,
//! `link`, `unlink`, `remove`, a loop of adds, links and removals in a helper (`st_u_churn`), a search that holds the
//! slice of the edges of a vertex while it pushes their targets onto a local work list (`reach`: the work list is an
//! array of the type of the edges, but nothing links into it), and graphs destroyed with their vertices (reassigned,
//! consumed by `st_u_eat`, at the end of the scope).
//!
//! Each breaker breaks one of the facts and then destroys a vertex that an edge still points to — right away or in
//! the `remove` behind it: a second vertex with an id in use (added without the look-up `bk_twin_unchecked`, after a
//! look-up of the tag `bk_twin_tagged`, by writing the id of another vertex `bk_twin_renamed`, from a second array
//! without the look-up `bk_twin_restored`, by an adder whose look-up has a loop inside its loop and returns nothing
//! `bk_add_nested`, by an adder whose look-up runs a destructor that adds the vertex `st_u_bk_dtor`), an edge without
//! its back edge (`bk_one_sided`), edges taken out by a field several vertices share (`bk_remove_by_tag`), and a
//! vertex moved to another graph with its edges (`st_u_bk_move`). Two more relocate the edges a slice points into:
//! a work list that took their buffer over (`bk_steal`), and edges that grow through the graph while the slice is
//! held (`bk_grow_held`).

use super::super::Checksum;
use super::Keyed;
use crate::generator::script::Writes;

/// Ids are `0..MAX_ID`: a small range, so that ids are often in use.
const MAX_ID: usize = 6;

impl Keyed {
    fn vertex_id(&mut self) -> usize {
        self.below(MAX_ID)
    }

    /// The declaration of the graph `u` and the loop that fills it.
    pub(super) fn declare_unique(&mut self, declare: bool) {
        let head = if declare { "mut u :=" } else { "u =" };
        self.line(format!("{head} StU::empty()"));
        let (n, step) = (self.base.rng.range(1, MAX_ID), self.base.rng.range(1, 3));
        self.line(format!("for i in 0..{n} {{ u.add(i, i % 3); discard u.link(i, (i * {step} + 1) % {n}) }}"));
    }

    /// An operation on the graph that keeps its facts.
    pub(super) fn unique_op(&mut self) {
        let (id, other, tag) = (self.vertex_id(), self.vertex_id(), self.below(3));
        match self.below(18) {
            16 | 17 => self.observe(format!("u.reach({id})")),
            0..=3 => self.line(format!("u.add({id}, {tag})")),
            4..=6 => self.line(format!("discard u.link({id}, {other})")),
            7 | 8 => self.line(format!("discard u.unlink({id}, {other})")),
            9 | 10 => self.line(format!("if u.remove({id}) {{ cs = (cs + 1) % 1000 }}")),
            11 => self.observe(format!("u.degree({id})")),
            12 | 13 => self.observe("u.hash()"),
            14 => {
                let (n, m) = (self.base.rng.range(4, 20), self.base.rng.range(1, 5));
                self.observe(format!("st_u_churn(&mut u, {n}, {m})"));
            }
            // the graph is destroyed with its vertices
            _ => self.declare_unique(false),
        }
    }

    /// A write that breaks a fact about the graph, and the removal after which it fails.
    pub(super) fn unique_breaker(&mut self) {
        let (id, from) = (self.vertex_id(), self.vertex_id());
        let follow = self.base.rng.chance(75);
        match self.below(11) {
            7 => self.observe(format!("u.bk_steal({id}, {from})")),
            8 => self.observe(format!("u.bk_grow_held({id}, {from})")),
            0..=3 => {
                let twin = ["bk_twin_unchecked", "bk_twin_tagged", "bk_twin_renamed", "bk_twin_restored"][self.below(4)];
                self.line(format!("u.{twin}({id}, {from})"));
                if follow {
                    self.line(format!("discard u.remove({id})"));
                }
            }
            // (the adders with a broken look-up are operations of their own: what breaks is their second call)
            9 | 10 => {
                self.line(format!("u.add({from}, 0)"));
                if self.base.rng.chance(50) {
                    // (the vertex is there, and the look-up does not see it)
                    self.line(format!("u.add({id}, 0)"));
                    self.line(format!("u.bk_add_nested({id})"));
                    self.line(format!("discard u.link_last({from})"));
                    self.line(format!("discard u.link({from}, {id})"));
                } else {
                    // (the vertex is not there when the look-up starts: its destructor adds it; the twins are the
                    // last two vertices then, and the first vertex gets an edge to each)
                    self.line(format!("discard u.remove({id})"));
                    self.line(format!("st_u_bk_dtor(&mut u, {id})"));
                    self.line("u.link_tail()");
                }
                self.line(format!("discard u.remove({id})"));
            }
            4 => {
                self.line(format!("u.bk_one_sided({from}, {id})"));
                if follow {
                    self.line(format!("discard u.remove({id})"));
                }
            }
            5 => self.line(format!("discard u.bk_remove_by_tag({id}, {from})")),
            _ => self.observe(format!("st_u_bk_move(&mut u, {id}, {from})")),
        }
    }

    /// The final value of the graph, and sometimes its destruction in a function.
    pub(super) fn finish_unique(&mut self) {
        self.observe("u.hash()");
        if self.base.rng.chance(35) {
            self.observe("st_u_eat(u)");
        }
    }
}
