//! Frozen-storage scenarios: objects whose implicit destructor changes the ownership of storage it reaches through
//! a link it holds: it pops from, pushes to, clears, overwrites or swaps the elements of a growable array, directly
//! or through a callee, or changes a pool in a `@tls` global. The array is the one the object lives in (in a tree on
//! the heap or in a local), a sibling's, or a local that outlives the tree. (A destructor that uses a global holding
//! values of its own type is rejected by the compiler.) While a destruction walks the storage, such
//! a change must stop the program with the frozen check (`F`) in every configuration; a change of storage no
//! destruction walks must run as written. Before the check existed, a walk destroyed values twice or read freed
//! elements, which the sanitizer reports.
//!
//! Joint assignments of elements (`a[i], b[j] = x, y`, also of the same element twice) destroy the old elements after
//! the last write, so the destructors find every element written; so do joint assignments of two arrays and a field
//! with a condition over both (`pair.a, pair.b, pair.n = x, y, 0`), whose old elements change other arrays.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The items every program with frozen-storage scenarios declares.
pub(super) const FROZEN_HELPERS: &[&str] = &[
    "struct FrNode(i32 id, i32 act, [*mut FrNode] kids, ?&mut [*mut FrNode] up)",
    "impl FrNode {",
    "    @implicit pub u0 drop(Self self) {",
    "        io::println(f\"fr drop {self.id}\")",
    "        if some(u) = self.up { fr_act(u, self.act) }",
    "    }",
    "}",
    "@tls mut [[i32]] fr_pool = new [[i32]]",
    "struct FrPair([*mut FrNode] a, [*mut FrNode] b, usize n: n <= a.len && n <= b.len)",
    "[*mut FrNode] fr_row(i32 id, i32 act) {",
    "    mut r := new [*mut FrNode]",
    "    r.push(fr_node(id, act))",
    "    r",
    "}",
    "*mut FrNode fr_node(i32 id, i32 act) { new FrNode(id, act, new [*mut FrNode], none) }",
    "u0 fr_pop(&mut [*mut FrNode] u) { if some(n) = u.pop() { io::println(f\"fr popped {n.id}\") } }",
    "u0 fr_act(&mut [*mut FrNode] u, i32 act) {",
    "    if act == 1 { fr_pop(u) }",
    "    if act == 2 { if some(n) = u.pop() { io::println(f\"fr took {n.id}\") } }",
    "    if act == 3 { u.push(fr_node(90, 0)) }",
    "    if act == 4 { u.clear() }",
    "    if act == 5 && u.len > 0 { u[0] = fr_node(91, 0) }",
    "    if act == 6 && u.len > 1 { swap(&mut u[0], &mut u[1]) }",
    "    if act == 7 { fr_pool.push(new [i32]) }",
    "    if act == 8 { discard fr_pool.pop() }",
    "}",
];

/// The number of actions of `fr_act` (0: none).
const ACTIONS: usize = 9;

/// One scenario being generated: the body of `fr_run<n>`.
struct Scenario {
    rng: Rng,
    script: Script,
    next_id: usize,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

impl Scenario {
    /// A new object with a random action, as an expression.
    fn node(&mut self) -> String {
        self.next_id += 1;
        let act = self.rng.below(ACTIONS);
        format!("fr_node({}, {act})", self.next_id)
    }

    /// A new array of one node with a random action, as an expression.
    fn row(&mut self) -> String {
        self.next_id += 1;
        let act = self.rng.below(ACTIONS);
        format!("fr_row({}, {act})", self.next_id)
    }

    /// One step: grows an array, links an element to an array, or destroys an element while its array lives on.
    fn step(&mut self) {
        let arrays = ["tree.kids", "keep", "local.kids"];
        match self.rng.below(12) {
            0..=2 => {
                let a = arrays[self.rng.below(arrays.len())];
                let n = self.node();
                self.line(format!("{a}.push({n})"));
            }
            3..=5 => {
                // linked to its own array or to another one: the walk of a shorter-lived array may change a
                // longer-lived one, never the other way round (the links would not outlive their targets)
                let (owner, target) = match self.rng.below(6) {
                    0 => ("tree.kids", "tree.kids"),
                    1 => ("tree.kids", "keep"),
                    2 => ("local.kids", "local.kids"),
                    3 => ("local.kids", "keep"),
                    4 => ("keep", "keep"),
                    _ => ("tree.kids", "local.kids"),
                };
                let i = self.rng.below(3);
                self.line(format!("if {owner}.len > {i} {{ {owner}[{i}].up = some(&mut {target}) }}"));
            }
            6 => {
                let a = arrays[self.rng.below(arrays.len())];
                self.line(format!("if some(n) = {a}.pop() {{ cs = cs + n.id }}"));
            }
            7 => {
                let a = arrays[self.rng.below(arrays.len())];
                let n = self.node();
                self.line(format!("if {a}.len > 0 {{ {a}[0] = {n} }}"));
            }
            8 => {
                let i = self.rng.below(3);
                let n = self.node();
                self.line(format!("if tree.kids.len > {i} {{ tree.kids[{i}].kids.push({n}) }}"));
            }
            10 => {
                let which = ["pair.a", "pair.b"][self.rng.below(2)];
                let target = ["keep", "tree.kids"][self.rng.below(2)];
                self.line(format!("if {which}.len > 0 {{ {which}[0].up = some(&mut {target}) }}"));
            }
            11 => {
                // a joint assignment of two arrays and a field with a condition over both: the old arrays are
                // destroyed after the last write, so their elements' destructors find the condition holding
                let (x, y) = (self.row(), self.row());
                self.line(format!("pair.a, pair.b, pair.n = {x}, {y}, 0"));
            }
            _ => {
                // a joint assignment of two elements (of one array or of two, possibly the same element twice): the
                // old elements are destroyed after both are written, and their destructors may change the arrays
                let (a, b) = (arrays[self.rng.below(arrays.len())], arrays[self.rng.below(arrays.len())]);
                let (i, j) = (self.rng.below(2), self.rng.below(2));
                let (x, y) = (self.node(), self.node());
                self.line(format!("if {a}.len > {i} && {b}.len > {j} {{ {a}[{i}], {b}[{j}] = {x}, {y} }}"));
            }
        }
    }
}

/// The items of the frozen-storage scenarios of the program with the given seed: the helpers and one or two
/// scenarios `i32 fr_run<n>()` in `percent` of the programs, nothing in the others.
pub(super) fn scenarios(seed: u64, percent: usize) -> (Vec<String>, usize) {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xF2);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    if count == 0 {
        return (Vec::new(), 0);
    }
    let mut out: Vec<String> = FROZEN_HELPERS.iter().map(|s| s.to_string()).collect();
    for n in 1..=count {
        let mut s = Scenario { rng: Rng::new(rng.next_u64()), script: Script::body(), next_id: 0 };
        s.line("mut cs := 0");
        s.line("mut keep := new [*mut FrNode]");
        s.line("mut local := FrNode(0, 0, new [*mut FrNode], none)");
        s.line("mut tree := fr_node(0, 0)");
        s.line("mut pair := FrPair(fr_row(0, 0), fr_row(0, 0), 0)");
        for _ in 0..s.rng.range(2, 10) {
            s.step();
        }
        s.line(format!("io::println(f\"fr {n} {{cs}} {{tree.kids.len}} {{keep.len}} {{fr_pool.len}}\")"));
        s.line("cs");
        out.extend(s.script.function(&format!("i32 fr_run{n}()")));
    }
    (out, count)
}
