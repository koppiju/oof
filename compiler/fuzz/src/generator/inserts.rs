//! Linked structures built by insert functions and constructors: rings `FlR` own their nodes `FlN` in a growable
//! array (and one in an optional owner), and keep links to them (`last`, the nodes' `peer`).
//!
//! The scenarios aim at the summaries of functions that create a link to an object of their own and hand both the
//! link and the object to their callers:
//!
//! - **insert functions in both orders** — "link first, then move in" (`fl_link_first`, `fl_adopt` with the node
//!   passed by value, `fl_spare` into an optional owner) and "move in first, then link" (`fl_move_first`);
//! - inserts whose node does *not* end where the link is stored: destroyed in the callee on some paths
//!   (`fl_maybe`), moved into another ring (`fl_cross`), into a global (`fl_stray`), or into a ring found through a
//!   stored link (`fl_found`); and owners moved between rings through a stored link (`fl_shift`);
//! - **constructors returning self-linked values**: by value (`fl_make`), in an optional (`fl_make_opt`), behind an
//!   owner (`fl_make_boxed`);
//! - **optional-returning functions with link payloads**: a struct with a counted link (`fl_pick`), a struct with
//!   an optional link (`fl_last`), a link to a node the function created and inserted (`fl_newest`).
//!
//! Each scenario is a function `i32 fl_runN()` of its own, called from `main`, that builds two rings (declared in
//! either order, one of them possibly by a constructor) and applies a random sequence of inserts, kills (`pop`,
//! overwrites, a replaced ring), exchanges between the rings, and reads through the stored links and the returned
//! payloads — also while a payload is still held. A kill while a link into the victim exists must be caught at run
//! time identically in all modes; a read through a link that a wrongly proven check left dangling is a sanitizer
//! report.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use crate::rng::Rng;

/// The items every program with insert scenarios declares.
pub(super) const INSERT_HELPERS: &[&str] = &[
    "struct FlN(i32 v, ?&mut FlN peer)",
    "struct FlR([*mut FlN] nodes, ?&mut FlN last, ?*mut FlN spare)",
    "struct FlP(i32 k, &mut FlN n)",
    "struct FlQ(i32 k, ?&mut FlN n)",
    "struct FlShelf(?&mut FlR to)",
    "@tls mut ?*mut FlN fl_slot = none",
    "u0 fl_link_first(&mut FlR r, i32 v) {",
    "    mut p := new FlN(v, none)",
    "    link := &mut *p",
    "    link.peer = r.last",
    "    r.last = some(link)",
    "    r.nodes.push(p)",
    "}",
    "u0 fl_move_first(&mut FlR r, i32 v) {",
    "    r.nodes.push(new FlN(v, r.last))",
    "    link := &mut *r.nodes[r.nodes.len - 1]",
    "    r.last = some(link)",
    "}",
    "u0 fl_maybe(&mut FlR r, i32 v) {",
    "    mut p := new FlN(v, none)",
    "    r.last = some(&mut *p)",
    "    if v % 2 == 0 { r.nodes.push(p) }",
    "}",
    "u0 fl_cross(&mut FlR r, &mut FlR o, i32 v) {",
    "    mut p := new FlN(v, none)",
    "    r.last = some(&mut *p)",
    "    o.nodes.push(p)",
    "}",
    "u0 fl_adopt(&mut FlR r, *mut FlN p) {",
    "    r.last = some(&mut *p)",
    "    r.nodes.push(p)",
    "}",
    "u0 fl_spare(&mut FlR r, i32 v) {",
    "    mut p := new FlN(v, r.last)",
    "    r.last = some(&mut *p)",
    "    r.spare = some(p)",
    "}",
    "u0 fl_stray(&mut FlR r, i32 v) {",
    "    mut p := new FlN(v, none)",
    "    r.last = some(&mut *p)",
    "    fl_slot = some(p)",
    "}",
    "u0 fl_found(&mut FlR r, &mut FlShelf sh, i32 v) {",
    "    mut p := new FlN(v, none)",
    "    r.last = some(&mut *p)",
    "    if some(o) = sh.to { o.nodes.push(p) }",
    "}",
    "u0 fl_shift(&mut FlR from, &mut FlShelf sh) {",
    "    if some(o) = sh.to {",
    "        if some(n) = from.nodes.pop() { o.nodes.push(n) }",
    "    }",
    "}",
    "FlR fl_make(i32 n) {",
    "    mut r := FlR(new [*mut FlN], none, none)",
    "    for i in 0..n { fl_link_first(&mut r, i) }",
    "    r",
    "}",
    "?FlR fl_make_opt(i32 n) {",
    "    if n > 3 { return none }",
    "    mut r := FlR(new [*mut FlN], none, none)",
    "    for i in 0..n { fl_move_first(&mut r, i + 20) }",
    "    if n > 1 { fl_spare(&mut r, 29) }",
    "    some(r)",
    "}",
    "*mut FlR fl_make_boxed(i32 n) {",
    "    mut b := new FlR(new [*mut FlN], none, none)",
    "    for i in 0..n { fl_link_first(&mut *b, i + 30) }",
    "    b",
    "}",
    "?FlP fl_pick(&mut FlR r, i32 v) {",
    "    for i in 0..r.nodes.len {",
    "        if r.nodes[i].v == v { return some(FlP(v, &mut *r.nodes[i])) }",
    "    }",
    "    none",
    "}",
    "?FlQ fl_last(&mut FlR r) {",
    "    if r.nodes.len == 0 { return none }",
    "    some(FlQ(1, r.last))",
    "}",
    "?&mut FlN fl_newest(&mut FlR r, i32 v) {",
    "    mut p := new FlN(v, none)",
    "    link := &mut *p",
    "    r.nodes.push(p)",
    "    some(link)",
    "}",
    "i32 fl_sum(&FlR r) {",
    "    mut i32 s = r.nodes.len as i32",
    "    for i in 0..r.nodes.len { s = (s + r.nodes[i].v) % 1000 }",
    "    s",
    "}",
];

const EMPTY_RING: &str = "FlR(new [*mut FlN], none, none)";

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    lines: Vec<String>,
    indent: usize,
    fresh: usize,
}

impl Scenario {
    fn line(&mut self, text: impl AsRef<str>) {
        self.lines.push(format!("{}{}", "    ".repeat(self.indent), text.as_ref()));
    }

    /// Opens a block; without a header a plain one.
    fn open(&mut self, header: impl AsRef<str>) {
        match header.as_ref() {
            "" => self.line("{"),
            header => self.line(format!("{header} {{")),
        }
        self.indent += 1;
    }

    fn close(&mut self) {
        self.indent -= 1;
        self.line("}");
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    /// One of the two rings, and the other one.
    fn rings(&mut self) -> (&'static str, &'static str) {
        if self.rng.chance(50) { ("a", "b") } else { ("b", "a") }
    }

    fn value(&mut self) -> usize {
        self.rng.below(8)
    }

    /// A ring built by a constructor or in place.
    fn declare(&mut self, name: &str) {
        let n = self.rng.range(0, 3);
        match self.rng.below(4) {
            0 => self.line(format!("mut {name} := fl_make({n})")),
            1 => {
                self.line(format!("mut {name} := {EMPTY_RING}"));
                self.line(format!("if some(made) = fl_make_opt({n}) {{ {name} = made }}"));
            }
            _ => self.line(format!("mut {name} := {EMPTY_RING}")),
        }
    }

    /// An insert into the ring `r` (`o`: the other ring).
    fn insert(&mut self, r: &str, o: &str) {
        let v = self.value();
        match self.rng.below(12) {
            0..=2 => self.line(format!("fl_link_first(&mut {r}, {v})")),
            3 | 4 => self.line(format!("fl_move_first(&mut {r}, {v})")),
            5 => self.line(format!("fl_adopt(&mut {r}, new FlN({v}, none))")),
            6 => self.line(format!("fl_spare(&mut {r}, {v})")),
            // an odd value fails in the callee: rarely
            7 => {
                let v = if self.rng.chance(75) { v & !1 } else { v };
                self.line(format!("fl_maybe(&mut {r}, {v})"));
            }
            8 => self.line(format!("fl_cross(&mut {r}, &mut {o}, {v})")),
            9 => self.line(format!("fl_stray(&mut {r}, {v})")),
            10 => {
                self.open("");
                self.line(format!("mut sh := FlShelf(some(&mut {o}))"));
                self.line(format!("fl_found(&mut {r}, &mut sh, {v})"));
                self.close();
            }
            _ => {
                let n = self.fresh("n");
                self.line(format!("if some({n}) = fl_newest(&mut {r}, {v}) {{ {n}.v = ({n}.v + 40) % 1000 }}"));
            }
        }
    }

    /// Removes every stored link into the nodes of both rings: afterwards a node may die alone.
    fn sweep(&mut self) {
        for r in ["a", "b"] {
            self.line(format!("{r}.last = none"));
            self.line(format!("for k in 0..{r}.nodes.len {{ {r}.nodes[k].peer = none }}"));
            self.line(format!("if some(sp) = &mut {r}.spare {{ sp.peer = none }}"));
        }
    }

    /// Destroys or relocates nodes of the ring `r` while links into them may exist.
    fn kill(&mut self, r: &str, o: &str) {
        // mostly after a sweep: a scenario that fails its first kill tests nothing after it
        if self.rng.chance(65) {
            self.sweep();
        }
        let v = self.value();
        match self.rng.below(8) {
            0 | 1 => self.line(format!("if {r}.nodes.len > 0 {{ discard {r}.nodes.pop() }}")),
            2 => self.line(format!("if {r}.nodes.len > 0 {{ {r}.nodes[0] = new FlN({}, none) }}", 100 + v)),
            3 => self.line(format!("{r}.spare = none")),
            4 => {
                let n = self.rng.range(0, 2);
                self.line(format!("{r} = fl_make({n})"));
            }
            5 => self.line(format!("{r} = {EMPTY_RING}")),
            6 => self.line("fl_slot = none"),
            // the owner moves on, the object stays: no link dangles
            _ => {
                self.open("");
                self.line(format!("mut sh := FlShelf(some(&mut {o}))"));
                self.line(format!("fl_shift(&mut {r}, &mut sh)"));
                self.close();
            }
        }
    }

    /// Reads through the links stored in the ring `r`.
    fn read(&mut self, r: &str) {
        self.open(format!("if some(l) = {r}.last"));
        self.line("cs = (cs + l.v) % 1000");
        self.line("if some(p) = l.peer { cs = (cs + p.v) % 1000 }");
        self.close();
        self.line(format!("cs = (cs + fl_sum(&{r})) % 1000"));
    }

    /// A payload with a link returned in an optional, used — sometimes across a kill or an insert.
    fn payload(&mut self, r: &str, o: &str) {
        let v = self.value();
        let h = self.fresh("h");
        let across = self.rng.below(4);
        match self.rng.below(4) {
            0 | 1 => {
                self.open(format!("if some({h}) = fl_pick(&mut {r}, {v})"));
                self.across(across, r, o);
                self.line(format!("cs = (cs + {h}.n.v + {h}.k) % 1000"));
                self.close();
            }
            2 => {
                self.open(format!("if some({h}) = fl_last(&mut {r})"));
                self.across(across, r, o);
                self.line(format!("if some(n) = {h}.n {{ cs = (cs + n.v) % 1000 }}"));
                self.close();
            }
            // kept in a variable until the end of the scenario
            _ => {
                self.line(format!("{h} := fl_pick(&mut {r}, {v})"));
                self.across(across, r, o);
                self.line(format!("if some(x) = &{h} {{ cs = (cs + x.n.v) % 1000 }}"));
            }
        }
    }

    /// What happens while a payload is held: nothing, an insert (which may relocate the array of owners, never
    /// the nodes), or a kill.
    fn across(&mut self, choice: usize, r: &str, o: &str) {
        match choice {
            0 => self.insert(r, o),
            1 => self.kill(r, o),
            _ => {}
        }
    }

    /// Owners move between the rings; the links stay where they are.
    fn exchange(&mut self) {
        match self.rng.below(3) {
            0 => self.line("swap(&mut a, &mut b)"),
            1 => self.line("if a.nodes.len > 0 && b.nodes.len > 0 { swap(&mut a.nodes[0], &mut b.nodes[0]) }"),
            _ => self.line("swap(&mut a.spare, &mut b.spare)"),
        }
    }

    fn op(&mut self) {
        let (r, o) = self.rings();
        match self.rng.below(12) {
            0..=4 => self.insert(r, o),
            5 | 6 => self.kill(r, o),
            7 | 8 => self.payload(r, o),
            9 => self.exchange(),
            _ => self.read(r),
        }
    }
}

/// The scenario functions `fl_run1`, .. of the program with the given seed: one or two in `percent` of the
/// programs, none in the others.
pub(super) fn scenarios(seed: u64, percent: usize) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x2545_F491_4F6C_DD1D));
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    (1..=count).map(|n| scenario(Rng::new(rng.next_u64()), n)).collect()
}

/// The function `i32 fl_run<n>()` of one scenario.
fn scenario(rng: Rng, n: usize) -> Vec<String> {
    let mut s = Scenario { rng, lines: Vec::new(), indent: 1, fresh: 0 };
    s.line("mut i32 cs = 0");
    // the declaration order decides the order of destruction at the end of the scope
    let (first, second) = s.rings();
    s.declare(first);
    s.declare(second);
    if s.rng.chance(30) {
        let boxed = s.rng.range(1, 3);
        s.line(format!("bx := fl_make_boxed({boxed})"));
        s.line("cs = (cs + fl_sum(&*bx)) % 1000");
    }
    for _ in 0..s.rng.range(4, 14) {
        s.op();
    }
    s.read("a");
    s.read("b");
    match s.rng.below(6) {
        // one ring dies before the other, explicitly
        0 => s.line(format!("a = {EMPTY_RING}")),
        1 => s.line(format!("b = {EMPTY_RING}")),
        2 => {
            s.sweep();
            s.line(format!("a = {EMPTY_RING}"));
        }
        _ => {}
    }
    s.line("cs");
    let mut out = vec![format!("i32 fl_run{n}() {{")];
    out.append(&mut s.lines);
    out.push("}".to_string());
    out
}
