//! Enclosing-storage scenarios: objects whose implicit destructor changes the storage that encloses them, reached
//! through a link to the top of the structure they live in: it replaces an owner one or two levels above the
//! overwritten place, the inline struct around it, the place itself or a sibling, or clears, shrinks or overwrites
//! the growable array the object is an element of. The scenarios overwrite such objects (fields, elements, optionals,
//! inline structs, owners above them) and let them go at the end of the scope.
//!
//! An overwrite destroys the old value after the new one is stored (book: `ownership/lifecycle.md`, "Overwriting"),
//! so the destructor finds the new value in the place; before that order, a destructor that replaced an owner above
//! the place destroyed the old value a second time, which the sanitizer reports. A change of storage a destruction
//! walks stops the program with the frozen check (`F`) instead.
//!
//! Joint assignments (`p, q = x, y`, also of the same place twice and of the fields of a struct with a field
//! condition) store all new values before the first old value is destroyed: a destructor that reads the element the
//! condition proves in bounds, or that replaces the array behind a place still to be written, finds every place
//! written.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The items every program with enclosing-storage scenarios declares. A leaf acts once (`act`), on the top its link
/// reaches; the leaves it creates do nothing, so that destructions end.
pub(super) const ENCLOSING_HELPERS: &[&str] = &[
    "struct EnLeaf(i32 id, i32 act, ?&mut EnTop up)",
    "struct EnHolder(*mut EnLeaf leaf, [*mut EnLeaf] items)",
    "struct EnCur([*mut EnLeaf] items, [*mut EnLeaf] more, usize pos: pos < items.len && pos < more.len)",
    "struct EnTop(i32 n, *mut EnHolder h, EnHolder inl, ?*mut EnLeaf opt, EnCur cur)",
    "impl EnLeaf {",
    "    @implicit pub u0 drop(Self self) {",
    "        io::println(f\"en drop {self.id}\")",
    "        if some(t) = self.up { en_act(t, self.act) }",
    "    }",
    "}",
    "*mut EnLeaf en_leaf(i32 id, i32 act) { new EnLeaf(id, act, none) }",
    "EnHolder en_holder(i32 id) { EnHolder(en_leaf(id, 0), new [*mut EnLeaf]) }",
    "[*mut EnLeaf] en_one(i32 id, i32 act) {",
    "    mut a := new [*mut EnLeaf]",
    "    a.push(en_leaf(id, act))",
    "    a",
    "}",
    "EnCur en_cur(i32 id) {",
    "    a := en_one(id, 0)",
    "    b := en_one(id + 1, 0)",
    "    if a.len == 0 || b.len == 0 { oof \"en_one makes one leaf\"!! }",
    "    EnCur(a, b, 0)",
    "}",
    "u0 en_act(&mut EnTop t, i32 act) {",
    "    t.n += 1",
    "    if act == 1 { t.h = new en_holder(80) }",
    "    if act == 2 { t.h.leaf = en_leaf(81, 0) }",
    "    if act == 3 { t.inl = en_holder(82) }",
    "    if act == 4 { t.h.items.clear() }",
    "    if act == 5 && t.h.items.len > 0 { t.h.items[0] = en_leaf(83, 0) }",
    "    if act == 6 { t.opt = some(en_leaf(84, 0)) }",
    "    if act == 7 { discard t.h.items.pop() }",
    "    if act == 8 { t.inl.leaf = en_leaf(85, 0) }",
    "    if act == 9 { t.n += t.cur.items[t.cur.pos].id + t.cur.more[t.cur.pos].id }",
    "    if act == 10 { t.cur = en_cur(86) }",
    "}",
];

/// The number of actions of `en_act` (0: none).
const ACTIONS: usize = 11;

/// The places of a top `top` that hold a leaf, as written in a scenario.
const LEAVES: &[&str] =
    &["top.h.leaf", "top.inl.leaf", "top.h.items[0]", "top.h.items[1]", "top.cur.items[0]", "top.cur.more[0]"];

/// The leaf places outside the struct with a field condition: a joint assignment may combine them freely (one that
/// writes into a struct with a field condition writes only fields of that struct).
const OUTSIDE: &[&str] = &["top.h.leaf", "top.inl.leaf", "top.h.items[0]", "top.h.items[1]"];

/// One scenario being generated: the body of `en_run<n>`.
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
    /// A new leaf with a random action, as an expression.
    fn leaf(&mut self) -> String {
        self.next_id += 1;
        let act = self.rng.below(ACTIONS);
        format!("en_leaf({}, {act})", self.next_id)
    }

    /// The statement that runs `stmt` on the leaf place `place` if it exists.
    fn guarded(place: &str, stmt: String) -> String {
        match place.strip_suffix(']').and_then(|p| p.rsplit_once('[')) {
            Some((array, i)) => format!("if {array}.len > {i} {{ {stmt} }}"),
            None => stmt,
        }
    }

    /// One step: links a leaf to the top, overwrites a leaf, an owner or an inline struct above leaves, or grows,
    /// shrinks or clears the array of leaves.
    fn step(&mut self) {
        let place = LEAVES[self.rng.below(LEAVES.len())];
        match self.rng.below(11) {
            0..=2 => {
                let stmt = format!("{place}.up = some(&mut *top)");
                self.line(Self::guarded(place, stmt));
            }
            3 => self.line("if some(o) = top.opt { o.up = some(&mut *top) }"),
            4..=5 => {
                let leaf = self.leaf();
                self.line(Self::guarded(place, format!("{place} = {leaf}")));
            }
            6 => {
                let leaf = self.leaf();
                self.line(format!("top.h.items.push({leaf})"));
            }
            7 => {
                self.next_id += 1;
                let id = self.next_id;
                match self.rng.below(3) {
                    0 => self.line(format!("top.h = new en_holder({id})")),
                    1 => self.line(format!("top.inl = en_holder({id})")),
                    _ => {
                        let act = self.rng.below(ACTIONS);
                        self.line(format!("top.opt = some(en_leaf({id}, {act}))"))
                    }
                }
            }
            8 => self.line("if some(l) = top.h.items.pop() { cs = cs + l.id }"),
            9 => self.joint(),
            _ => self.line("top.opt = none"),
        }
    }

    /// A joint assignment: of two leaf places (possibly the same one twice), of the owner above leaves and the
    /// inline struct beside it, or of the arrays (one or both) and the position of the struct with a field
    /// condition.
    fn joint(&mut self) {
        match self.rng.below(4) {
            0 => {
                let (p, q) = (OUTSIDE[self.rng.below(OUTSIDE.len())], OUTSIDE[self.rng.below(OUTSIDE.len())]);
                let (x, y) = (self.leaf(), self.leaf());
                let stmt = Self::guarded(q, format!("{p}, {q} = {x}, {y}"));
                self.line(Self::guarded(p, stmt));
            }
            1 => {
                let p = OUTSIDE[self.rng.below(OUTSIDE.len())];
                let (x, y) = (self.leaf(), self.leaf());
                self.line(Self::guarded(p, format!("{p}, {p} = {x}, {y}")));
            }
            2 => {
                self.next_id += 2;
                let id = self.next_id;
                self.line(format!("top.h, top.inl = new en_holder({}), en_holder({id})", id - 1));
            }
            _ => {
                self.next_id += 1;
                let (id, act) = (self.next_id, self.rng.below(ACTIONS));
                self.line(format!("a{id} := en_one({id}, {act})"));
                if self.rng.chance(50) {
                    self.line(format!("if a{id}.len > 0 {{ top.cur.items, top.cur.pos = a{id}, 0 }}"));
                } else {
                    self.next_id += 1;
                    let (id2, act2) = (self.next_id, self.rng.below(ACTIONS));
                    self.line(format!("b{id} := en_one({id2}, {act2})"));
                    let both = format!("top.cur.items, top.cur.more, top.cur.pos = a{id}, b{id}, 0");
                    self.line(format!("if a{id}.len > 0 && b{id}.len > 0 {{ {both} }}"));
                }
            }
        }
    }
}

/// The items of the enclosing-storage scenarios of the program with the given seed: the helpers and one or two
/// scenarios `i32 en_run<n>()` in `percent` of the programs, nothing in the others.
pub(super) fn scenarios(seed: u64, percent: usize) -> (Vec<String>, usize) {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xE7);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    if count == 0 {
        return (Vec::new(), 0);
    }
    let mut out: Vec<String> = ENCLOSING_HELPERS.iter().map(|s| s.to_string()).collect();
    for n in 1..=count {
        let mut s = Scenario { rng: Rng::new(rng.next_u64()), script: Script::body(), next_id: 0 };
        s.line("mut cs := 0");
        s.line("top := new EnTop(0, new en_holder(0), en_holder(0), none, en_cur(0))");
        for _ in 0..s.rng.range(3, 12) {
            s.step();
        }
        s.line(format!("io::println(f\"en {n} {{cs}} {{top.n}} {{top.h.items.len}}\")"));
        s.line("cs");
        out.extend(s.script.function(&format!("i32 en_run{n}()")));
    }
    (out, count)
}
