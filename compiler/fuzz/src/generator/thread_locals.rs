//! Thread-local scenarios: growable arrays, a map and a struct of arrays in `@tls` globals, used by helper
//! functions that name the globals directly, with links and slices into their storage taken by callers, callees
//! and recursive workers.
//!
//! The compiler proves the relocation and lifetime checks on such storage where no link into it can be alive,
//! through all callers (`hbc::lifetime::thread_locals`). Each scenario is a recursive worker `i32 tl_w<n>(i32 d)`
//! and a function `i32 tl_run<n>()`, called from `main`. Both run random steps: they grow the globals (directly,
//! through helpers, through `Map::insert`), take links into them (`&tl_nums[i]`, slices, `Map::get`, links
//! returned by helpers) in blocks of their own and use them at the end of the block, after further steps — mostly
//! harmless ones, sometimes growth or a recursive call, which a relocation check must catch identically in all
//! configurations. Other steps move the storage out of a global, store links into it in a global (also in the
//! global itself) for a few steps, destroy objects it owns, and reach the globals in the ways that keep the compiler from proving
//! anything: through a function pointer, from an implicit destructor, and in a context (whose thread has
//! instances of its own).
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The import the helpers need (at the top of the program).
pub(super) const THREAD_LOCAL_IMPORT: &str = "use std.collections::Map";

/// The items every program with thread-local scenarios declares.
pub(super) const THREAD_LOCAL_HELPERS: &[&str] = &[
    "struct TlN(i32 v)",
    "struct TlBag([i32] items, [*mut TlN] nodes, ?&i32 kept)",
    "@tls mut [i32] tl_nums = new [i32]",
    "@tls mut TlBag tl_bag = TlBag(new [i32], new [*mut TlN], none)",
    "@tls mut ?&i32 tl_kept = none",
    "@tls mut Map[i32, i32] tl_map = Map()",
    "u0 tl_grow(i32 n) {",
    "    for i in 0..n { tl_nums.push(i) }",
    "}",
    "u0 tl_fill(i32 n) {",
    "    for i in 0..n { tl_bag.items.push(i) }",
    "}",
    "u0 tl_put(i32 k, i32 v) { discard tl_map.insert(k, v) }",
    "i32 tl_get(i32 k) {",
    "    if some(r) = tl_map.get(&k) { return *r }",
    "    0 - 1",
    "}",
    "&i32 tl_first() { &tl_nums[0] }",
    "?&i32 tl_find(i32 k) { tl_map.get(&k) }",
    "[i32] tl_steal() { replace(&mut tl_bag.items, new [i32]) }",
    "u0 tl_node(i32 v) { tl_bag.nodes.push(new TlN(v)) }",
    "u0 tl_drop_node() {",
    "    if tl_bag.nodes.len > 1 { discard tl_bag.nodes.pop() }",
    "}",
];

/// The helpers that store links into the storage of a global in a global: in another one, and in the global the
/// link points into (in some programs only: the compiler proves nothing about `tl_nums` and `tl_bag.items` then).
const KEEP_HELPERS: &[&str] = &[
    "u0 tl_keep() { tl_kept = some(&tl_nums[0]) }",
    "u0 tl_forget() { tl_kept = none }",
    "u0 tl_note() { tl_bag.kept = some(&tl_bag.items[0]) }",
    "u0 tl_unnote() { tl_bag.kept = none }",
];

/// The helpers that reach the globals through a function pointer (in some programs only: the compiler proves
/// nothing about `tl_nums` then).
const POINTER_HELPERS: &[&str] = &[
    "u0 tl_quiet(i32 n) { }",
    "fn u0 (i32) tl_pick(i32 x) {",
    "    if x % 2 == 0 { return tl_grow }",
    "    tl_quiet",
    "}",
];

/// A type whose implicit destructor grows a global (in some programs only: the compiler proves nothing about
/// `tl_bag` then).
const DESTRUCTOR_HELPERS: &[&str] = &[
    "struct TlNoisy(i32 id)",
    "impl TlNoisy {",
    "    @implicit pub u0 drop(Self self) { tl_bag.items.push(self.id) }",
    "}",
];

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    script: Script,
    /// the scenario number (`tl_run<n>`)
    n: usize,
    /// the program declares [`KEEP_HELPERS`]
    keeps: bool,
    /// the program declares [`POINTER_HELPERS`]
    pointers: bool,
    /// the program declares [`DESTRUCTOR_HELPERS`]
    destructors: bool,
    /// the function being generated is the worker (it may call itself with `d - 1`)
    worker: bool,
    /// nesting of the blocks that hold a link
    depth: usize,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

impl Scenario {
    fn add(&mut self, value: impl AsRef<str>) {
        self.line(format!("cs = (cs + {}) % 1000", value.as_ref()));
    }

    /// A step that may relocate or destroy storage of a global.
    fn grow(&mut self) {
        let (k, v) = (self.rng.below(40), self.rng.below(90));
        match self.rng.below(11) {
            0 => self.line(format!("tl_grow({})", 1 + k % 9)),
            1 => self.line(format!("tl_nums.push({v})")),
            2 => self.line(format!("tl_put({k}, {v})")),
            3 => self.line(format!("discard tl_map.insert({k}, {v})")),
            4 => self.line(format!("tl_fill({})", 1 + k % 9)),
            5 => self.line(format!("tl_bag.items.push({v})")),
            6 => self.line(format!("tl_node({v})")),
            7 => self.line("tl_drop_node()"),
            8 if self.pointers => self.line(format!("tl_pick(cs + {k})({})", 1 + k % 9)),
            9 if self.destructors => {
                let n = self.fresh("n");
                self.open("");
                self.line(format!("{n} := TlNoisy({v})"));
                self.close();
            }
            _ if self.worker => {
                self.open("if d > 0");
                self.add(format!("tl_w{}(d - 1)", self.n));
                self.close();
            }
            _ => self.add(format!("tl_w{}({})", self.n, 1 + k % 4)),
        }
    }

    /// A step that relocates nothing.
    fn calm(&mut self) {
        let k = self.rng.below(40);
        match self.rng.below(6) {
            0 | 1 => self.add(format!("tl_get({k})")),
            2 => self.add("tl_nums.len as i32"),
            3 => {
                self.open("if some(k) = tl_kept");
                self.add("*k");
                self.close();
            }
            4 => {
                self.open("if some(k) = tl_bag.kept");
                self.add("*k");
                self.close();
            }
            _ => {
                // the spawned thread has instances of its own
                let p = self.fresh("p");
                self.open(format!("{p} := thread::spawn"));
                self.line(format!("tl_grow({})", 1 + k % 9));
                self.line(format!("tl_put({k}, 3)"));
                self.line(format!("tl_get({k}) + tl_nums.len as i32"));
                self.close();
                self.add(format!("{p}->join()"));
            }
        }
    }

    /// A block that takes a link into the storage of a global, runs further steps and uses the link at its end.
    fn linked(&mut self) {
        let (r, k) = (self.fresh("r"), self.rng.below(40));
        // a link kept in a global (also in the global it points into) until the block ends
        let kept = match self.rng.below(8) {
            0 if self.keeps => Some(("tl_keep()", "tl_forget()")),
            1 if self.keeps => Some(("tl_note()", "tl_unnote()")),
            _ => None,
        };
        if let Some((keep, forget)) = kept {
            self.line(keep);
            self.depth += 1;
            for _ in 0..self.rng.range(0, 3) {
                self.step(6);
            }
            self.depth -= 1;
            self.line(forget);
            return;
        }
        let (header, taken, used) = match self.rng.below(8) {
            0 => (String::new(), format!("{r} := &tl_nums[{}]", k % 3), format!("*{r}")),
            1 => (String::new(), format!("{r} := tl_first()"), format!("*{r}")),
            2 => (String::new(), format!("{r} := tl_nums[..]"), format!("{r}.len as i32 + {r}[0]")),
            3 => (format!("if some({r}) = tl_map.get(&{k})"), String::new(), format!("*{r}")),
            4 => (format!("if some({r}) = tl_find({k})"), String::new(), format!("*{r}")),
            5 => (String::new(), format!("{r} := &tl_bag.items[{}]", k % 3), format!("*{r}")),
            6 => (String::new(), format!("{r} := &*tl_bag.nodes[0]"), format!("{r}.v")),
            _ => return self.stolen(&r),
        };
        self.open(header);
        if !taken.is_empty() {
            self.line(taken);
        }
        self.depth += 1;
        for _ in 0..self.rng.range(0, 3) {
            self.step(6);
        }
        self.depth -= 1;
        self.add(used);
        self.close();
    }

    /// A block that moves the items out of `tl_bag` into the local `r` and grows them there; the global gets new
    /// items afterwards.
    fn stolen(&mut self, r: &str) {
        self.open("");
        self.line(format!("mut {r} := tl_steal()"));
        for _ in 0..self.rng.range(1, 9) {
            let v = self.rng.below(90);
            self.line(format!("{r}.push({v})"));
        }
        self.add(format!("{r}.len as i32"));
        self.close();
        self.line("tl_fill(3)");
    }

    /// One step; inside a block that holds a link, growth happens with `growth` percent.
    fn step(&mut self, growth: usize) {
        if self.depth < 2 && self.rng.chance(30) {
            self.linked();
        } else if self.rng.chance(if self.depth == 0 { 55 } else { growth }) {
            self.grow();
        } else {
            self.calm();
        }
    }

    /// The body of the worker or of the run function.
    fn steps(&mut self, count: usize) {
        self.line("mut i32 cs = 0");
        for _ in 0..count {
            self.step(12);
        }
        self.line(format!("io::println(f\"tl {} {{cs}}\")", self.n));
        self.line("cs");
    }
}

/// The items of the thread-local scenarios of the program with the given seed: the helpers and one or two
/// scenarios in `percent` of the programs, nothing in the others. Returns the items and the number of scenarios.
pub(super) fn scenarios(seed: u64, percent: usize) -> (Vec<String>, usize) {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x71);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    if count == 0 {
        return (Vec::new(), 0);
    }
    let (keeps, pointers, destructors) = (rng.chance(30), rng.chance(25), rng.chance(25));
    let mut out: Vec<String> = THREAD_LOCAL_HELPERS.iter().map(|s| s.to_string()).collect();
    if keeps {
        out.extend(KEEP_HELPERS.iter().map(|s| s.to_string()));
    }
    if pointers {
        out.extend(POINTER_HELPERS.iter().map(|s| s.to_string()));
    }
    if destructors {
        out.extend(DESTRUCTOR_HELPERS.iter().map(|s| s.to_string()));
    }
    for n in 1..=count {
        let mut s = Scenario {
            rng: Rng::new(rng.next_u64()),
            script: Script::body(),
            n,
            keeps,
            pointers,
            destructors,
            worker: true,
            depth: 0,
        };
        let steps = s.rng.range(2, 6);
        s.steps(steps);
        let worker = std::mem::replace(&mut s.script, Script::body());
        out.extend(worker.function(&format!("i32 tl_w{n}(i32 d)")));
        s.worker = false;
        // every scenario starts with elements to link to
        s.line("tl_grow(3)");
        s.line("tl_fill(3)");
        s.line("tl_node(4)");
        let steps = s.rng.range(4, 12);
        s.steps(steps);
        out.extend(s.script.function(&format!("i32 tl_run{n}()")));
    }
    (out, count)
}
