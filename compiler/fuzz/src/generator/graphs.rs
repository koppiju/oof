//! Graphs and callbacks (D155): heap objects owned by two different growable arrays that link to each other
//! (subjects `FgT` with buffers of links to observers `FgS`, observers with an optional link back and a union-find
//! `parent` link), built by helpers that take two link parameters, and walked by callbacks called through function
//! pointers. The function pointers live in different slots — a struct field (`FgH.run`), locals reassigned on
//! branches, optionals, fixed-size arrays, parameters — and some slots hold callbacks that *destroy or relink* storage
//! the caller walks or holds a link into, while other slots of the same signature hold only harmless ones. Single
//! kills (overwrite, `pop`, a destroying callback) while links from the other array's objects may point into the
//! victim must be caught at run time identically in all modes; whole-array destructions happen in varying orders,
//! with destructors that read through the links of the dying objects.
//!
//! Each scenario is a function `i32 fg_runN()` of its own, called from `main`; its statements are drawn from a small
//! menu with random indices (guarded by the lengths, so most programs run to the end).

use super::Gen;

/// The items every program with graph scenarios declares. The destructors are chosen per program
/// ([`Gen::graph_items`]).
const GRAPH_HELPERS: &[&str] = &[
    "struct FgS(i32 v, ?&mut FgT back, ?&mut FgS parent)",
    "struct FgT(i32 v, [&mut FgS] items)",
    "@copy struct FgH(fn u0 (&mut FgS, i32) run, i32 k)",
    "u0 fg_attach(&mut FgT t, &mut FgS s) {",
    "    t.items.push(s)",
    "    s.back = some(t)",
    "}",
    "u0 fg_detach(&mut FgT t, i32 v) {",
    "    mut i := 0usize",
    "    while i < t.items.len {",
    "        if t.items[i].v == v {",
    "            last := t.items.pop()?!",
    "            if i < t.items.len { t.items[i] = last }",
    "            return",
    "        }",
    "        i += 1",
    "    }",
    "}",
    "&mut FgS fg_find(&mut FgS s) {",
    "    mut &mut FgS r = s",
    "    mut i32 steps = 0",
    "    while some(p) = r.parent {",
    "        r = p",
    "        steps += 1",
    "        if steps > 50 { return r }",
    "    }",
    "    r",
    "}",
    "u0 fg_join(&mut FgS a, &mut FgS b) {",
    "    ra := fg_find(a)",
    "    rb := fg_find(b)",
    "    if ra.v != rb.v { rb.parent = some(ra) }",
    "}",
    "u0 fg_bump(&mut FgS s, i32 k) { s.v = (s.v + k) % 1000 }",
    "u0 fg_back(&mut FgS s, i32 k) {",
    "    if some(t) = s.back { t.v = (t.v + k) % 1000 }",
    "}",
    "u0 fg_cut(&mut FgS s, i32 k) {",
    "    if some(t) = s.back { fg_detach(t, s.v) }",
    "    s.back = none",
    "}",
    "u0 fg_root(&mut FgS s, i32 k) {",
    "    r := fg_find(s)",
    "    r.v = (r.v + k) % 1000",
    "}",
    "u0 fg_each(&mut [*mut FgS] xs, fn u0 (&mut FgS, i32) f, i32 k) {",
    "    for i in 0..xs.len { f(&mut *xs[i], k) }",
    "}",
    "u0 fg_walk(&mut FgT t, fn u0 (&mut FgS, i32) f, i32 k) {",
    "    mut i := 0usize",
    "    while i < t.items.len {",
    "        f(t.items[i], k)",
    "        i += 1",
    "    }",
    "}",
    "u0 fg_keep(&mut [*mut FgS] xs, usize i) {",
    "    if i < xs.len { xs[i].v = (xs[i].v + 1) % 1000 }",
    "}",
    "u0 fg_renew(&mut [*mut FgS] xs, usize i) {",
    "    if i < xs.len { xs[i] = new FgS(500, none, none) }",
    "}",
    "u0 fg_shrink(&mut [*mut FgS] xs, usize i) {",
    "    if xs.len > i { discard xs.pop() }",
    "}",
    "u0 fg_tkeep(&mut [*mut FgT] ys, usize i) {",
    "    if i < ys.len { ys[i].v = (ys[i].v + 1) % 1000 }",
    "}",
    "u0 fg_trenew(&mut [*mut FgT] ys, usize i) {",
    "    if i < ys.len { ys[i] = new FgT(600, new [&mut FgS]) }",
    "}",
];

/// Harmless callbacks of the signature `fn u0 (&mut FgS, i32)` (they change only values).
const HARMLESS: &[&str] = &["fg_bump", "fg_back", "fg_root", "(s, k) => s.v = (s.v + k * 2) % 1000"];
/// Callbacks of the same signature that relink (detach from the subject, the kind of change a walk must survive).
const RELINKING: &[&str] = &["fg_cut"];
/// Callbacks given the array of observers: harmless, or destroying an element.
const ON_XS: &[(&str, bool)] = &[("fg_keep", false), ("fg_renew", true), ("fg_shrink", true)];
/// Callbacks given the array of subjects.
const ON_YS: &[(&str, bool)] = &[("fg_tkeep", false), ("fg_trenew", true)];

/// The state of one scenario being generated.
struct Scenario {
    lines: Vec<String>,
    indent: usize,
}

impl Scenario {
    fn line(&mut self, text: impl AsRef<str>) {
        self.lines.push(format!("{}{}", "    ".repeat(self.indent), text.as_ref()));
    }

    fn open(&mut self, header: impl AsRef<str>) {
        self.line(format!("{} {{", header.as_ref()));
        self.indent += 1;
    }

    fn close(&mut self) {
        self.indent -= 1;
        self.line("}");
    }
}

impl Gen {
    /// The declarations of the graph items, with the destructors of this program: printing ones, and one of the
    /// subject that reads through its links to observers (which may die in the same group, D155 Q62).
    pub(super) fn graph_items(&mut self) -> Vec<String> {
        let mut out: Vec<String> = GRAPH_HELPERS.iter().map(|s| s.to_string()).collect();
        if self.rng.chance(50) {
            out.push("impl FgS { @implicit pub u0 drop(Self self) { io::println(f\"drop FgS {self.v}\") } }".into());
        }
        match self.rng.below(3) {
            0 => {}
            1 => out.push("impl FgT { @implicit pub u0 drop(Self self) { io::println(f\"drop FgT {self.v}\") } }".into()),
            _ => {
                out.push("impl FgT {".into());
                out.push("    @implicit pub u0 drop(Self self) {".into());
                out.push("        mut i32 s = 0".into());
                out.push("        for i in 0..self.items.len { s = (s + self.items[i].v) % 1000 }".into());
                out.push("        io::println(f\"drop FgT {self.v} {s}\")".into());
                out.push("    }".into());
                out.push("}".into());
            }
        }
        out
    }

    /// The function `i32 fg_run<n>()` of one scenario (see the module documentation).
    pub(super) fn graph_scenario(&mut self, n: usize) -> Vec<String> {
        let mut s = Scenario { lines: Vec::new(), indent: 1 };
        s.line("mut i32 cs = 0");
        // the declaration order decides the order of destruction at the end of the scope
        let (nx, ny) = (self.rng.range(2, 5), self.rng.range(1, 3));
        let decls = ["mut xs := new [*mut FgS]", "mut ys := new [*mut FgT]"];
        let first = self.rng.below(2);
        s.line(decls[first]);
        s.line(decls[1 - first]);
        s.line(format!("for i in 0..{nx} {{ xs.push(new FgS(i, none, none)) }}"));
        s.line(format!("for i in 0..{ny} {{ ys.push(new FgT(i + 10, new [&mut FgS])) }}"));
        // connect first, so that most kills happen while links exist
        for _ in 0..self.rng.range(1, 4) {
            self.graph_connect(&mut s, nx, ny);
        }
        for _ in 0..self.rng.range(3, 12) {
            self.graph_op(&mut s, nx, ny);
        }
        s.line("for i in 0..xs.len { cs = (cs + xs[i].v) % 1000 }");
        s.line("for i in 0..ys.len { cs = (cs + ys[i].v + ys[i].items.len as i32) % 1000 }");
        match self.rng.below(7) {
            // a whole array dies before the other, explicitly
            0 => s.line("xs = new [*mut FgS]"),
            1 => s.line("ys = new [*mut FgT]"),
            // the links into the subjects are cleared first: then they may die alone
            2 => {
                s.line("for k in 0..xs.len { xs[k].back = none }");
                s.line("ys = new [*mut FgT]");
            }
            _ => {}
        }
        s.line("cs");
        let mut out = vec![format!("i32 fg_run{n}() {{")];
        out.append(&mut s.lines);
        out.push("}".to_string());
        out
    }

    /// A link between the two arrays (or inside the observers), through a helper with two link parameters.
    fn graph_connect(&mut self, s: &mut Scenario, nx: usize, ny: usize) {
        let (i, j, t) = (self.rng.below(nx), self.rng.below(nx), self.rng.below(ny));
        match self.rng.below(3) {
            0 | 1 => s.line(format!("if xs.len > {i} && ys.len > {t} {{ fg_attach(&mut *ys[{t}], &mut *xs[{i}]) }}")),
            _ => s.line(format!("if xs.len > {i} && xs.len > {j} {{ fg_join(&mut *xs[{i}], &mut *xs[{j}]) }}")),
        }
    }

    /// Removes every stored link into the observers (a sweep over all holders): afterwards one may die alone.
    fn graph_sweep(&mut self, s: &mut Scenario) {
        s.line("for k in 0..ys.len { while ys[k].items.len > 0 { discard ys[k].items.pop() } }");
        s.line("for k in 0..xs.len { xs[k].parent = none }");
    }

    /// A harmless callback of the observer signature, or (`relink`) possibly a relinking one.
    fn harmless_callback(&mut self, relink: bool) -> String {
        if relink && self.rng.chance(40) {
            self.rng.pick(RELINKING).to_string()
        } else {
            self.rng.pick(HARMLESS).to_string()
        }
    }

    /// One statement of a scenario.
    fn graph_op(&mut self, s: &mut Scenario, nx: usize, ny: usize) {
        let (i, t) = (self.rng.below(nx), self.rng.below(ny));
        match self.rng.below(16) {
            0 | 1 | 13 | 14 | 15 => self.graph_connect(s, nx, ny),
            2 => s.line(format!("if ys.len > {t} {{ fg_detach(&mut *ys[{t}], {i}) }}")),
            // single kills while the other array's objects may link into the victim
            3 => {
                if self.rng.chance(50) {
                    self.graph_sweep(s);
                }
                s.line(format!("if xs.len > {i} {{ xs[{i}] = new FgS({}, none, none) }}", 100 + i));
            }
            4 => {
                if self.rng.chance(50) {
                    self.graph_sweep(s);
                }
                s.line("if xs.len > 0 { discard xs.pop() }");
            }
            5 => {
                if self.rng.chance(50) {
                    s.line("for k in 0..xs.len { xs[k].back = none }");
                }
                s.line(format!("if ys.len > {t} {{ ys[{t}] = new FgT(20, new [&mut FgS]) }}"));
            }
            // reads through the stored links
            6 => {
                s.open(format!("if xs.len > {i}"));
                s.open(format!("if some(b) = xs[{i}].back"));
                s.line("cs = (cs + b.v) % 1000");
                s.close();
                s.line(format!("cs = (cs + fg_find(&mut *xs[{i}]).v) % 1000"));
                s.close();
            }
            // a callback in a struct field (only harmless ones are ever stored there)
            7 => {
                let (h, g) = (self.harmless_callback(false), self.harmless_callback(false));
                let k = self.rng.range(1, 3);
                let hs = self.fresh("hs");
                s.line(format!("{hs} := [FgH({h}, {k}), FgH({g}, 1)]"));
                s.line(format!("for k in 0..2 {{ fg_each(&mut xs, {hs}[k].run, {hs}[k].k) }}"));
            }
            // a local function pointer reassigned on a branch; it may relink, also while a subject is walked
            8 => {
                let g = self.fresh("g");
                let (a, b) = (self.harmless_callback(true), self.harmless_callback(true));
                s.line(format!("mut fn u0 (&mut FgS, i32) {g} = {a}"));
                s.line(format!("if cs % 2 == {} {{ {g} = {b} }}", self.rng.below(2)));
                if self.rng.chance(50) {
                    s.line(format!("if ys.len > {t} {{ fg_walk(&mut *ys[{t}], {g}, 1) }}"));
                } else {
                    s.line(format!("fg_each(&mut xs, {g}, 2)"));
                }
            }
            // an optional function pointer and a fixed-size array of them
            9 => {
                let o = self.fresh("o");
                s.line(format!("mut ?fn u0 (&mut FgS, i32) {o} = none"));
                s.line(format!("if cs % 3 != {} {{ {o} = some({}) }}", self.rng.below(3), self.harmless_callback(true)));
                s.line(format!("if some(f) = {o} {{ if xs.len > {i} {{ f(&mut *xs[{i}], 1) }} }}"));
                let fs = self.fresh("fs");
                // a named function first: the array literal gives a lambda no expected type
                let named: Vec<&str> = HARMLESS.iter().copied().filter(|h| !h.starts_with('(')).collect();
                let first = self.rng.pick(&named).to_string();
                s.line(format!("{fs} := [{first}, {}]", self.harmless_callback(true)));
                s.line(format!("if xs.len > {i} {{ {fs}[{}](&mut *xs[{i}], 3) }}", self.rng.below(2)));
            }
            // a link held across a callback that may destroy its target
            10 | 11 => {
                let (cb, destroys) = *self.rng.pick(ON_XS);
                let other = self.rng.pick(ON_XS).0;
                let d = self.fresh("d");
                s.line(format!("mut fn u0 (&mut [*mut FgS], usize) {d} = {}", if destroys { other } else { cb }));
                s.line(format!("if cs % 2 == {} {{ {d} = {cb} }}", self.rng.below(2)));
                s.open(format!("if xs.len > {i}"));
                s.line(format!("&mut FgS a = &mut *xs[{i}]"));
                s.line(format!("{d}(&mut xs, {})", self.rng.below(nx)));
                if self.rng.chance(70) {
                    s.line("cs = (cs + a.v) % 1000");
                }
                s.close();
            }
            // a callback given the subjects, while an observer links back into one of them
            _ => {
                let (cb, _) = *self.rng.pick(ON_YS);
                let e = self.fresh("e");
                s.line(format!("mut fn u0 (&mut [*mut FgT], usize) {e} = fg_tkeep"));
                s.line(format!("if cs % 2 == {} {{ {e} = {cb} }}", self.rng.below(2)));
                s.line(format!("{e}(&mut ys, {t})"));
                s.open(format!("if xs.len > {i}"));
                s.line(format!("if some(b) = xs[{i}].back {{ cs = (cs + b.v) % 1000 }}"));
                s.close();
            }
        }
    }
}
