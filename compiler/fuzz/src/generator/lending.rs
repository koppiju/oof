//! Lending scenarios (D193): match arms and `lock` blocks that pass links derived from their bindings to helper
//! functions, next to accesses through other paths to the same storage.
//!
//! A tree `LdT` (children in a growable array, a boxed payload `LdP` with an optional owner of a subtree) is held in
//! a struct `LdS` reached through a link `h`. The scenario matches `h.t` in place (exclusively or shared) and calls
//! helpers with links from the binding — lent links, whose accesses skip the arm's view — and sometimes with `h`
//! itself, another path to the viewed storage, whose writes must conflict with the view. Some helpers are also called
//! with links that are not lent (an unrelated array `o`), so they take a lending flag. `lock` blocks on `*h` lend
//! their binding the same way. A check proven or skipped wrongly shows as a missed check (the fully instrumented
//! program fails, the optimized one runs on) or as a sanitizer report.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use crate::rng::Rng;

/// The items every program with lending scenarios declares.
pub(super) const LENDING_HELPERS: &[&str] = &[
    "enum LdT(Br([LdT]), Lf(i32), Bx(LdP))",
    "struct LdP(?*mut LdT sub, i32 v)",
    "struct LdS(LdT t, i32 n)",
    "i32 ld_sum(&[LdT] kids) {",
    "    mut i32 s = kids.len as i32",
    "    for i in 0..kids.len {",
    "        match &kids[i] {",
    "            Br(m) => { s = (s + ld_sum(&m)) % 1000 },",
    "            Lf(v) => { s = (s + v) % 1000 },",
    "            Bx(p) => { s = (s + p.v) % 1000 },",
    "        }",
    "    }",
    "    s",
    "}",
    "u0 ld_grow(&mut [LdT] kids, i32 v) { kids.push(LdT::Lf(v)) }",
    "u0 ld_nest(&mut [LdT] kids, i32 v) { kids.push(LdT::Br(new [LdT::Lf(v)])) }",
    "u0 ld_trim(&mut [LdT] kids) { if kids.len > 0 { discard kids.pop() } }",
    "u0 ld_bump(&mut LdP p) { p.v = (p.v + 1) % 1000 }",
    "u0 ld_cut(&mut LdP p) { p.sub = none }",
    "i32 ld_peek(&LdP p) { p.v }",
    "i32 ld_poke(&mut LdS s) {",
    "    s.n = (s.n + 1) % 1000",
    "    s.n",
    "}",
    "i32 ld_look(&LdS s) { s.n }",
    "i32 ld_clobber(&[LdT] kids, &mut LdS s, i32 k) {",
    "    n := kids.len as i32",
    "    s.t = LdT::Lf(k)",
    "    (n + k) % 1000",
    "}",
];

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

    fn open(&mut self, header: impl AsRef<str>) {
        self.line(format!("{} {{", header.as_ref()));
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

    fn value(&mut self) -> usize {
        self.rng.range(1, 99)
    }

    fn add(&mut self, term: impl AsRef<str>) {
        self.line(format!("cs = (cs + {}) % 1000", term.as_ref()));
    }

    /// An arm that matches the children of `h.t` in place, exclusively or shared, and lends them.
    fn children_arm(&mut self) {
        let exclusive = self.rng.chance(60);
        let kids = self.fresh("kids");
        self.open(format!("if Br({kids}) = &{}h.t", if exclusive { "mut " } else { "" }));
        for _ in 0..self.rng.range(1, 4) {
            match self.rng.below(if exclusive { 9 } else { 4 }) {
                0 => self.add(format!("ld_sum(&{kids})")),
                1 => {
                    let l = self.fresh("l");
                    self.line(format!("{l} := &{kids}"));
                    self.add(format!("ld_sum({l})"));
                }
                2 => self.add(format!("{kids}.len as i32")),
                // another path to the viewed storage: the write (and, under an exclusive view, the read) conflicts
                3 if self.rng.chance(if exclusive { 10 } else { 30 }) => {
                    let v = self.value();
                    self.add(format!("ld_clobber(&{kids}, h, {v})"));
                }
                3 if !exclusive || self.rng.chance(10) => self.add("ld_look(h)"),
                3 => self.add(format!("ld_sum(&{kids})")),
                4 => {
                    let v = self.value();
                    self.line(format!("ld_grow(&mut {kids}, {v})"));
                }
                5 => {
                    let v = self.value();
                    self.line(format!("ld_nest(&mut {kids}, {v})"));
                }
                6 => self.line(format!("ld_trim(&mut {kids})")),
                7 => {
                    // an arm on an element: another root (the buffer), lent by the inner arm
                    self.open(format!("if {kids}.len > 0"));
                    let p = self.fresh("p");
                    self.open(format!("if Bx({p}) = &mut {kids}[0]"));
                    self.line(format!("ld_bump(&mut {p})"));
                    self.add(format!("ld_peek(&{p})"));
                    if self.rng.chance(50) {
                        self.line(format!("ld_cut(&mut {p})"));
                    }
                    self.close();
                    self.close();
                }
                _ if self.rng.chance(20) => self.add("ld_poke(h)"),
                _ => self.add(format!("ld_sum(&{kids})")),
            }
        }
        self.close();
    }

    /// An arm that matches the boxed payload of `h.t` in place and lends it.
    fn payload_arm(&mut self) {
        let p = self.fresh("p");
        self.open(format!("if Bx({p}) = &mut h.t"));
        for _ in 0..self.rng.range(1, 3) {
            match self.rng.below(5) {
                0 => self.line(format!("ld_bump(&mut {p})")),
                1 => self.add(format!("ld_peek(&{p})")),
                2 => self.line(format!("ld_cut(&mut {p})")),
                3 => {
                    let l = self.fresh("l");
                    self.line(format!("{l} := &mut {p}"));
                    self.line(format!("ld_bump({l})"));
                }
                _ if self.rng.chance(30) => self.add("ld_poke(h)"),
                _ => self.add(format!("ld_peek(&{p})")),
            }
        }
        self.close();
    }

    fn op(&mut self) {
        match self.rng.below(10) {
            0..=2 => self.children_arm(),
            3 | 4 => self.payload_arm(),
            5 => {
                let v = self.value();
                self.line(format!("h.t = LdT::Bx(LdP(some(new LdT::Lf({v})), {v}))"));
            }
            6 => {
                let v = self.value();
                self.line(format!("h.t = LdT::Br(new [LdT::Lf({v}), LdT::Bx(LdP(none, {v}))])"));
            }
            // the helpers with links that are not lent
            7 => {
                let v = self.value();
                self.line(format!("ld_grow(&mut o, {v})"));
                self.add("ld_sum(&o)");
            }
            8 => {
                let v = self.fresh("v");
                self.open(format!("lock *h as mut {v}"));
                self.add(format!("ld_poke(&mut {v})"));
                self.close();
            }
            _ => {
                let v = self.fresh("v");
                self.open(format!("lock *h as {v}"));
                self.add(format!("ld_look(&{v})"));
                self.close();
            }
        }
    }
}

/// The scenario functions `ld_run1`, .. of the program with the given seed: one or two in `percent` of the
/// programs, none in the others.
pub(super) fn scenarios(seed: u64, percent: usize) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1D);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    (1..=count).map(|n| scenario(Rng::new(rng.next_u64()), n)).collect()
}

/// The function `i32 ld_run<n>()` of one scenario.
fn scenario(rng: Rng, n: usize) -> Vec<String> {
    let mut s = Scenario { rng, lines: Vec::new(), indent: 1, fresh: 0 };
    s.line("mut i32 cs = 0");
    s.line("mut st := LdS(LdT::Br(new [LdT::Lf(1), LdT::Bx(LdP(none, 2))]), 0)");
    s.line("h := &mut st");
    s.line("mut o := new [LdT::Lf(5)]");
    for _ in 0..s.rng.range(3, 9) {
        s.op();
    }
    s.add("ld_look(h)");
    s.line("cs");
    let mut out = vec![format!("i32 ld_run{n}() {{")];
    out.append(&mut s.lines);
    out.push("}".to_string());
    out
}
