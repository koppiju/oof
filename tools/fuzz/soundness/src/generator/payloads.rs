//! Links into enum and optional payloads that leave their match arm (the frozen-variant duty): accessors return
//! links into the inline payload of an enum (`pl_val`, `pl_many`, through a wrapper `pl_val2`), of an optional
//! (`pl_opt`), and into the element storage owned by a payload (`pl_child`).
//!
//! Each scenario is a function `i32 pl_runN()` of its own, called from `main`, that builds a small tree `t` and an
//! optional `o`, takes links through the accessors (used inside an `if some(..)` or kept in a variable) and, while
//! such a link may still be used, does something to the tree: nothing, a write through the link, or a *breaker*
//! (an overwrite or clear of the enum, a callee that changes the variant, `swap`, a move out, a push onto the
//! array of children). A breaker that the compiler does not reject must be harmless or caught at run time
//! identically in all modes; a read through a link that a wrongly accepted breaker left pointing into a payload of
//! another variant is a sanitizer report or a divergence.
//!
//! Besides, a shared arm on the optional (`if some(q) = &o`) takes the optional's value while it runs, in one of the
//! ways that leave `none` (a move into a variable or a call, `take(&mut o)`, a match by value, `else`, `?!`, an
//! unpacking, a capture by move), and then reads through its binding: the take must be rejected or fail its access
//! check, never leave the binding pointing to moved-out objects.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The items every program with payload scenarios declares.
pub(super) const PAYLOAD_HELPERS: &[&str] = &[
    "struct PlP(i32 v, [i32] xs)",
    "enum PlE(Val(PlP), Many([PlE]), Empty)",
    "?&mut PlP pl_val(&mut PlE e) {",
    "    if Val(p) = &mut *e { return some(&mut p) }",
    "    none",
    "}",
    "?&mut PlP pl_val2(&mut PlE e) { pl_val(e) }",
    "?&mut [PlE] pl_many(&mut PlE e) {",
    "    if Many(cs) = &mut *e { return some(&mut cs) }",
    "    none",
    "}",
    "?&mut PlE pl_child(&mut PlE e, usize i) {",
    "    if Many(cs) = &mut *e {",
    "        if i < cs.len { return some(&mut cs[i]) }",
    "    }",
    "    none",
    "}",
    "?&mut PlP pl_opt(&mut ?PlP o) {",
    "    if some(p) = &mut *o { return some(&mut p) }",
    "    none",
    "}",
    "u0 pl_eat(?PlP _o) {}",
    "?PlP pl_take(&mut ?PlP o) {",
    "    ?PlP t = *o",
    "    t",
    "}",
    "u0 pl_set(&mut PlE e, i32 v) { *e = PlE::Val(PlP(v, new [v])) }",
    "u0 pl_clear(&mut PlE e) { *e = PlE::Empty }",
    "struct PlH(&mut PlE e)",
    "u0 pl_via(PlH h) { *h.e = PlE::Empty }",
    "u0 pl_clear_at(&mut [PlE] cs, usize i) {",
    "    if i < cs.len { cs[i] = PlE::Empty }",
    "}",
    "u0 pl_bump(&mut PlP p) {",
    "    p.v = (p.v + 1) % 1000",
    "    p.xs.push(p.v)",
    "}",
    "i32 pl_sum(&PlE e) {",
    "    match *e {",
    "        Val(p) => (p.v + p.xs.len as i32) % 1000,",
    "        Many(cs) => cs.len as i32,",
    "        Empty => 0,",
    "    }",
    "}",
];

const TREE: &str = "PlE::Many(new [PlE::Val(PlP(1, new [1])), PlE::Empty, PlE::Val(PlP(2, new [2, 3]))])";

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    script: Script,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

impl Scenario {
    /// A link to a `PlP` payload as an expression of type `?&mut PlP`, with the enum place it depends on (`t`, a
    /// child of `t` through `c`, or `o`).
    fn pick_payload(&mut self, child: &str) -> (String, &'static str) {
        match self.rng.below(4) {
            0 => ("pl_val(&mut t)".to_string(), "t"),
            1 => ("pl_val2(&mut t)".to_string(), "t"),
            2 => (format!("pl_val({child})"), "child"),
            _ => ("pl_opt(&mut o)".to_string(), "o"),
        }
    }

    /// What happens while the link `l` (to a `PlP`, `None`: kept in an optional) may still be used; `c`: the
    /// child link in scope, if any.
    fn across(&mut self, l: Option<&str>, c: Option<&str>) {
        let k = self.rng.below(3);
        match (self.rng.below(26), l) {
            (4, Some(l)) => self.line(format!("{l}.v = ({l}.v + 7) % 1000")),
            (5, Some(l)) => self.line(format!("pl_bump({l})")),
            (6, Some(l)) => self.line(format!("{l}.xs = new [{k}]")),
            (0..=6, _) => {}
            // breakers
            (7, _) => self.line("t = PlE::Empty"),
            (8, _) => self.line(format!("pl_set(&mut t, {k})")),
            (9, _) => self.line("o = none"),
            (10, _) => self.line("swap(&mut o, &mut o2)"),
            (11, _) => self.line("discard o"),
            (12, _) => self.line("if some(ks) = pl_many(&mut t) { ks.push(PlE::Empty) }"),
            (13, _) => match c {
                Some(c) => self.line(format!("*{c} = PlE::Empty")),
                None => self.line(format!("if some(c) = pl_child(&mut t, {k}) {{ pl_clear(c) }}")),
            },
            (14, _) => match self.rng.below(3) {
                0 => self.line(format!("if some(c) = pl_child(&mut t, {k}) {{ pl_set(c, 9) }}")),
                1 => self.line("pl_via(PlH(&mut t))"),
                _ => self.line(format!("if some(ks) = pl_many(&mut t) {{ pl_clear_at(ks, {k}) }}")),
            },
            (15..=17, _) => self.line("cs = (cs + pl_sum(&t)) % 1000"),
            _ => {}
        }
    }

    /// Takes a link to a payload and uses it across something.
    fn use_link(&mut self) {
        let k = self.rng.below(3);
        let l = self.fresh("l");
        let through_child = self.rng.chance(40);
        let c = self.fresh("c");
        if through_child {
            self.open(format!("if some({c}) = pl_child(&mut t, {k})"));
        }
        let (expr, on) = self.pick_payload(&c);
        if on == "child" && !through_child {
            self.line("cs = (cs + pl_sum(&t)) % 1000");
            return;
        }
        let child = through_child.then_some(c.as_str());
        if self.rng.chance(50) {
            self.open(format!("if some({l}) = {expr}"));
            self.across(Some(&l), child);
            self.line(format!("cs = (cs + {l}.v + {l}.xs.len as i32) % 1000"));
            self.close();
        } else {
            // kept in a variable
            self.line(format!("{l} := {expr}"));
            self.across(None, child);
            self.line(format!("if some(x) = {l} {{ cs = (cs + x.v + x.xs.len as i32) % 1000 }}"));
        }
        if through_child {
            self.close();
        }
    }

    /// Takes the inline handle of `Many` and uses it across something.
    fn use_handle(&mut self) {
        let h = self.fresh("h");
        self.open(format!("if some({h}) = pl_many(&mut t)"));
        match self.rng.below(4) {
            0 => self.line("t = PlE::Empty"),
            1 => self.line(format!("{h}.push(PlE::Empty)")),
            2 => self.line(format!("if {h}.len > 0 {{ discard {h}.pop() }}")),
            _ => {}
        }
        self.line(format!("cs = (cs + {h}.len as i32) % 1000"));
        self.close();
    }

    /// Takes the value of `o` inside a shared arm on it (see the module documentation), then reads the binding.
    fn take_in_shared_arm(&mut self) {
        let q = self.fresh("q");
        self.open(format!("if some({q}) = &o"));
        let lines: &[&str] = match self.rng.below(9) {
            0 => &["_t := o"],
            1 => &["pl_eat(o)"],
            2 => &["_t := pl_take(&mut o)"],
            3 => &["if some(v) = o { cs = (cs + v.v) % 1000 }"],
            4 => &["v := o else PlP(0, new [0])", "cs = (cs + v.v) % 1000"],
            5 => &["v := o?!", "cs = (cs + v.v) % 1000"],
            6 => &["pv, _ := o?!", "cs = (cs + pv) % 1000"],
            7 => &["f := () => { pl_eat(o) }", "f()"],
            // (a harmless arm: the binding is only read)
            _ => &[],
        };
        for l in lines {
            self.line(*l);
        }
        self.line(format!("cs = (cs + {q}.v + {q}.xs.len as i32) % 1000"));
        self.close();
    }

    fn op(&mut self) {
        match self.rng.below(9) {
            0..=4 => self.use_link(),
            5 => self.use_handle(),
            6 => {
                let v = self.rng.below(9);
                self.line(format!("pl_set(&mut t, {v})"))
            }
            7 => self.take_in_shared_arm(),
            _ => self.line("if o == none { o = some(PlP(4, new [4])) }"),
        }
    }
}

/// The scenario functions `pl_run1`, .. of the program with the given seed: one or two in `percent` of the
/// programs, none in the others.
pub(super) fn scenarios(seed: u64, percent: usize) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x2E);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    (1..=count).map(|n| scenario(Rng::new(rng.next_u64()), n)).collect()
}

/// The function `i32 pl_run<n>()` of one scenario.
fn scenario(rng: Rng, n: usize) -> Vec<String> {
    let mut s = Scenario { rng, script: Script::body() };
    s.line("mut i32 cs = 0");
    s.line(format!("mut t := {TREE}"));
    s.line("mut ?PlP o = some(PlP(3, new [3]))");
    s.line("mut ?PlP o2 = none");
    for _ in 0..s.rng.range(2, 6) {
        s.op();
    }
    s.line("cs = (cs + pl_sum(&t)) % 1000");
    s.line("if some(p) = &o2 { cs = (cs + p.v) % 1000 }");
    s.line("cs");
    s.script.function(&format!("i32 pl_run{n}()"))
}
