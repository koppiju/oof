//! Conditions (D86, D148): calls of functions with preconditions after tests, `assume`s and facts that may have been
//! invalidated in between, and variables with conditions that are updated. Inside the helpers the preconditions are
//! facts that remove the division check and the bounds check, so a precondition the compiler wrongly proves shows up
//! as an `ubsan` (division by zero) or `asan-*` (index out of bounds) violation; a wrongly proven condition of a
//! variable reaches the helpers through its reads.

use super::Gen;
use super::types::Ty;

/// Helper items every program declares: functions whose preconditions remove their checks.
pub(super) const CONDITION_HELPERS: &[&str] = &[
    "i32 fz_quot(i32 a, i32 b: b > 0) { a / b }",
    "i32 fz_pick([]i32 xs, usize i: i < xs.len) { xs[i] }",
];

impl Gen {
    /// One of the condition patterns (see the module documentation).
    pub(super) fn conditioned(&mut self) -> bool {
        let Some(e) = self.expr(&Ty::Int, 1) else { return false };
        let tag = self.fresh("cd");
        match self.rng.below(5) {
            0 => {
                // a test before the call, possibly followed by a change that invalidates it (then a compile error)
                let d = self.fresh("q");
                self.line(format!("mut {d} := {e}"));
                let bound = [0, 1, 5][self.rng.below(3)];
                self.conditional(&format!("if {d} > {bound}"), |g| {
                    if g.rng.chance(10) {
                        let k = g.rng.range(1, 3);
                        g.line(format!("{d} = {d} - {k}"));
                    }
                    g.line(format!("io::println(f\"{tag} {{fz_quot(7, {d})}}\")"));
                });
            }
            1 => {
                // an assumption (a reported check that may fail at run time, in both modes alike)
                let d = self.fresh("q");
                self.line(format!("{d} := {e}"));
                self.line(format!("assume {d} > 0"));
                self.line(format!("io::println(f\"{tag} {{fz_quot(9, {d})}}\")"));
            }
            2 => {
                // a variable with a condition, written several times (each write must establish it: `least` is the
                // smallest value the variable may have as far as the compiler knows)
                let c = self.fresh("c");
                let init = self.rng.range(1, 9);
                self.line(format!("mut i32 {c}: {c} > 0 = {init}"));
                let mut least = init;
                for _ in 0..self.rng.range(1, 3) {
                    let k = self.rng.below(4);
                    match self.rng.below(3) {
                        0 => {
                            self.line(format!("{c} += {k}"));
                            least += k;
                        }
                        1 => {
                            let v = self.fresh("w");
                            self.line(format!("{v} := {e}"));
                            self.conditional(&format!("if {v} > 0"), |g| g.line(format!("{c} = {v}")));
                            least = 1;
                        }
                        _ => {
                            let less = (k % 2).min(least - 1);
                            self.line(format!("{c} = {c} - {less}"));
                            least -= less;
                        }
                    }
                }
                self.line(format!("io::println(f\"{tag} {{fz_quot(100, {c})}}\")"));
            }
            _ => {
                // an index tested against the length, possibly changed through a link before the call
                let a = self.fresh("a");
                let n = self.rng.range(1, 4);
                let elems: Vec<String> = (0..n).map(|k| (k * 3 + 2).to_string()).collect();
                self.line(format!("{a} := [{}]", elems.join(", ")));
                let i = self.fresh("i");
                let start = self.rng.below(5);
                self.line(format!("mut usize {i} = {start}"));
                self.conditional(&format!("if {i} < {a}.len"), |g| {
                    if g.rng.chance(10) {
                        let k = g.rng.range(1, 2);
                        g.line(format!("fz_bump(&mut {i}, {k})"));
                    }
                    g.line(format!("io::println(f\"{tag} {{fz_pick({a}[..], {i})}}\")"));
                });
            }
        }
        true
    }
}
