//! Tuples (D153): values of any generated type packed with integers and unpacked again, elements moved out and
//! assigned, a tuple left to implicit destruction with owners in it, links returned in a tuple and written through,
//! tuple patterns in `match`, `for` loops unpacking tuples through `&mut` links, and the derived `Fmt` and `Eq`.
//! A tuple is laid out like a struct of its elements, so a wrong move, destruction or link of an element shows up as
//! a sanitizer report (`asan-*`, `leak`) or a mode divergence.

use super::Gen;
use super::types::Ty;

/// Helper items every program declares: functions returning tuples.
pub(super) const TUPLE_HELPERS: &[&str] = &[
    "(i32, i32) fz_split(i32 a) { (a / 3, a % 3) }",
    "(&mut i32, i32) fz_pair(&mut i32 r, i32 k) { (r, k) }",
];

impl Gen {
    /// One of the tuple patterns (see the module documentation).
    pub(super) fn tupled(&mut self) -> bool {
        let Some(e) = self.expr(&Ty::Int, 1) else { return false };
        let tag = self.fresh("tp");
        match self.rng.below(6) {
            0 => {
                // packed and unpacked: the value is moved into the tuple and out again
                let ty = self.local_type();
                if ty == Ty::Sync {
                    return false;
                }
                let Some(v) = self.expr(&ty, 0) else { return false };
                let (t, a, b) = (self.fresh("t"), self.fresh("x"), self.fresh("n"));
                self.line(format!("({ty}, i32) {t} = ({v}, {e})"));
                self.line(format!("{a}, {b} := {t}"));
                self.line(format!("io::println(f\"{tag} {{{b}}}\")"));
                self.scope.declare(a, ty, false);
            }
            1 => {
                // an element moved out and replaced, the rest destroyed with the tuple
                let ty = self.local_type();
                if ty == Ty::Sync {
                    return false;
                }
                let Some(v) = self.expr(&ty, 0) else { return false };
                let t = self.fresh("t");
                self.line(format!("mut (i32, {ty}, i32) {t} = ({e}, {v}, {e})"));
                if self.rng.chance(50) {
                    let x = self.fresh("x");
                    self.line(format!("{x} := {t}.1"));
                    self.scope.declare(x, ty.clone(), false);
                    if let Some(w) = self.expr(&ty, 0) {
                        self.line(format!("{t}.1 = {w}"));
                    }
                }
                self.line(format!("io::println(f\"{tag} {{{t}.0 + {t}.2}}\")"));
            }
            2 => {
                // a link returned in a tuple, written through
                let Some(p) = self.pick_place(|s, p| p.ty == Ty::Int && p.mutable && s.assignable(p) && s.readable(p))
                else {
                    return false;
                };
                let (l, k) = (self.fresh("l"), self.fresh("k"));
                self.line(format!("{l}, {k} := fz_pair(&mut {}, {e})", p.text));
                self.line(format!("*{l} = (*{l} + {k}) % 1000"));
                self.line(format!("io::println(f\"{tag} {{*{l}}}\")"));
            }
            3 => {
                // tuple patterns
                let (q, r) = (self.fresh("q"), self.fresh("r"));
                self.line(format!("match fz_split({e}) {{"));
                self.line(format!("(0, {r}) => io::println(f\"{tag} small {{{r}}}\"),"));
                self.line(format!("({q}, 1 | 2) => io::println(f\"{tag} rest {{{q}}}\"),"));
                self.line(format!("({q}, _) => io::println(f\"{tag} even {{{q}}}\"),"));
                self.line("}");
            }
            4 => {
                // a loop unpacking each tuple through `&mut` links
                let (a, u, v) = (self.fresh("a"), self.fresh("u"), self.fresh("v"));
                let k = self.rng.range(1, 9);
                self.line(format!("mut {a} := [({e}, {k}), (fz_split({e}).1, {k})]"));
                self.line(format!("for &mut ({u}, {v}) in {a} {{"));
                self.line(format!("*{u} = (*{u} + *{v}) % 1000"));
                self.line("}");
                self.line(format!("io::println(f\"{tag} {{{a}[0].0}} {{{a}[1]}}\")"));
            }
            _ => {
                // formatting and comparing tuples
                let t = self.fresh("t");
                self.line(format!("{t} := (fz_split({e}), {e} > 0)"));
                self.line(format!("io::println(f\"{tag} {{{t}}} {{{t}:#}} {{{t} == ((1, 2), true)}}\")"));
            }
        }
        true
    }
}
