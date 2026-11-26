//! Indexing with variable indices whose value may change behind the analysis' back: a `usize` local is compared
//! with the length of an integer sequence (a fixed-size array literal, or a growable array or slice in scope),
//! which establishes a bounds fact, then possibly changed — directly, through a link held in a local, by a function
//! given a link to it, or by the destructor of a value storing such a link — and finally used as an index. Bounds
//! checks that the analysis wrongly proves show up as `missed-check`, `asan-*` or `ubsan` violations.

use super::Gen;
use super::types::Ty;

/// Helper items every program declares (used by [`Gen::indexed_read`]): a function and a destructor that add `k`
/// to a `usize` through a link.
pub(super) const INDEX_HELPERS: &[&str] = &[
    "u0 fz_bump(&mut usize p, usize k) { *p = *p + k }",
    "@affine struct FzBump(&mut usize p, usize k)",
    "impl FzBump { @implicit pub u0 drop(Self self) { *self.p = *self.p + self.k } }",
];

impl Gen {
    /// `mut usize i = K` (optionally with a link `r` to it), then `if i < b.len { <change i> ; b[i] }` or a `while`
    /// loop over `b` that advances `i` by one of the same means.
    pub(super) fn indexed_read(&mut self) -> bool {
        let ints = |t: &Ty| matches!(t, Ty::Buf(e) | Ty::Slice(_, e) if **e == Ty::Int);
        let picked = self.pick_place(|s, p| ints(&p.ty) && s.readable(p));
        // a fixed-size array (whose length is a constant) or an integer slice keeps its length across calls and
        // writes through links, so facts about it survive them; growable arrays are re-read after every call
        let seq = match picked {
            Some(b) if self.rng.chance(50) => b.access,
            _ => {
                let a = self.fresh("a");
                let n = self.rng.range(1, 4);
                let elems: Vec<String> = (0..n).map(|k| (k * 10 + 1).to_string()).collect();
                self.line(format!("{a} := [{}]", elems.join(", ")));
                a
            }
        };
        let i = self.fresh("i");
        let start = self.rng.below(3);
        self.line(format!("mut usize {i} = {start}"));
        let link = self.rng.chance(40).then(|| self.fresh("r"));
        if let Some(r) = &link {
            self.line(format!("&mut usize {r} = &mut {i}"));
        }
        let looping = self.rng.chance(30);
        let header = format!("{} {i} < {seq}.len", if looping { "while" } else { "if" });
        let tag = self.fresh("ix");
        self.conditional(&header, |g| {
            // a loop must make progress: change the index by at least one, after the read
            let k = if looping { g.rng.range(1, 2) } else { g.rng.below(3) };
            if looping {
                g.line(format!("io::println(f\"{tag} {{{seq}[{i}]}}\")"));
                g.change_index(&i, link.as_deref(), k);
            } else {
                g.change_index(&i, link.as_deref(), k);
                g.line(format!("io::println(f\"{tag} {{{seq}[{i}]}}\")"));
            }
        });
        true
    }

    /// One statement adding `k` to the index `i` (possibly through the link `r` to it).
    fn change_index(&mut self, i: &str, r: Option<&str>, k: usize) {
        let ways = if r.is_some() { 5 } else { 3 };
        match (self.rng.below(ways), r) {
            (0, _) => self.line(format!("{i} = {i} + {k}")),
            (1, _) => self.line(format!("fz_bump(&mut {i}, {k})")),
            (2, _) => {
                let d = self.fresh("d");
                self.line(format!("{{ {d} := FzBump(&mut {i}, {k}) }}"));
            }
            (3, Some(r)) => self.line(format!("*{r} = *{r} + {k}")),
            (_, Some(r)) => self.line(format!("fz_bump({r}, {k})")),
            (_, None) => unreachable!("only three ways without a link"),
        }
    }
}
