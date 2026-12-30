//! Entailment: whether a comparison follows from what is known about the values at a program point.
//!
//! What is known ([`Known`]) is a set of values that are *the same* (copies), *order constraints* `a <= b + k`
//! (`a < b + k` for floats) and *differences* `a != b`. A query is decided over the graph whose nodes are the
//! values (one node per class of the same values) and whose edges are the order constraints, completed by the
//! constraints between constants and the bounds of the integer types: `a <= b + k` follows if the shortest path from
//! `a` to `b` is at most `k` (difference constraints; Floyd–Warshall over the few values of a query).
//!
//! *Floats.* A float may be NaN, which is not even equal to itself: two copies of a float are the same value, but
//! `x <= x` does not hold. Order edges between floats only come from comparisons that held (no NaN involved),
//! constants are never NaN, and the path from a float to itself is not assumed to be empty. `x != y` holds for NaN,
//! so a difference fact needs no such care.
//!
//! *Contradictions.* A negative cycle (`a < a`) means that no execution reaches the point: everything holds there.

use super::facts::{Fact, Val};
use crate::datastructures::types::conditions::CmpOp;
use crate::utils::fx_hash::FxHashMap;

/// The answer to a query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Truth {
    /// holds whenever the point is reached
    Holds,
    /// never holds when the point is reached
    Fails,
    Unknown,
}

impl Truth {
    pub fn not(self) -> Truth {
        match self {
            Truth::Holds => Truth::Fails,
            Truth::Fails => Truth::Holds,
            Truth::Unknown => Truth::Unknown,
        }
    }
}

/// The weight of a path: `a <= b + k`, or `a < b + k` if `strict`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Weight {
    k: i128,
    strict: bool,
}

impl Weight {
    /// Whether the constraint of `self` implies that of `other`.
    fn implies(self, other: Weight) -> bool {
        self.k < other.k || (self.k == other.k && (self.strict || !other.strict))
    }

    /// The weight of the path over both, if it says something that fits ([`path_offset`]).
    fn add(self, other: Weight) -> Option<Weight> {
        Some(Weight { k: path_offset(self.k, other.k)?, strict: self.strict || other.strict })
    }

    /// The constraint `p <= q + (p - q)` between two integer constants; `None` if the difference does not fit (it
    /// is left out: a wrapped difference would be a false constraint, and with it everything would follow).
    fn between(p: i128, q: i128) -> Option<Weight> {
        Some(Weight { k: p.checked_sub(q)?, strict: false })
    }
}

/// The offset of the order that follows over a value in between: `a <= b + k1` and `b <= c + k2` give
/// `a <= c + (k1 + k2)`; `None` if the sum says nothing that fits `i128`. A larger offset is the weaker order, so a
/// sum below the smallest `i128` is rounded up to it (still true), but a sum above the largest one is never rounded
/// down: that would be a tighter order than the one that follows.
fn path_offset(k1: i128, k2: i128) -> Option<i128> {
    match k1.checked_add(k2) {
        Some(k) => Some(k),
        None if k1 < 0 => Some(i128::MIN),
        None => None,
    }
}

/// What kind of number a value is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Num {
    /// an integer (also `u1` and `char`) in the range of its type
    Int(i128, i128),
    Float,
}

impl Num {
    /// The kind of a value that is both `self` and `other`: the intersection of integer ranges, a float if either is
    /// one (no bounds, not reflexive). Commutative, so independent of the order in which a class is visited.
    fn meet(self, other: Num) -> Num {
        match (self, other) {
            (Num::Int(a, b), Num::Int(c, d)) => Num::Int(a.max(c), b.min(d)),
            _ => Num::Float,
        }
    }
}

/// What is known about the values at a program point, prepared for queries.
pub(crate) struct Known {
    /// the class representative of every value that is the same as another one
    same: FxHashMap<Val, Val>,
    /// order constraints `a <= b + k` between representatives (integers are normalized: no strict weights)
    edges: Vec<(Val, Val, Weight)>,
    /// differences between representatives
    differ: Vec<(Val, Val)>,
    /// the kind of number of the representatives (by their types)
    nums: FxHashMap<Val, Num>,
    /// two different constants are the same value, or a value differs from itself: the point is unreachable
    contradictory: bool,
}

impl Known {
    /// Prepares the facts for queries; `nums` gives the kind of number of the values.
    pub fn new<'f>(facts: impl IntoIterator<Item = &'f Fact>, nums: FxHashMap<Val, Num>) -> Known {
        let facts: Vec<&Fact> = facts.into_iter().collect();
        let mut parent: FxHashMap<Val, Val> = FxHashMap::default();
        let mut contradictory = false;
        for f in &facts {
            if let Fact::Same(a, b) = f {
                let (ra, rb) = (find(&parent, a), find(&parent, b));
                contradictory |= ra != rb && ra.is_const() && rb.is_const();
                if ra != rb {
                    // constants are the representatives of their classes
                    let (keep, other) = if rb.is_const() { (rb, ra) } else { (ra, rb) };
                    parent.insert(other, keep);
                }
            }
        }
        let same: FxHashMap<Val, Val> = parent.keys().map(|v| (v.clone(), find(&parent, v))).collect();
        let rep = |v: &Val| same.get(v).cloned().unwrap_or_else(|| v.clone());
        let mut known =
            Known { edges: Vec::new(), differ: Vec::new(), nums: FxHashMap::default(), same: same.clone(), contradictory };
        for f in facts {
            match f {
                Fact::Le { a, b, k, strict } => known.edges.push((rep(a), rep(b), Weight { k: *k, strict: *strict })),
                Fact::Ne(a, b) => known.differ.push((rep(a), rep(b))),
                _ => {}
            }
        }
        // constants need no bounds (and are never NaN); values that are the same lie in the ranges of all their types
        for (v, num) in nums {
            let r = rep(&v);
            if !r.is_const() {
                known.nums.entry(r).and_modify(|n| *n = n.meet(num)).or_insert(num);
            }
        }
        known.contradictory |= known.differ.iter().any(|(a, b)| a == b && known.nums.get(a) != Some(&Num::Float));
        known
    }

    /// The integer constant that `v` is the same as, if there is one.
    pub fn constant(&self, v: &Val) -> Option<i128> {
        match self.rep(v) {
            Val::Int(c) => Some(c),
            _ => None,
        }
    }

    fn rep(&self, v: &Val) -> Val {
        self.same.get(v).cloned().unwrap_or_else(|| v.clone())
    }

    /// Whether `a op b` holds, fails or is unknown at the point (`float`: the operands are floats).
    pub fn compare(&self, op: CmpOp, a: &Val, b: &Val, float: bool) -> Truth {
        let (a, b) = (self.rep(a), self.rep(b));
        let graph = Graph::new(self, &[&a, &b]);
        if self.contradictory || graph.contradictory() {
            return Truth::Holds;
        }
        let le = |x: &Val, y: &Val, strict: bool| graph.entails(x, y, strict, float);
        let same = !float && a == b;
        let differ = self.differ.iter().any(|(x, y)| (*x == a && *y == b) || (*x == b && *y == a));
        // `x <= y` and `x != y` give `x < y`
        let lt = |x: &Val, y: &Val| le(x, y, true) || (differ && le(x, y, false));
        let lt_either = lt(&a, &b) || lt(&b, &a);
        let eq = same || (le(&a, &b, false) && le(&b, &a, false));
        let ne = differ || lt_either;
        let (holds, fails) = match op {
            CmpOp::Eq => (eq, ne),
            CmpOp::Ne => (ne, eq),
            CmpOp::Lt => (lt(&a, &b), le(&b, &a, false) || same),
            CmpOp::Le => (le(&a, &b, false) || same, lt(&b, &a)),
            CmpOp::Gt => (lt(&b, &a), le(&a, &b, false) || same),
            CmpOp::Ge => (le(&b, &a, false) || same, lt(&a, &b)),
        };
        match (holds, fails) {
            (true, _) => Truth::Holds,
            (false, true) => Truth::Fails,
            (false, false) => Truth::Unknown,
        }
    }
}

impl Known {
    /// Whether `a op b + k` holds, fails or is unknown at the point. Offsets come from the arithmetic of preconditions
    /// (`i + 1 < n`): `k` is 0 for floats, which go through [`Known::compare`].
    pub fn compare_offset(&self, op: CmpOp, a: &Val, b: &Val, k: i128, float: bool) -> Truth {
        if k == 0 {
            return self.compare(op, a, b, float);
        }
        let (a, b) = (self.rep(a), self.rep(b));
        let graph = Graph::new(self, &[&a, &b]);
        if self.contradictory || graph.contradictory() {
            return Truth::Holds;
        }
        // `x <= y + w`
        // (an offset that does not fit `i128` is not known to hold)
        let le = |x: &Val, y: &Val, w: Option<i128>| w.is_some_and(|w| graph.at_most(x, y, w));
        let (at, below) = (Some(k), k.checked_sub(1));
        let (back, back_below) = (k.checked_neg(), k.checked_neg().and_then(|k| k.checked_sub(1)));
        let (holds, fails) = match op {
            CmpOp::Le => (le(&a, &b, at), le(&b, &a, back_below)),
            CmpOp::Lt => (le(&a, &b, below), le(&b, &a, back)),
            CmpOp::Ge => (le(&b, &a, back), le(&a, &b, below)),
            CmpOp::Gt => (le(&b, &a, back_below), le(&a, &b, at)),
            CmpOp::Eq => (le(&a, &b, at) && le(&b, &a, back), le(&a, &b, below) || le(&b, &a, back_below)),
            CmpOp::Ne => (le(&a, &b, below) || le(&b, &a, back_below), le(&a, &b, at) && le(&b, &a, back)),
        };
        match (holds, fails) {
            (true, _) => Truth::Holds,
            (false, true) => Truth::Fails,
            (false, false) => Truth::Unknown,
        }
    }
}

/// The representative of `v` among the values that are the same.
fn find(parent: &FxHashMap<Val, Val>, v: &Val) -> Val {
    let mut r = v.clone();
    while let Some(p) = parent.get(&r) {
        r = p.clone();
    }
    r
}

/// The shortest paths between the values of a query and everything connected to them.
struct Graph {
    nodes: Vec<Val>,
    dist: Vec<Vec<Option<Weight>>>,
}

impl Graph {
    fn new(known: &Known, query: &[&Val]) -> Graph {
        let mut nodes: Vec<Val> = query.iter().map(|v| (*v).clone()).collect();
        for (a, b, _) in &known.edges {
            for v in [a, b] {
                if !nodes.contains(v) {
                    nodes.push(v.clone());
                }
            }
        }
        // the bounds of the integer values, as constants
        let mut extra = Vec::new();
        for v in &nodes {
            if let Some(Num::Int(lo, hi)) = known.nums.get(v) {
                extra.extend([Val::Int(*lo), Val::Int(*hi)]);
            }
        }
        for c in extra {
            if !nodes.contains(&c) {
                nodes.push(c);
            }
        }
        let n = nodes.len();
        let index: FxHashMap<&Val, usize> = nodes.iter().enumerate().map(|(i, v)| (v, i)).collect();
        let mut dist = vec![vec![None; n]; n];
        let relax = |d: &mut Vec<Vec<Option<Weight>>>, i: usize, j: usize, w: Weight| {
            if d[i][j].is_none_or(|old: Weight| w.implies(old) && w != old) {
                d[i][j] = Some(w);
            }
        };
        for (i, v) in nodes.iter().enumerate() {
            if !matches!(v, Val::Float(_)) && known.nums.get(v) != Some(&Num::Float) {
                dist[i][i] = Some(Weight { k: 0, strict: false });
            }
        }
        for (a, b, w) in &known.edges {
            relax(&mut dist, index[a], index[b], *w);
        }
        for (i, x) in nodes.iter().enumerate() {
            for (j, y) in nodes.iter().enumerate() {
                match (x, y) {
                    (Val::Int(p), Val::Int(q)) => {
                        if let Some(w) = Weight::between(*p, *q) {
                            relax(&mut dist, i, j, w);
                        }
                    }
                    (Val::Float(p), Val::Float(q)) if i != j => {
                        let (p, q) = (f64::from_bits(*p), f64::from_bits(*q));
                        if p <= q {
                            relax(&mut dist, i, j, Weight { k: 0, strict: p < q });
                        }
                    }
                    _ => {}
                }
            }
            if let Some(Num::Int(lo, hi)) = known.nums.get(x) {
                relax(&mut dist, index[&Val::Int(*lo)], i, Weight { k: 0, strict: false });
                relax(&mut dist, i, index[&Val::Int(*hi)], Weight { k: 0, strict: false });
            }
        }
        for m in 0..n {
            for i in 0..n {
                let Some(im) = dist[i][m] else { continue };
                for j in 0..n {
                    if let Some(w) = dist[m][j].and_then(|mj| im.add(mj)) {
                        relax(&mut dist, i, j, w);
                    }
                }
            }
        }
        Graph { nodes, dist }
    }

    /// Whether some value is smaller than itself: the point is unreachable.
    fn contradictory(&self) -> bool {
        (0..self.nodes.len()).any(|i| self.dist[i][i].is_some_and(|w| w.implies(Weight { k: 0, strict: true }) || w.k < 0))
    }

    /// Whether `a <= b` (`a < b` if `strict`) follows.
    fn entails(&self, a: &Val, b: &Val, strict: bool, float: bool) -> bool {
        let (Some(i), Some(j)) = (self.position(a), self.position(b)) else { return false };
        let wanted = match (strict, float) {
            (true, false) => Weight { k: -1, strict: false },
            _ => Weight { k: 0, strict },
        };
        self.dist[i][j].is_some_and(|w| w.implies(wanted))
    }

    /// Whether the integer constraint `a <= b + k` follows.
    fn at_most(&self, a: &Val, b: &Val, k: i128) -> bool {
        let (Some(i), Some(j)) = (self.position(a), self.position(b)) else { return false };
        self.dist[i][j].is_some_and(|w| w.implies(Weight { k, strict: false }))
    }

    fn position(&self, v: &Val) -> Option<usize> {
        self.nodes.iter().position(|x| x == v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::mir::{Local, Place};

    fn at(l: u32) -> Val {
        Val::At(Place::local(Local(l)))
    }

    fn known(facts: &[Fact], nums: &[(Val, Num)]) -> Known {
        Known::new(facts, nums.iter().cloned().collect())
    }

    const U32: Num = Num::Int(0, u32::MAX as i128);

    #[test]
    fn comparisons_follow_from_orders_constants_and_type_bounds() {
        // x > 10 (x <= y - 1 with the constant y = 10 reversed: 10 <= x - 1)
        let k = known(&[Fact::Le { a: Val::Int(10), b: at(1), k: -1, strict: false }], &[(at(1), U32)]);
        assert_eq!(k.compare(CmpOp::Ne, &at(1), &Val::Int(0), false), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Ge, &at(1), &Val::Int(11), false), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Lt, &at(1), &Val::Int(5), false), Truth::Fails);
        assert_eq!(k.compare(CmpOp::Lt, &at(1), &Val::Int(50), false), Truth::Unknown);
        // unsigned values are not negative
        let k = known(&[], &[(at(1), U32)]);
        assert_eq!(k.compare(CmpOp::Ge, &at(1), &Val::Int(0), false), Truth::Holds);
    }

    #[test]
    fn copies_and_chains_of_orders() {
        // _2 is a copy of _1, _1 < _3, _3 <= _4: _2 < _4
        let facts = [
            Fact::Same(at(2), at(1)),
            Fact::Le { a: at(1), b: at(3), k: -1, strict: false },
            Fact::Le { a: at(3), b: at(4), k: 0, strict: false },
        ];
        let k = known(&facts, &[]);
        assert_eq!(k.compare(CmpOp::Lt, &at(2), &at(4), false), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Ne, &at(4), &at(2), false), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Ge, &at(2), &at(4), false), Truth::Fails);
    }

    #[test]
    fn comparisons_with_offsets() {
        // _1 < _2 (_1 <= _2 - 1), _2 <= 100
        let facts = [Fact::Le { a: at(1), b: at(2), k: -1, strict: false }, Fact::Le { a: at(2), b: Val::Int(100), k: 0, strict: false }];
        let k = known(&facts, &[(at(1), U32), (at(2), U32)]);
        // _1 + 1 <= _2
        assert_eq!(k.compare_offset(CmpOp::Le, &at(1), &at(2), -1, false), Truth::Holds);
        // _1 + 2 <= _2 is unknown, _1 >= _2 + 0 fails, _1 == _2 + 5 fails
        assert_eq!(k.compare_offset(CmpOp::Le, &at(1), &at(2), -2, false), Truth::Unknown);
        assert_eq!(k.compare_offset(CmpOp::Eq, &at(1), &at(2), 5, false), Truth::Fails);
        assert_eq!(k.compare_offset(CmpOp::Ne, &at(1), &at(2), 5, false), Truth::Holds);
        // _1 <= 99 - 1 + 1: _1 < 100
        assert_eq!(k.compare_offset(CmpOp::Lt, &at(1), &Val::Int(99), 1, false), Truth::Holds);
        assert_eq!(k.compare_offset(CmpOp::Gt, &at(2), &at(1), 0, false), Truth::Holds);
        assert_eq!(k.compare_offset(CmpOp::Ge, &at(2), &at(1), 1, false), Truth::Holds);
        assert_eq!(k.compare_offset(CmpOp::Gt, &at(2), &at(1), 1, false), Truth::Unknown);
    }

    #[test]
    fn floats_are_not_reflexive() {
        let k = known(&[Fact::Same(at(2), at(1))], &[(at(1), Num::Float), (at(2), Num::Float)]);
        // `x == x` fails for NaN
        assert_eq!(k.compare(CmpOp::Eq, &at(2), &at(1), true), Truth::Unknown);
        let k = known(&[Fact::Ne(at(1), Val::Float(0f64.to_bits()))], &[(at(1), Num::Float)]);
        assert_eq!(k.compare(CmpOp::Ne, &at(1), &Val::Float(0f64.to_bits()), true), Truth::Holds);
        let k = known(&[], &[]);
        let (zero, one) = (Val::Float(0f64.to_bits()), Val::Float(1f64.to_bits()));
        assert_eq!(k.compare(CmpOp::Lt, &zero, &one, true), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Ne, &zero, &zero, true), Truth::Fails);
    }

    #[test]
    fn contradictions_make_everything_hold() {
        let facts = [Fact::Same(at(1), Val::Int(0)), Fact::Same(at(1), Val::Int(1))];
        assert_eq!(known(&facts, &[]).compare(CmpOp::Eq, &at(1), &Val::Int(7), false), Truth::Holds);
        let facts = [Fact::Le { a: at(1), b: at(2), k: -1, strict: false }, Fact::Le { a: at(2), b: at(1), k: 0, strict: false }];
        assert_eq!(known(&facts, &[]).compare(CmpOp::Eq, &at(3), &Val::Int(7), false), Truth::Holds);
    }

    #[test]
    fn constants_whose_difference_does_not_fit_prove_nothing() {
        // `x <= P`, `Q <= y` and `x <= y`, where `P - Q` does not fit `i128`
        let le = |a: Val, b: Val| Fact::Le { a, b, k: 0, strict: false };
        let (p, q) = (i128::from(u64::MAX) << 63, -i128::from(u64::MAX));
        assert_eq!(p.checked_sub(q), None);
        let k = known(&[le(at(1), Val::Int(p)), le(Val::Int(q), at(2)), le(at(1), at(2))], &[(at(3), U32)]);
        assert_eq!(k.compare(CmpOp::Ne, &at(3), &Val::Int(0), false), Truth::Unknown);
        assert_eq!(k.compare(CmpOp::Le, &at(1), &Val::Int(p), false), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Ge, &at(2), &Val::Int(q), false), Truth::Holds);
    }

    #[test]
    fn sums_of_weights_are_never_rounded_to_a_tighter_bound() {
        let w = |k| Weight { k, strict: false };
        assert_eq!(w(3).add(w(-5)), Some(w(-2)));
        // too large: no constraint; too small: the smallest one is still true
        assert_eq!(w(i128::MAX).add(w(1)), None);
        assert_eq!(w(i128::MIN).add(w(-1)), Some(w(i128::MIN)));
        assert_eq!(Weight::between(i128::MAX, -1), None);
        assert_eq!(Weight::between(i128::MIN, 1), None);
        // an offset that cannot be negated is not known to hold either way
        let k = known(&[Fact::Le { a: at(1), b: Val::Int(i128::MAX), k: -1, strict: false }], &[]);
        assert_eq!(k.compare_offset(CmpOp::Le, &at(1), &Val::Int(0), i128::MIN, false), Truth::Unknown);
        assert_eq!(k.compare_offset(CmpOp::Gt, &at(1), &Val::Int(0), i128::MIN, false), Truth::Unknown);
    }
}
