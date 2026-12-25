//! Entailment: whether a comparison follows from what is known about the values at a program point.
//!
//! What is known ([`Known`]) is a set of values that are *the same* (copies), *order constraints* `a <= b + k`
//! (`a < b + k` for floats) and *differences* `a != b`. A query is decided over the graph whose nodes are the
//! values (one node per class of the same values) and whose edges are the order constraints, completed by the
//! constraints between constants and the bounds of the integer types: `a <= b + k` follows if the shortest path from
//! `a` to `b` is at most `k` (difference constraints; Floyd–Warshall over the few values of a query). A difference
//! from an end of an integer type's range is an order too: `n != 0` of an unsigned `n` is `1 <= n`.
//!
//! *Floats.* A float may be NaN, which is not even equal to itself: two copies of a float are the same value, but
//! `x <= x` does not hold. Order edges between floats only come from comparisons that held (no NaN involved),
//! and the path from a float that may be NaN to itself is not assumed to be empty: only from constants other than NaN.
//! `x != y` holds for NaN: that a float differs from itself is a contradiction only if it is a constant other than NaN.
//!
//! *Contradictions.* A negative cycle (`a < a`) means that no execution reaches the point: everything holds there.
//!
//! *Calls* (D213). Two calls of the same `@pure` function whose arguments are the same values are the same value
//! (congruence): classes are merged until no two calls with arguments in the same classes are apart. A link argument
//! `Ref(p)` counts as the value at `p`: a `@pure` function reads through a link but never takes an address or makes a
//! raw pointer (`report::capabilities::purity`), so links to places with the same value give the same *value* as
//! result. A result that is itself a link (or reaches memory through one) could still differ by identity
//! (`pick(&a)` and `pick(&b)` link to different places): the facts name only calls whose results are plain values
//! (`Facts::record_call`; conditions compare primitive values only).

use super::facts::{Fact, Val};
use crate::datastructures::types::conditions::CmpOp;
use crate::datastructures::types::def::DefId;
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
/// down: that would be a tighter order than the one that follows. Constants reach that far: the hull of the exact
/// product of two `u64` values is close to 2^127.
pub(crate) fn path_offset(k1: i128, k2: i128) -> Option<i128> {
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
                contradictory |= union(&mut parent, a, b);
            }
        }
        let mut calls = Vec::new();
        for v in facts.iter().flat_map(|f| f.vals()).chain(nums.keys()) {
            collect_calls(v, &mut calls);
        }
        // (in order: the classes do not depend on the order of the hash map; each once)
        calls.sort();
        calls.dedup();
        contradictory |= congruence(&mut parent, &calls);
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
        // constants need no bounds; values that are the same lie in the ranges of all their types
        for (v, num) in nums {
            let r = rep(&v);
            if !r.is_const() {
                known.nums.entry(r).and_modify(|n| *n = n.meet(num)).or_insert(num);
            }
        }
        known.contradictory |= known.differ.iter().any(|(a, b)| a == b && known.equals_itself(a));
        let ends: Vec<(Val, Val, Weight)> = known.differ.iter().flat_map(|(a, b)| known.past_end(a, b)).collect();
        known.edges.extend(ends);
        known
    }

    /// Whether the representative `v` is known to be equal to itself: every value but NaN, which a float may be.
    fn equals_itself(&self, v: &Val) -> bool {
        match v {
            Val::Float(bits) => !f64::from_bits(*bits).is_nan(),
            _ => self.nums.get(v) != Some(&Num::Float),
        }
    }

    /// The order that `x != y` gives where `y` is a constant at an end of the range of `x`'s type (or the other way
    /// round): `x` lies inside the range then (`n != 0` of an unsigned `n` gives `1 <= n`, which `d.max(n)` passes on
    /// to its result).
    fn past_end(&self, x: &Val, y: &Val) -> Option<(Val, Val, Weight)> {
        let exact = |k| Weight { k, strict: false };
        let (x, c) = match (x, y) {
            (x, Val::Int(c)) | (Val::Int(c), x) => (x, *c),
            _ => return None,
        };
        let Some(Num::Int(lo, hi)) = self.nums.get(x).copied() else { return None };
        match c {
            _ if lo == hi => None,
            c if c == lo => Some((Val::Int(lo + 1), x.clone(), exact(0))),
            c if c == hi => Some((x.clone(), Val::Int(hi - 1), exact(0))),
            _ => None,
        }
    }

    /// The integer constant that `v` is the same as, if there is one.
    pub fn constant(&self, v: &Val) -> Option<i128> {
        match self.rep(v) {
            Val::Int(c) => Some(c),
            _ => None,
        }
    }

    /// The representative of the class of the values that are the same as `v`.
    pub fn rep(&self, v: &Val) -> Val {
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
        // `x <= y + w`; an offset that does not fit is not known to hold
        let le = |x: &Val, y: &Val, w: Option<i128>| w.is_some_and(|w| graph.at_most(x, y, w));
        // `k`, `k - 1`, `-k` and `-k - 1`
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

impl Known {
    /// The constant bounds `lo <= v <= hi` that follow for each of `vals` (at least those of its type, if it has a
    /// kind of number), or `None` if the point is unreachable (contradictory facts). A bound is the tightest of the
    /// paths between the value and the constants: `v <= c + k` gives `v <= c + k`, `c <= v + k` gives `c - k <= v`.
    pub fn bounds(&self, vals: &[&Val]) -> Option<Vec<(Option<i128>, Option<i128>)>> {
        let reps: Vec<Val> = vals.iter().map(|v| self.rep(v)).collect();
        let graph = Graph::new(self, &reps.iter().collect::<Vec<_>>());
        if self.contradictory || graph.contradictory() {
            return None;
        }
        Some(reps.iter().map(|v| graph.constant_bounds(v)).collect())
    }
}

impl Known {
    /// The tightest integer constraints between the values `vals`: `d[i][j] = Some(k)` if `vals[i] <= vals[j] + k`
    /// follows (`None` if no bound does), or `None` if the point is unreachable (contradictory facts). The paths
    /// run through every value of the facts, the constants and the bounds of the types (difference constraints).
    pub fn distances(&self, vals: &[Val]) -> Option<Vec<Vec<Option<i128>>>> {
        let reps: Vec<Val> = vals.iter().map(|v| self.rep(v)).collect();
        let graph = Graph::new(self, &reps.iter().collect::<Vec<_>>());
        if self.contradictory || graph.contradictory() {
            return None;
        }
        let at: Vec<Option<usize>> = reps.iter().map(|v| graph.position(v)).collect();
        let weight = |i: usize, j: usize| graph.weight(at[i]?, at[j]?).filter(|w| !w.strict).map(|w| w.k);
        Some((0..vals.len()).map(|i| (0..vals.len()).map(|j| weight(i, j)).collect()).collect())
    }
}

/// Merges the classes of `a` and `b`; whether that makes two different constants the same (a contradiction).
fn union(parent: &mut FxHashMap<Val, Val>, a: &Val, b: &Val) -> bool {
    let (ra, rb) = (find(parent, a), find(parent, b));
    if ra == rb {
        return false;
    }
    // constants are the representatives of their classes
    let (keep, other) = if rb.is_const() { (rb, ra) } else { (ra, rb) };
    let contradiction = keep.is_const() && other.is_const();
    parent.insert(other, keep);
    contradiction
}

/// The calls among `v` and its arguments, appended to `out` (with repetitions: the caller sorts them out).
fn collect_calls(v: &Val, out: &mut Vec<Val>) {
    if let Val::Call(_, args) = v {
        for a in args {
            collect_calls(a, out);
        }
        out.push(v.clone());
    }
}

/// Merges the classes of the calls of the same function with arguments in the same classes, until none are apart;
/// whether that makes two different constants the same.
fn congruence(parent: &mut FxHashMap<Val, Val>, calls: &[Val]) -> bool {
    let mut contradiction = false;
    loop {
        let mut changed = false;
        let mut seen: FxHashMap<(DefId, Vec<Val>), Val> = FxHashMap::default();
        for c in calls {
            let Val::Call(f, args) = c else { continue };
            let arg = |a: &Val| match a {
                Val::Ref(p) => find(parent, &Val::At(p.clone())),
                a => find(parent, a),
            };
            let key = (*f, args.iter().map(arg).collect::<Vec<_>>());
            match seen.get(&key) {
                Some(other) if find(parent, other) != find(parent, c) => {
                    contradiction |= union(parent, other, c);
                    changed = true;
                }
                Some(_) => {}
                None => {
                    seen.insert(key, c.clone());
                }
            }
        }
        if !changed {
            return contradiction;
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
    /// the position of every value in `nodes` (a value is a node once)
    index: FxHashMap<Val, usize>,
    /// the shortest paths, row by row: `dist[i * n + j]` is the tightest `w` with `nodes[i] <= nodes[j] + w`
    dist: Vec<Option<Weight>>,
}

impl Graph {
    fn new(known: &Known, query: &[&Val]) -> Graph {
        let mut graph = Graph { nodes: Vec::new(), index: FxHashMap::default(), dist: Vec::new() };
        // (one node per value: a query may name a value twice)
        for v in query.iter().copied().chain(known.edges.iter().flat_map(|(a, b, _)| [a, b])) {
            graph.add_node(v);
        }
        // the bounds of the integer values, as constants
        let mut extra = Vec::new();
        for v in &graph.nodes {
            if let Some(Num::Int(lo, hi)) = known.nums.get(v) {
                extra.extend([Val::Int(*lo), Val::Int(*hi)]);
            }
        }
        for c in &extra {
            graph.add_node(c);
        }
        let n = graph.nodes.len();
        let (nodes, index) = (&graph.nodes, &graph.index);
        let mut dist = vec![None; n * n];
        let relax = |d: &mut [Option<Weight>], i: usize, j: usize, w: Weight| {
            let ij = &mut d[i * n + j];
            if ij.is_none_or(|old: Weight| w.implies(old) && w != old) {
                *ij = Some(w);
            }
        };
        // every value but a float that may be NaN is at most itself (a float constant is a number: `0.0 != 0.0` fails)
        for (i, v) in nodes.iter().enumerate() {
            if known.equals_itself(v) {
                dist[i * n + i] = Some(Weight { k: 0, strict: false });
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
        // (Floyd–Warshall, in the order of the nodes)
        for m in 0..n {
            for i in 0..n {
                let Some(im) = dist[i * n + m] else { continue };
                for j in 0..n {
                    if let Some(w) = dist[m * n + j].and_then(|mj| im.add(mj)) {
                        relax(&mut dist, i, j, w);
                    }
                }
            }
        }
        graph.dist = dist;
        graph
    }

    /// Adds `v` as the next node, unless it is one already.
    fn add_node(&mut self, v: &Val) {
        if !self.index.contains_key(v) {
            self.index.insert(v.clone(), self.nodes.len());
            self.nodes.push(v.clone());
        }
    }

    /// The tightest `w` with `nodes[i] <= nodes[j] + w`, if one follows.
    fn weight(&self, i: usize, j: usize) -> Option<Weight> {
        self.dist[i * self.nodes.len() + j]
    }

    /// Whether some value is smaller than itself: the point is unreachable.
    fn contradictory(&self) -> bool {
        (0..self.nodes.len()).any(|i| self.weight(i, i).is_some_and(|w| w.implies(Weight { k: 0, strict: true }) || w.k < 0))
    }

    /// Whether `a <= b` (`a < b` if `strict`) follows.
    fn entails(&self, a: &Val, b: &Val, strict: bool, float: bool) -> bool {
        let (Some(i), Some(j)) = (self.position(a), self.position(b)) else { return false };
        let wanted = match (strict, float) {
            (true, false) => Weight { k: -1, strict: false },
            _ => Weight { k: 0, strict },
        };
        self.weight(i, j).is_some_and(|w| w.implies(wanted))
    }

    /// Whether the integer constraint `a <= b + k` follows.
    fn at_most(&self, a: &Val, b: &Val, k: i128) -> bool {
        let (Some(i), Some(j)) = (self.position(a), self.position(b)) else { return false };
        self.weight(i, j).is_some_and(|w| w.implies(Weight { k, strict: false }))
    }

    /// The tightest constant bounds of the value `v` (a node of the graph): `(lo, hi)` with `lo <= v <= hi`.
    fn constant_bounds(&self, v: &Val) -> (Option<i128>, Option<i128>) {
        if let Val::Int(c) = v {
            return (Some(*c), Some(*c));
        }
        let Some(i) = self.position(v) else { return (None, None) };
        let (mut lo, mut hi) = (None::<i128>, None::<i128>);
        for (j, node) in self.nodes.iter().enumerate() {
            let Val::Int(c) = *node else { continue };
            // (integer constraints are never strict)
            // (integer constraints are never strict; a bound that does not fit is none: rounding it to the nearest
            // `i128` would make it tighter than what follows)
            let weight = |from: usize, to: usize| self.weight(from, to).filter(|w| !w.strict);
            if let Some(bound) = weight(i, j).and_then(|w| c.checked_add(w.k)) {
                hi = Some(hi.map_or(bound, |h| h.min(bound)));
            }
            if let Some(bound) = weight(j, i).and_then(|w| c.checked_sub(w.k)) {
                lo = Some(lo.map_or(bound, |l| l.max(bound)));
            }
        }
        (lo, hi)
    }

    fn position(&self, v: &Val) -> Option<usize> {
        self.index.get(v).copied()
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
    fn constant_bounds_follow_from_orders_and_type_bounds() {
        // _1 < 7, _2 == _1 + 3 (two orders), _3 a copy of 4
        let facts = [
            Fact::Le { a: at(1), b: Val::Int(7), k: -1, strict: false },
            Fact::Le { a: at(2), b: at(1), k: 3, strict: false },
            Fact::Le { a: at(1), b: at(2), k: -3, strict: false },
            Fact::Same(at(3), Val::Int(4)),
        ];
        let k = known(&facts, &[(at(1), U32), (at(2), U32), (at(4), U32)]);
        let bounds = k.bounds(&[&at(1), &at(2), &at(3), &at(4), &at(5)]);
        let all = (Some(0), Some(u32::MAX as i128));
        assert_eq!(bounds, Some(vec![(Some(0), Some(6)), (Some(3), Some(9)), (Some(4), Some(4)), all, (None, None)]));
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
        // a constant NaN differs from itself: no contradiction, from which everything would follow
        let nan = Val::Float(f64::NAN.to_bits());
        let k = known(&[Fact::Same(at(1), nan.clone()), Fact::Ne(at(1), at(1))], &[(at(1), Num::Float)]);
        assert_eq!(k.compare(CmpOp::Eq, &at(3), &Val::Int(7), false), Truth::Unknown);
        let k = known(&[Fact::Same(at(1), one.clone()), Fact::Ne(at(1), one)], &[(at(1), Num::Float)]);
        assert_eq!(k.compare(CmpOp::Eq, &at(3), &Val::Int(7), false), Truth::Holds);
        // the zeros are equal, but not the same value
        let minus = Val::Float((-0f64).to_bits());
        let k = known(&[], &[]);
        assert_eq!(k.compare(CmpOp::Eq, &minus, &zero, true), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Lt, &minus, &zero, true), Truth::Fails);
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
        // the hulls of an exact product and of an exact difference of two `u64` values, with `x <= y`:
        // `x <= P`, `Q <= y`, and `P - Q` does not fit `i128`
        let le = |a: Val, b: Val| Fact::Le { a, b, k: 0, strict: false };
        let (p, q) = (i128::from(u64::MAX) << 63, -i128::from(u64::MAX));
        assert_eq!(p.checked_sub(q), None);
        let k = known(&[le(at(1), Val::Int(p)), le(Val::Int(q), at(2)), le(at(1), at(2))], &[(at(3), U32)]);
        assert_eq!(k.compare(CmpOp::Ne, &at(3), &Val::Int(0), false), Truth::Unknown);
        assert_eq!(k.compare(CmpOp::Le, &at(1), &Val::Int(p), false), Truth::Holds);
        assert_eq!(k.compare(CmpOp::Ge, &at(2), &Val::Int(q), false), Truth::Holds);
        assert_eq!(k.bounds(&[&at(1), &at(2)]), Some(vec![(None, Some(p)), (Some(q), None)]));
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
