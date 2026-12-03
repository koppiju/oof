//! What the facts of the bounds analysis say about the order of two values: `x < y` and `x <= y` follow from chains
//! of `Lt` and `Le` facts, where locals that are equal (`Eq`), constants and lengths of the same sequence are the
//! same value.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::{Fact, State, Val};
use crate::datastructures::ir::mir::{Local, Place};

/// The order facts of a state, with the values they relate made canonical.
pub(super) struct Order {
    /// a representative of every class of equal locals
    canon: BTreeMap<Local, Local>,
    /// the constant of a canonical value, if known
    consts: HashMap<Val, u128>,
    /// the sequences whose length a canonical value is
    lens: HashMap<Val, Vec<Place>>,
    /// `(x, y, strict)`: `x < y` (strict) or `x <= y`, between canonical values
    edges: Vec<(Val, Val, bool)>,
}

impl Order {
    pub(super) fn new(s: &State) -> Order {
        let mut parent: BTreeMap<Local, Local> = BTreeMap::new();
        fn find(p: &BTreeMap<Local, Local>, x: Local) -> Local {
            let mut r = x;
            while let Some(&q) = p.get(&r) {
                if q == r {
                    break;
                }
                r = q;
            }
            r
        }
        // the locals that hold the length of a sequence known to be `base + k`
        let lengths = |seq: &Place| -> Vec<Local> {
            let of_seq = |f: &Fact| match f {
                Fact::LenOf(a, q) if q == seq => Some(*a),
                _ => None,
            };
            s.iter().filter_map(of_seq).collect()
        };
        let mut equal: Vec<(Local, Local)> = Vec::new();
        for f in s {
            match f {
                Fact::Eq(a, b) => equal.push((*a, *b)),
                Fact::LenIs { seq, base: Some(c), k: 0 } => equal.extend(lengths(seq).into_iter().map(|a| (a, *c))),
                _ => {}
            }
        }
        for (a, b) in equal {
            let (ra, rb) = (find(&parent, a), find(&parent, b));
            if ra != rb {
                parent.insert(ra, rb);
            }
        }
        let locals: HashSet<Local> = parent.keys().copied().collect();
        let canon: BTreeMap<Local, Local> = locals.into_iter().map(|l| (l, find(&parent, l))).collect();
        let mut o = Order { canon, consts: HashMap::new(), lens: HashMap::new(), edges: Vec::new() };
        for f in s {
            match f {
                Fact::Const(a, c) => {
                    let v = o.canonical(&Val::L(*a));
                    o.consts.insert(v, *c);
                }
                Fact::LenOf(a, p) => {
                    let v = o.canonical(&Val::L(*a));
                    o.lens.entry(v).or_default().push(p.clone());
                }
                Fact::Lt(x, y) | Fact::Le(x, y) | Fact::Checked { index: x, len: y, .. } => {
                    let (x, y) = (o.canonical(x), o.canonical(y));
                    o.edges.push((x, y, !matches!(f, Fact::Le(..))));
                }
                // a length known to be `k`, or `c + k` with `k >= 1` (above `c`)
                Fact::LenIs { seq, base, k } => {
                    for a in lengths(seq) {
                        let a = o.canonical(&Val::L(a));
                        match base {
                            None => {
                                o.consts.insert(a, *k);
                            }
                            Some(c) if *k >= 1 => o.edges.push((o.canonical(&Val::L(*c)), a, true)),
                            Some(_) => {}
                        }
                    }
                }
                _ => {}
            }
        }
        o
    }

    fn canonical(&self, v: &Val) -> Val {
        match v {
            Val::L(l) => Val::L(self.canon.get(l).copied().unwrap_or(*l)),
            c => c.clone(),
        }
    }

    fn constant(&self, v: &Val) -> Option<u128> {
        match v {
            Val::C(c) => Some(*c),
            l => self.consts.get(l).copied(),
        }
    }

    /// Whether the canonical values are the same value: equal, the same constant, or lengths of one sequence.
    fn same(&self, a: &Val, b: &Val) -> bool {
        if a == b {
            return true;
        }
        if let (Some(x), Some(y)) = (self.constant(a), self.constant(b)) {
            return x == y;
        }
        matches!((self.lens.get(a), self.lens.get(b)), (Some(pa), Some(pb)) if pa.iter().any(|p| pb.contains(p)))
    }

    /// Whether `a <= b` holds directly: the same value, or constants in that order.
    fn at_most(&self, a: &Val, b: &Val, strict: bool) -> bool {
        match (self.constant(a), self.constant(b)) {
            (Some(x), Some(y)) => if strict { x < y } else { x <= y },
            _ => !strict && self.same(a, b),
        }
    }

    /// Whether `a < b` (`strict`) or `a <= b` follows from the facts.
    pub(super) fn holds(&self, a: &Val, b: &Val, strict: bool) -> bool {
        let (a, b) = (self.canonical(a), self.canonical(b));
        if self.at_most(&a, &b, strict) {
            return true;
        }
        // the values reachable from `a` over the order edges, and whether a strict edge was taken
        let mut seen: HashSet<(Val, bool)> = HashSet::new();
        let mut work = vec![(a.clone(), false)];
        while let Some((v, through_strict)) = work.pop() {
            if !seen.insert((v.clone(), through_strict)) {
                continue;
            }
            for (x, y, st) in &self.edges {
                if !self.at_most(&v, x, false) {
                    continue;
                }
                let now_strict = through_strict || *st;
                if self.at_most(y, &b, strict && !now_strict) {
                    return true;
                }
                work.push((y.clone(), now_strict));
            }
        }
        // integers: `c <= b` for a positive constant `c` is `c - 1 < b`, and `c < b` is `c + 1 <= b` (`9 < n` follows
        // from `10 <= n`)
        match self.constant(&a) {
            Some(c) if !strict && c > 0 => self.holds(&Val::C(c - 1), &b, true),
            Some(c) if strict && c < u128::MAX => self.holds_from_constant(c + 1, &b),
            _ => false,
        }
    }

    /// Whether `c <= b` follows from the order edges, for a constant `c` (without stepping back to `c - 1 < b`, which
    /// would undo the step from `c - 1 < b` to `c <= b`).
    fn holds_from_constant(&self, c: u128, b: &Val) -> bool {
        let b = self.canonical(b);
        if self.at_most(&Val::C(c), &b, false) {
            return true;
        }
        self.edges.iter().any(|(x, y, _)| self.at_most(&Val::C(c), x, false) && self.reaches(y, &b))
    }

    /// Whether `a <= b` follows by order edges alone (no constants on the way but at the start).
    fn reaches(&self, a: &Val, b: &Val) -> bool {
        let mut seen: HashSet<Val> = HashSet::new();
        let mut work = vec![a.clone()];
        while let Some(v) = work.pop() {
            if self.at_most(&v, b, false) {
                return true;
            }
            if !seen.insert(v.clone()) {
                continue;
            }
            work.extend(self.edges.iter().filter(|(x, _, _)| self.at_most(&v, x, false)).map(|(_, y, _)| y.clone()));
        }
        false
    }

    /// Whether the two values are known to be the same value.
    pub(super) fn equal(&self, a: &Val, b: &Val) -> bool {
        self.same(&self.canonical(a), &self.canonical(b))
    }

    /// The constant the value is known to be.
    pub(super) fn constant_of(&self, v: &Val) -> Option<u128> {
        self.constant(&self.canonical(v))
    }

    /// A sequence whose length the value is known to be.
    pub(super) fn sequence_of(&self, v: &Val) -> Option<&Place> {
        self.lens.get(&self.canonical(v)).and_then(|ps| ps.first())
    }

    /// Whether `a < y` holds for some value `y` (of the type of `a`, as the operands of a comparison have one type):
    /// then `a + 1` cannot overflow.
    pub(super) fn below_some_value(&self, a: &Val) -> bool {
        let a = self.canonical(a);
        self.edges.iter().any(|(x, _, strict)| *strict && self.same(x, &a))
    }
}
