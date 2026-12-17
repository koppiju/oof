//! What the facts of the bounds analysis say about the order of two values: `x < y` and `x <= y` follow from chains
//! of `Lt` and `Le` facts, where locals that are equal (`Eq`), constants and lengths of the same sequence are the
//! same value, and so are the value of a place and a local holding it (`Loaded`).
//!
//! The values are made canonical first: a local known to hold a constant is that constant, and the other locals of
//! a class of equal locals (by `Eq`, lengths of one sequence, or loads of one place) are its representative; the
//! value of a place that a local holds is that local's canonical value. The order facts are then
//! the edges of a graph over canonical values, to which the order of the constants adds an edge from every constant
//! to every larger one; `x <= y` holds if `y` is reached from `x`, and `x < y` if a strict edge is on the way.
//!
//! Places are compared with their index locals replaced by the representatives of their classes of equal locals
//! ([`Indices`]): `a[i]` and `a[j]` are the same element where `i` and `j` are known to be equal, so the lengths
//! (and loaded values) of the two places are the same value (`for i in 0..this.v[b].len { this.v[b][i] }`, where
//! every access copies `b` into a temporary of its own).

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::hash::{Hash, Hasher};
use std::ops::Bound::{Excluded, Unbounded};
use std::rc::Rc;

use super::{Fact, State, Val};
use crate::datastructures::ir::mir::{Local, Place, Projection};
use crate::utils::fx_hash::FxHasher;

/// A bound of a value: the bounding value, and whether the order between the two is strict.
pub(super) type Bound = (Val, bool);

/// The order facts of a state, with the values they relate made canonical.
pub(super) struct Order {
    /// the canonical value of every local that has another name: its constant, or the representative of its class
    canon: BTreeMap<Local, Val>,
    /// a local holding the current value of the place of a `Val::P` (`Loaded`)
    loaded: BTreeMap<Place, Local>,
    /// the sequences whose length a canonical value is
    lens: BTreeMap<Val, Vec<Place>>,
    /// the values directly above a canonical value: `(y, strict)` for `x < y` (strict) or `x <= y`
    above: BTreeMap<Val, Vec<Bound>>,
    /// the values directly below a canonical value
    below: BTreeMap<Val, Vec<Bound>>,
    /// `(x, seq, strict)`: the canonical value `x` is below (strict) or at most the length of `seq`
    below_lengths: Vec<(Val, Place, bool)>,
    /// `(x, y)`: the canonical value `x` is at most `y + 1` (`AtMostNext`)
    next: Vec<(Val, Val)>,
    /// the locals that a fact names as strictly below another value (`i < n`, a passed check of `i`)
    strictly_bounded: Vec<Local>,
    /// the classes of index locals by which places are compared
    indices: Indices,
}

/// Classes of equal locals (union-find).
#[derive(Default, Clone)]
struct Classes(BTreeMap<Local, Local>);

/// The classes of locals known to be equal by `Eq` facts, by which places are compared: two places are the same if
/// they differ only in index locals of one class (both index the same element now).
#[derive(Clone)]
struct Indices(Classes);

impl Indices {
    /// The place with every index local replaced by the representative of its class.
    fn normalized<'p>(&self, q: &'p Place) -> Cow<'p, Place> {
        let renamed = |l: Local| self.0.find(l) != l;
        if !q.projection.iter().any(|p| matches!(p, Projection::Index(l) if renamed(*l))) {
            return Cow::Borrowed(q);
        }
        let projection = q.projection.iter().map(|p| match p {
            Projection::Index(l) => Projection::Index(self.0.find(*l)),
            other => other.clone(),
        });
        Cow::Owned(Place { projection: projection.collect(), ..q.clone() })
    }

    /// Whether the two places are the same place by the equal index locals.
    fn same(&self, p: &Place, q: &Place) -> bool {
        p == q || self.normalized(p) == self.normalized(q)
    }
}

impl Classes {
    fn find(&self, l: Local) -> Local {
        let mut root = l;
        while let Some(&parent) = self.0.get(&root) {
            if parent == root {
                break;
            }
            root = parent;
        }
        root
    }

    fn union(&mut self, a: Local, b: Local) {
        let (ra, rb) = (self.find(a), self.find(b));
        self.0.entry(rb).or_insert(rb);
        self.0.insert(ra, rb);
    }
}

/// Whether [`Order::of_facts`] reads the fact: an equality, a constant, a length, a loaded value or an order. (Not the
/// comparisons, computations, booleans, implications and held locks.)
fn relates_values(f: &Fact) -> bool {
    match f {
        Fact::Eq(..) | Fact::Const(..) | Fact::LenOf(..) | Fact::Loaded(..) | Fact::LenIs { .. } => true,
        Fact::BelowLen { .. } | Fact::Lt(..) | Fact::Le(..) | Fact::AtMostNext(..) | Fact::Checked { .. } => true,
        Fact::Cmp(..) | Fact::Computed(..) | Fact::SumAtMost { .. } | Fact::False(_) | Fact::True(_) => false,
        Fact::When(..) | Fact::Unless(..) | Fact::Held(_) => false,
    }
}

/// The most orders [`RecentOrders`] keeps.
const RECENT: usize = 64;

/// The orders of the states an analysis asked about last, by the facts they are built from
/// ([`relates_values`]). An analysis asks again about states with the same such facts: a block analysed again whose
/// first statements change no order, consecutive statements that change only comparisons and implications, both
/// states of a join and then the state after it. The order is a function of these facts alone, so a state whose
/// facts are those of a kept order gets that order.
#[derive(Default)]
pub(super) struct RecentOrders(RefCell<VecDeque<Recent>>);

/// An order of [`RecentOrders`] with the facts it was built from and their hash.
struct Recent {
    hash: u64,
    facts: Vec<Fact>,
    order: Rc<Order>,
}

impl RecentOrders {
    /// The order of the facts of `s`: a kept one if it was built from the same facts, else a new one, which
    /// replaces the oldest kept one.
    pub(super) fn of(&self, s: &State) -> Rc<Order> {
        let facts = || s.iter().filter(|f| relates_values(f));
        let mut hasher = FxHasher::default();
        facts().for_each(|f| f.hash(&mut hasher));
        let hash = hasher.finish();
        let mut recent = self.0.borrow_mut();
        if let Some(r) = recent.iter().find(|r| r.hash == hash && r.facts.iter().eq(facts())) {
            return r.order.clone();
        }
        let facts: Vec<Fact> = facts().cloned().collect();
        let order = Rc::new(Order::of_facts(&facts));
        if recent.len() == RECENT {
            recent.pop_front();
        }
        recent.push_back(Recent { hash, facts, order: order.clone() });
        order
    }
}

impl Order {
    /// The order of the facts that relate values (those [`relates_values`] selects), in the order of the state.
    fn of_facts(s: &[Fact]) -> Order {
        // (the passes below walk the facts several times)
        let mut classes = Classes::default();
        for f in s {
            if let Fact::Eq(a, b) = f {
                classes.union(*a, *b)
            }
        }
        let indices = Indices(classes.clone());
        // the locals that hold the length of each sequence
        let mut holders: BTreeMap<Cow<Place>, Vec<Local>> = BTreeMap::new();
        for f in s {
            if let Fact::LenOf(a, seq) = f {
                holders.entry(indices.normalized(seq)).or_default().push(*a);
            }
        }
        let lengths =
            |seq: &Place| holders.get(indices.normalized(seq).as_ref()).map(Vec::as_slice).unwrap_or_default();
        // the locals that hold the value of each place
        let mut loaders: BTreeMap<Cow<Place>, Vec<Local>> = BTreeMap::new();
        for f in s {
            if let Fact::Loaded(a, q) = f {
                loaders.entry(indices.normalized(q)).or_default().push(*a);
            }
        }
        for f in s {
            if let Fact::LenIs { seq, base: Some(c), k: 0 } = f {
                lengths(seq).iter().for_each(|a| classes.union(*a, *c))
            }
        }
        for same in holders.values().chain(loaders.values()) {
            same.iter().for_each(|a| classes.union(*a, same[0]));
        }
        // the constant of a class (of the first fact that gives one, where facts of code that is not reached
        // contradict each other)
        let mut constants: BTreeMap<Local, u128> = BTreeMap::new();
        for f in s {
            match f {
                Fact::Const(a, c) => {
                    constants.entry(classes.find(*a)).or_insert(*c);
                }
                Fact::LenIs { seq, base: None, k } => {
                    for a in lengths(seq) {
                        constants.entry(classes.find(*a)).or_insert(*k);
                    }
                }
                _ => {}
            }
        }
        let named = classes.0.keys().chain(constants.keys()).copied();
        let canonical_of = |l: Local| {
            let class = classes.find(l);
            constants.get(&class).map_or(Val::L(class), |c| Val::C(*c))
        };
        let canon: BTreeMap<Local, Val> = named.map(|l| (l, canonical_of(l))).filter(|(l, v)| Val::L(*l) != *v).collect();
        let loaded = loaders.into_iter().map(|(q, ls)| (q.into_owned(), ls[0])).collect();
        let (lens, above, below) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        let (below_lengths, next, strictly_bounded) = (Vec::new(), Vec::new(), Vec::new());
        let indices = indices.clone();
        let mut o = Order { canon, loaded, lens, above, below, below_lengths, next, strictly_bounded, indices };
        for f in s {
            match f {
                Fact::LenOf(a, seq) => o.lens.entry(o.canonical(&Val::L(*a))).or_default().push(seq.clone()),
                Fact::Lt(x, y) | Fact::Le(x, y) | Fact::Checked { index: x, len: y, .. } => {
                    let strict = !matches!(f, Fact::Le(..));
                    if let (true, Val::L(l)) = (strict, x) {
                        o.strictly_bounded.push(*l);
                    }
                    o.edge(x, y, strict)
                }
                // a value below a length is below every local that holds that length
                Fact::BelowLen { x, seq, strict } => {
                    lengths(seq).iter().for_each(|a| o.edge(x, &Val::L(*a), *strict));
                    o.below_lengths.push((o.canonical(x), seq.clone(), *strict));
                }
                // a length known to be `c + k` with `k >= 1` is above `c`
                Fact::LenIs { seq, base: Some(c), k } if *k >= 1 => {
                    lengths(seq).iter().for_each(|a| o.edge(&Val::L(*c), &Val::L(*a), true))
                }
                Fact::AtMostNext(x, y) => o.next.push((o.canonical(x), o.canonical(y))),
                _ => {}
            }
        }
        o.add_successor_bounds();
        o
    }

    /// For every `x <= y + 1`: `x <= z` for the values `z` above `y` with a strict order on the way (`y + 1 <= z`),
    /// and `x <= len(seq)` for the lengths strictly above `y`. (Only the facts that are not themselves of this form
    /// are followed, so the result does not depend on the order of the facts.)
    fn add_successor_bounds(&mut self) {
        let mut edges = Vec::new();
        let mut lengths = Vec::new();
        for (x, y) in &self.next {
            if let Val::C(c) = y {
                edges.push((x.clone(), Val::C(c.saturating_add(1))));
            }
            let reached = self.reached_from(y);
            edges.extend(reached.iter().filter(|(_, strict)| *strict).map(|(z, _)| (x.clone(), z.clone())));
            for (v, seq, below_strict) in &self.below_lengths {
                if reached.iter().any(|(z, strict)| z == v && (*strict || *below_strict)) {
                    lengths.push((x.clone(), seq.clone()));
                }
            }
        }
        for (x, z) in edges {
            self.edge(&x, &z, false);
        }
        self.below_lengths.extend(lengths.into_iter().map(|(x, seq)| (x, seq, false)));
    }

    /// The canonical values reached from the canonical value `a` by the order facts (and `a` itself), each with
    /// whether a strict order is on the way (a value reached both ways is listed both ways).
    fn reached_from(&self, a: &Val) -> BTreeSet<Bound> {
        let mut seen: BTreeSet<Bound> = BTreeSet::new();
        let mut work = vec![(a.clone(), false)];
        while let Some((v, through_strict)) = work.pop() {
            if seen.insert((v.clone(), through_strict)) {
                work.extend(self.successors(&v).map(|(y, strict)| (y, through_strict || strict)));
            }
        }
        seen
    }

    /// Adds the order fact `x < y` (`strict`) or `x <= y`.
    fn edge(&mut self, x: &Val, y: &Val, strict: bool) {
        let (x, y) = (self.canonical(x), self.canonical(y));
        if x != y || strict {
            self.above.entry(x.clone()).or_default().push((y.clone(), strict));
            self.below.entry(y).or_default().push((x, strict));
        }
    }

    /// The representative of a value: its constant or the representative of its class of equal locals; the value
    /// of a place is that of a local that holds it.
    fn canonical(&self, v: &Val) -> Val {
        let local = |l: Local| self.canon.get(&l).cloned().unwrap_or(Val::L(l));
        match v {
            Val::L(l) => local(*l),
            Val::P(q) => self.loaded.get(self.indices.normalized(q).as_ref()).map_or_else(|| v.clone(), |l| local(*l)),
            Val::C(_) => v.clone(),
        }
    }

    /// Whether the canonical value `y` shows `y <= b` (`y < b` if `strict`) by itself: the same value, or constants
    /// in that order.
    fn reached(y: &Val, b: &Val, strict: bool) -> bool {
        match (y, b) {
            (Val::C(p), Val::C(q)) => if strict { p < q } else { p <= q },
            _ => !strict && y == b,
        }
    }

    /// The canonical values directly above the canonical value `v`: those of its order facts and, for a constant,
    /// those of the facts about the larger constants (strictly above). (The keys after a constant are the larger
    /// constants and then the values of places, `Val::P`, which the order of the variants puts last: only the
    /// constants are taken.)
    fn successors<'a>(&'a self, v: &'a Val) -> impl Iterator<Item = Bound> + 'a {
        let own = self.above.get(v).into_iter().flatten().cloned();
        let larger_constants = matches!(v, Val::C(_)).then(|| {
            self.above.range((Excluded(v), Unbounded)).take_while(|(k, _)| matches!(k, Val::C(_)))
        });
        own.chain(larger_constants.into_iter().flatten().flat_map(|(_, ys)| ys.iter().map(|(y, _)| (y.clone(), true))))
    }

    /// Whether `a < b` (`strict`) or `a <= b` follows for the canonical values by the order facts and the order of
    /// the constants.
    fn search(&self, a: &Val, b: &Val, strict: bool) -> bool {
        if Self::reached(a, b, strict) {
            return true;
        }
        // the values reached from `a`, each with whether a strict order was on the way
        let mut seen: BTreeSet<Bound> = BTreeSet::new();
        let mut work = vec![(a.clone(), false)];
        while let Some((v, through_strict)) = work.pop() {
            if !seen.insert((v.clone(), through_strict)) {
                continue;
            }
            for (y, edge_strict) in self.successors(&v) {
                let now_strict = through_strict || edge_strict;
                if Self::reached(&y, b, strict && !now_strict) {
                    return true;
                }
                work.push((y, now_strict));
            }
        }
        false
    }

    /// Whether `a < b` (`strict`) or `a <= b` follows from the facts.
    pub(super) fn holds(&self, a: &Val, b: &Val, strict: bool) -> bool {
        let (a, b) = (self.canonical(a), self.canonical(b));
        // integers: `c <= b` for a positive constant `c` is `c - 1 < b`, and `c < b` is `c + 1 <= b` (`9 < n` follows
        // from `10 <= n`)
        let as_integers = || match a {
            Val::C(c) if !strict && c > 0 => self.search(&Val::C(c - 1), &b, true),
            Val::C(c) if strict && c < u128::MAX => self.search(&Val::C(c + 1), &b, false),
            _ => false,
        };
        self.search(&a, &b, strict) || as_integers()
    }

    /// A cheap necessary condition of [`Self::holds`] for two different values: some order fact (or the order of
    /// the constants) leads on from `a`, and some leads to `b`.
    pub(super) fn may_hold(&self, a: &Val, b: &Val) -> bool {
        let (a, b) = (self.canonical(a), self.canonical(b));
        let constant = |v: &Val| matches!(v, Val::C(_));
        a == b || (constant(&a) || self.above.contains_key(&a)) && (constant(&b) || self.below.contains_key(&b))
    }

    /// Whether `a < len(seq)` (`strict`) or `a <= len(seq)` follows from the facts: `a` is at most a local that holds
    /// the length, or a value known to be below the length.
    pub(super) fn below_length(&self, a: &Val, seq: &Place, strict: bool) -> bool {
        let mut holders = self.lens.iter().filter(|(_, places)| places.iter().any(|p| self.indices.same(p, seq)));
        holders.any(|(v, _)| self.holds(a, v, strict))
            || self.below_lengths.iter().any(|(x, p, st)| self.indices.same(p, seq) && self.holds(a, x, strict && !st))
    }

    /// The sequences whose length is directly above the value `a`, each with whether `a` is below it (strict) or at
    /// most it: those whose length `a` is, and those of its bounds by a length.
    pub(super) fn lengths_above(&self, a: &Val) -> Vec<(&Place, bool)> {
        let class = self.canonical(a);
        let held = self.lens.get(&class).into_iter().flatten().map(|seq| (seq, false));
        let bounds = self.below_lengths.iter().filter(|(x, _, _)| *x == class).map(|(_, seq, strict)| (seq, *strict));
        held.chain(bounds).collect()
    }

    /// The sequences whose length is at least the value `a` (`a <= len(seq)` follows from the facts).
    pub(super) fn lengths_at_least(&self, a: &Val) -> Vec<&Place> {
        let held = self.lens.iter().filter(|(v, _)| self.holds(a, v, false)).flat_map(|(_, seqs)| seqs);
        let bounded = self.below_lengths.iter().filter(|(x, _, _)| self.holds(a, x, false)).map(|(_, seq, _)| seq);
        held.chain(bounded).collect()
    }

    /// The values the facts put directly above (`up`) or below the value `a`, each with whether the order is strict:
    /// the other locals equal to it and its constant (not strict), and the other ends of the order facts about it.
    /// Every other bound of `a` follows from these and the facts about them. The result names canonical values, of
    /// which `a` is none.
    pub(super) fn neighbours(&self, a: &Val, up: bool) -> Vec<Bound> {
        let class = self.canonical(a);
        let ordered = if up { &self.above } else { &self.below };
        let mut out: Vec<Bound> = self.equals(a).into_iter().map(|v| (v, false)).collect();
        out.extend(ordered.get(&class).into_iter().flatten().filter(|(v, _)| *v != class).cloned());
        let strictly: BTreeSet<Val> = out.iter().filter(|(_, strict)| *strict).map(|(v, _)| v.clone()).collect();
        out.retain(|(v, strict)| v != a && (*strict || !strictly.contains(v)));
        out.sort();
        out.dedup();
        out
    }

    /// The other names of the value `a`: its constant if it has one (the other locals with that constant are
    /// related to `a` through it), otherwise the other locals of its class.
    pub(super) fn equals(&self, a: &Val) -> Vec<Val> {
        let class = self.canonical(a);
        if matches!(class, Val::C(_)) {
            return if class == *a { Vec::new() } else { vec![class] };
        }
        let members = self.canon.iter().filter(|(_, v)| **v == class).map(|(l, _)| Val::L(*l));
        members.chain([class.clone()]).filter(|v| v != a).collect()
    }

    /// The other locals known to hold the constant that the value `a` holds (none if it holds none).
    pub(super) fn same_constant(&self, a: &Val) -> Vec<Val> {
        let class = self.canonical(a);
        if !matches!(class, Val::C(_)) {
            return Vec::new();
        }
        let members = self.canon.iter().filter(|(_, v)| **v == class).map(|(l, _)| Val::L(*l));
        members.filter(|v| v != a).collect()
    }

    /// Whether a fact puts the local `v` strictly below some value (`i < n`, a passed check of `i`): a loop counter.
    /// (Also through its class of equal locals, but not through a constant it holds: that would make every local
    /// holding the constant one.)
    pub(super) fn strictly_bounded(&self, v: &Val) -> bool {
        let named = matches!(v, Val::L(l) if self.strictly_bounded.contains(l));
        let canonical = self.canonical(v);
        let strict_edge = || self.above.get(&canonical).is_some_and(|ys| ys.iter().any(|(_, strict)| *strict));
        named || !matches!(canonical, Val::C(_)) && strict_edge()
    }

    /// Whether an order fact names the local (nothing but `l <= l` follows about any other local).
    pub(super) fn names(&self, l: Local) -> bool {
        let v = Val::L(l);
        self.canon.contains_key(&l)
            || self.lens.contains_key(&v)
            || self.above.contains_key(&v)
            || self.below.contains_key(&v)
            || self.next.iter().any(|(x, y)| *x == v || *y == v)
    }

    /// Whether the two values are known to be the same value.
    pub(super) fn equal(&self, a: &Val, b: &Val) -> bool {
        self.canonical(a) == self.canonical(b)
    }

    /// The constant the value is known to be.
    pub(super) fn constant_of(&self, v: &Val) -> Option<u128> {
        match self.canonical(v) {
            Val::C(c) => Some(c),
            Val::L(_) | Val::P(_) => None,
        }
    }

    /// A sequence whose length the value is known to be.
    pub(super) fn sequence_of(&self, v: &Val) -> Option<&Place> {
        self.lens.get(&self.canonical(v)).and_then(|ps| ps.first())
    }

    /// Whether `a < y` follows for some value `y` that `fits` (at most the largest value of the type of `a`): then
    /// `a + 1` cannot overflow. The order may pass through values of other types, so the caller checks the value
    /// reached.
    pub(super) fn below_fitting_value(&self, a: &Val, fits: impl Fn(&Val) -> bool) -> bool {
        let a = self.canonical(a);
        let direct = self.above.get(&a).is_some_and(|ys| ys.iter().any(|(y, strict)| *strict && fits(y)));
        direct || self.reached_from(&a).iter().any(|(y, strict)| *strict && fits(y))
    }

    /// Whether `x <= y + 1` follows: from a fact `x <= y + 1` about the same values, from two constants, or from
    /// `x <= y`.
    pub(super) fn at_most_next(&self, x: &Val, y: &Val) -> bool {
        self.successor_bound(x, y) || self.holds(x, y, false)
    }

    /// Whether `x <= y + 1` is a fact about the two values (or they are constants in that order): cheaper than
    /// [`Self::at_most_next`], for a candidate `x <= y` that does not hold.
    pub(super) fn successor_bound(&self, x: &Val, y: &Val) -> bool {
        let (x, y) = (self.canonical(x), self.canonical(y));
        match (&x, &y) {
            (Val::C(p), Val::C(q)) => *p <= q.saturating_add(1),
            _ => self.next.iter().any(|(a, b)| *a == x && *b == y),
        }
    }

    /// The values `x` with a fact `x <= a + 1` about the value `a` (`below`), or the values `y` with a fact
    /// `a <= y + 1`: the facts an assignment to `a` may carry over ([`super::updates`]).
    pub(super) fn successor_facts(&self, a: &Val, below: bool) -> Vec<Val> {
        let a = self.canonical(a);
        let pick = |(x, y): &(Val, Val)| {
            let (end, other) = if below { (y, x) } else { (x, y) };
            (*end == a).then(|| other.clone())
        };
        self.next.iter().filter_map(pick).filter(|v| *v != a).collect()
    }
}
