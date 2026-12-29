//! The join of the bounds analysis, and with it the inference of loop invariants.
//!
//! A fact of the joined state must hold on both paths. The facts both states contain are kept as they are (and the
//! implications that hold vacuously on the other path, see the module documentation of [`super`]); a fact of one
//! state becomes an implication of a condition that the other state decides ([`decided`]: the facts of the path of
//! the right operand of `a || b`). A fact of the state reached first that the other state lacks is not simply
//! dropped: it is a *candidate*, and so are its weakenings,
//!
//! - an order fact `x < y` / `x <= y` (also of a passed check): itself, `x <= y` for `x < y`, and `x <= y + 1` for
//!   `x <= y` where the other state has that fact (its path incremented `x` once: [`Fact::AtMostNext`]),
//! - an equality `x = y` or a constant `x = c`: the order facts between `x` (and `y`) and the values the first state
//!   puts directly above or below it (`x <= y`, `y <= x`, `x < n` if `y < n`, `c <= x`, ...),
//! - a length `x = len(P)`: `x <= len(P)`; a bound by a length: itself, or `x <= len(P)` for `x < len(P)`,
//!
//! and a candidate is kept if the facts of the other state entail it ([`Order::holds`]). For the locals of a lost
//! equality or constant, the order facts of the *other* state about them are candidates too, kept if the first
//! state entails them; there an unsigned value is known to be at least 0, so that `i <= n` (from `i = 0` at the
//! entry of `while i < n { .. i += 1 }`, and `i + 1 <= n` on the back edge) is kept.
//!
//! *Loop invariants.* At a loop head the state reached first is the one of the loop entry, so the candidates are
//! the facts that hold when the loop is entered, weakened to orders; every state arriving over a back edge removes
//! the candidates it does not entail, and the body is analysed again with the remaining ones until none is removed.
//! This is the Houdini scheme (guess a set of candidate invariants, drop those the body does not preserve, repeat):
//! what remains holds at the entry and is re-established by the body from the remaining facts alone, so it is an
//! inductive invariant of the loop. `j <= i` of `mut j := i; while .. { j -= 1 }` is found this way, and `i < len`
//! of a heap's sift loop (`i = parent` with `parent <= i - 1`).
//!
//! *Soundness.* The analysis ends when no join changes a state. Then every fact at the start of a block is, on
//! every edge into the block, in the state the transfer functions compute along that edge from the facts at the
//! start of its source, or entailed by that state (later joins only remove facts or replace them by facts they
//! entail). The states are thus an inductive annotation of the control-flow graph: by induction on the length of
//! an execution, the facts at a block hold whenever it is reached, on every iteration of every loop, provided the
//! transfer functions and the entailment are sound (mechanized: `annotation_sound` and `houdini_inductive` of the
//! bounds model's `LoopInvariants`).
//!
//! *Termination.* A join removes facts or replaces an equality, a constant, a length or a passed check by order
//! facts; it never adds one of those four, so each state changes finitely often. The implications of [`decided`] are
//! formed only outside loop heads, from the facts of the two joined states and a condition that one of them decides
//! (`True` / `False`, which no join adds): the in-states of loop heads change finitely often, hence so do the states
//! that reach the other blocks, and an in-state that is not a loop head changes finitely often for each of them.

use std::cmp::Ordering;
use std::rc::Rc;

use super::order::{Order, RecentOrders};
use super::{Fact, State, Val, is_plain, mentions_local};
use crate::datastructures::ir::mir::Local;

/// The largest number of locals with a lost equality or constant for which a join looks for the orders that
/// remain. A loop changes a handful of locals that had a known value at its entry; where the two states disagree
/// about more (the join of unrelated paths at a shared exit block, states of code that is not reached), searching
/// the orders of all of them costs time quadratic in the size of the function and finds nothing a later check uses.
const MAX_RENAMED: usize = 8;

/// The largest number of candidates of the first state that a join tests against the other one. A loop head loses
/// the few facts about the locals its body changes; a join of unrelated paths loses most of its facts, and none of
/// them follows on the other path.
const MAX_CANDIDATES: usize = 24;

/// Joins the state `new` of another path into `acc` (see the module documentation); whether `acc` changed.
/// `head`: whether the block is a loop head (where no facts become implications, see [`decided`]); `orders`: the
/// orders of the states asked about last; `unsigned`: whether a local is an unsigned integer.
pub(super) fn join(
    acc: &mut State,
    new: &State,
    head: bool,
    orders: &RecentOrders,
    unsigned: &dyn Fn(Local) -> bool,
) -> bool {
    let (only_acc, only_new) = differences(acc, new);
    let lost: Vec<Fact> = only_acc.into_iter().filter(|f| !holds_in(f, new)).cloned().collect();
    let mut gained: Vec<Fact> = only_new.into_iter().filter(|f| vacuous(f, acc)).cloned().collect();
    if lost.is_empty() && gained.is_empty() {
        return false;
    }
    if !head {
        gained.extend(decided(acc, new).into_iter().chain(decided(new, acc)).filter(|f| !acc.contains(f)));
    }
    gained.extend(invariants(acc, new, &lost, orders, unsigned));
    // (a lost fact that the other state entails is among the gained ones: it stays)
    let mut changed = false;
    for f in lost.iter().filter(|f| !gained.contains(f)) {
        changed |= acc.remove(f);
    }
    for f in gained {
        changed |= acc.insert(f);
    }
    changed
}

/// The facts only `a` has and those only `b` has, each in increasing order: one walk over both sorted sets.
fn differences<'s>(a: &'s State, b: &'s State) -> (Vec<&'s Fact>, Vec<&'s Fact>) {
    let (mut only_a, mut only_b) = (Vec::new(), Vec::new());
    let (mut xs, mut ys) = (a.iter().peekable(), b.iter().peekable());
    loop {
        match (xs.peek(), ys.peek()) {
            (Some(x), Some(y)) => match x.cmp(y) {
                Ordering::Less => only_a.extend(xs.next()),
                Ordering::Greater => only_b.extend(ys.next()),
                Ordering::Equal => {
                    xs.next();
                    ys.next();
                }
            },
            (Some(_), None) => only_a.extend(xs.by_ref()),
            (None, Some(_)) => only_b.extend(ys.by_ref()),
            (None, None) => return (only_a, only_b),
        }
    }
}

/// Whether the implication `f` holds in the state `other` because its condition is known to be the other way.
fn vacuous(f: &Fact, other: &State) -> bool {
    match f {
        Fact::When(c, _) => other.contains(&Fact::False(*c)),
        Fact::Unless(c, _) => other.contains(&Fact::True(*c)),
        _ => false,
    }
}

/// Whether the fact `f` of the joined state, which `other` lacks, holds in `other` anyway: an implication that holds
/// vacuously, or whose implied fact `other` has (the implications formed at the first join after `a || b` from the
/// facts of the right operand's path, [`decided`], are kept when that path arrives again in a later round of a loop).
fn holds_in(f: &Fact, other: &State) -> bool {
    vacuous(f, other) || matches!(f, Fact::When(_, g) | Fact::Unless(_, g) if other.contains(g))
}

/// The facts of `own` that `other` lacks, as implications of a condition that `other` decides: `Unless(c, f)` where
/// `other` has `True(c)`, `When(c, f)` where it has `False(c)`. They hold on the path of `other` vacuously and on the
/// path of `own` because `f` does. This is how the facts of the right operand's path survive the join of `a || b`
/// (`a` is `true` on the other path), so that `if i >= s.len || j >= t.len { return } s[i] + t[j]` is proven; the
/// conditions are those that `own` does not decide (on its path the value of the operator is computed: a comparison,
/// a call). Such a join happens where the two paths of `a || b` (or `a && b`) meet, which is no loop head; at loop
/// heads the implications are not formed, so that the in-states of loop heads only lose facts or weaken them to
/// orders (see *Termination*), and the other in-states follow theirs.
fn decided(own: &State, other: &State) -> Vec<Fact> {
    let conditions: Vec<(Local, bool)> = other
        .iter()
        .filter_map(|f| match f {
            Fact::True(c) => Some((*c, true)),
            Fact::False(c) => Some((*c, false)),
            _ => None,
        })
        .filter(|(c, _)| !own.contains(&Fact::True(*c)) && !own.contains(&Fact::False(*c)))
        .collect();
    if conditions.is_empty() {
        return Vec::new();
    }
    let plain = own.iter().filter(|f| is_plain(f) && !other.contains(f));
    plain
        .flat_map(|f| {
            conditions.iter().filter(|(c, _)| !mentions_local(f, *c)).map(|(c, decided)| match decided {
                true => Fact::Unless(*c, Box::new(f.clone())),
                false => Fact::When(*c, Box::new(f.clone())),
            })
        })
        .collect()
}

/// The candidates for the facts `lost` of `acc` (those `new` lacks) that both states entail.
fn invariants(
    acc: &State,
    new: &State,
    lost: &[Fact],
    orders: &RecentOrders,
    unsigned: &dyn Fn(Local) -> bool,
) -> Vec<Fact> {
    let weakened: Vec<Fact> = lost.iter().filter_map(weakened).filter(|f| !refuted(f, new)).collect();
    let renamed: Vec<Local> = lost.iter().flat_map(renamed_locals).collect();
    if weakened.is_empty() && renamed.is_empty() {
        return Vec::new();
    }
    let other = Known { order: orders.of(new), unsigned };
    let mut out = Vec::new();
    if weakened.len() <= MAX_CANDIDATES {
        out.extend(weakened.into_iter().filter_map(|f| other.kept(f)));
    }
    let renamed: Vec<Local> = renamed.into_iter().filter(|l| other.order.names(*l)).collect();
    if !renamed.is_empty() && renamed.len() <= MAX_RENAMED {
        let first = Known { order: orders.of(acc), unsigned };
        out.extend(renamed.iter().flat_map(|l| first.orders_of(*l)).filter_map(|f| other.kept(f)));
        out.extend(renamed.iter().flat_map(|l| other.orders_of(*l)).filter_map(|f| first.kept(f)));
    }
    out
}

/// The candidate of a lost order fact: the fact itself (a passed check as its order), and of a lost length the
/// bound by that length.
fn weakened(f: &Fact) -> Option<Fact> {
    match f {
        Fact::Lt(..) | Fact::Le(..) | Fact::AtMostNext(..) | Fact::BelowLen { .. } => Some(f.clone()),
        Fact::Checked { index, len, .. } => Some(Fact::Lt(index.clone(), len.clone())),
        Fact::LenOf(a, seq) => Some(Fact::BelowLen { x: Val::L(*a), seq: seq.clone(), strict: false }),
        _ => None,
    }
}

/// Whether the state says the opposite of the order fact `f` (the other branch of the comparison): no need to
/// search for it there.
fn refuted(f: &Fact, state: &State) -> bool {
    match f {
        Fact::Lt(x, y) => {
            state.contains(&Fact::Le(y.clone(), x.clone())) || state.contains(&Fact::Lt(y.clone(), x.clone()))
        }
        Fact::Le(x, y) => state.contains(&Fact::Lt(y.clone(), x.clone())),
        _ => false,
    }
}

/// The locals that a lost equality or constant gave another name: their order to other values is what remains.
fn renamed_locals(f: &Fact) -> Vec<Local> {
    match f {
        Fact::Eq(a, b) => vec![*a, *b],
        Fact::Const(a, _) => vec![*a],
        _ => Vec::new(),
    }
}

/// `x < y` (`strict`) or `x <= y` as a fact.
pub(super) fn ordered(x: Val, y: Val, strict: bool) -> Fact {
    if strict { Fact::Lt(x, y) } else { Fact::Le(x, y) }
}

/// What a state entails about orders: its order facts, and that an unsigned value is at least 0.
struct Known<'a> {
    order: Rc<Order>,
    unsigned: &'a dyn Fn(Local) -> bool,
}

impl<'a> Known<'a> {
    /// The order facts between the local `l` and the values the facts put above or below it, and its bounds by
    /// lengths.
    fn orders_of(&self, l: Local) -> Vec<Fact> {
        let (order, l) = (&self.order, Val::L(l));
        let above = order.neighbours(&l, true).into_iter().map(|(y, strict)| ordered(l.clone(), y, strict));
        let below = order.neighbours(&l, false).into_iter().map(|(x, strict)| ordered(x, l.clone(), strict));
        let lengths = order.lengths_above(&l).into_iter();
        let below_lengths = lengths.map(|(seq, strict)| Fact::BelowLen { x: l.clone(), seq: seq.clone(), strict });
        let next_above = order.successor_facts(&l, false).into_iter().map(|y| Fact::AtMostNext(l.clone(), y));
        let next_below = order.successor_facts(&l, true).into_iter().map(|x| Fact::AtMostNext(x, l.clone()));
        above.chain(below).chain(below_lengths).chain(next_above).chain(next_below).collect()
    }

    /// Whether `x < y` (`strict`) or `x <= y` follows in this state.
    fn holds(&self, x: &Val, y: &Val, strict: bool) -> bool {
        let zero_below_unsigned =
            || !strict && self.order.constant_of(x) == Some(0) && matches!(y, Val::L(l) if (self.unsigned)(*l));
        self.order.may_hold(x, y) && self.order.holds(x, y, strict) || zero_below_unsigned()
    }

    /// The candidate `f` of the other state as this state entails it: itself, or `<=` where only that follows for
    /// a strict order.
    fn kept(&self, f: Fact) -> Option<Fact> {
        match f {
            Fact::Lt(x, y) if self.holds(&x, &y, true) => Some(Fact::Lt(x, y)),
            Fact::Lt(x, y) | Fact::Le(x, y) if self.holds(&x, &y, false) => Some(Fact::Le(x, y)),
            // `x <= y` of one path and `x <= y + 1` of the other (which incremented `x`)
            Fact::Le(x, y) if self.order.successor_bound(&x, &y) => Some(Fact::AtMostNext(x, y)),
            Fact::AtMostNext(x, y) if self.order.at_most_next(&x, &y) => Some(Fact::AtMostNext(x, y)),
            Fact::BelowLen { x, seq, strict } => [strict, false]
                .into_iter()
                .find(|strict| self.order.below_length(&x, &seq, *strict))
                .map(|strict| Fact::BelowLen { x, seq, strict }),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Fact, State, differences};
    use crate::datastructures::ir::mir::Local;

    #[test]
    fn differences_list_the_facts_of_one_state_only() {
        let constants = |cs: &[u32]| -> State { cs.iter().map(|c| Fact::Const(Local(*c), u128::from(*c))).collect() };
        let (a, b) = (constants(&[1, 2, 4, 7]), constants(&[0, 2, 3, 7, 9]));
        let (only_a, only_b) = differences(&a, &b);
        assert_eq!(only_a, [&Fact::Const(Local(1), 1), &Fact::Const(Local(4), 4)]);
        assert_eq!(only_b, [&Fact::Const(Local(0), 0), &Fact::Const(Local(3), 3), &Fact::Const(Local(9), 9)]);
        assert_eq!(differences(&a, &a), (vec![], vec![]));
    }
}
