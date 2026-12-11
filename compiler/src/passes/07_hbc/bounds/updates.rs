//! The order facts of integer arithmetic, and what an assignment `d = rv` keeps of the facts about the old value of
//! `d`.
//!
//! Integer `+`, `-` and `*` panic instead of wrapping, and an unsigned division rounds down, so a result that is
//! reached is the exact one:
//!
//! - *arithmetic* ([`Bounds::arithmetic_facts`]): `x - c <= x` and `x <= x + c` for a constant `c` (strict if `c > 0`),
//!   `x - y <= x`, `x <= x + y`, `x / y <= x` and `x <= x * c` (`c >= 1`) for unsigned values, `x % y < y`; and
//!   between neighbours, `x + 1 <= z` where `x < z`, and `z <= x - 1` where `z < x`;
//! - *updates* (`d = d + c`, `d = d - y`, ...: [`Bounds::carried_facts`]): the new value is at least (or at most) the
//!   old one, so the lower (upper) bounds of the old value are bounds of the new one, and after a step of exactly
//!   one a strict bound on the other side still holds as `<=`. This is what keeps `j < len` across the `j -= 1` of
//!   a loop that counts down;
//! - *projection* (every assignment to a local with facts): the old value lies between its lower and its upper
//!   bounds, so each lower bound is at most each upper bound, whatever `d` holds next (`t < len` from `t < i` and
//!   `i < len` at `i = p`).
//!
//! Only the direct bounds of the old value are carried ([`Order::neighbours`]); the bounds of those bounds follow
//! from the facts that stay.
//!
//! A length is an upper bound like a value, also where no local holds it any more (`BelowLen`): a local that held
//! the length of a sequence and moves down stays at most that length (`mut hi := a.len`, then `hi = mid` or
//! `hi -= 1`), and the values below it stay below the length ([`below_lengths`]).
//!
//! A counter that grows by one while another value stays keeps a bound by that value plus one ([`Fact::AtMostNext`],
//! [`successor_bounds`]), which becomes an order again when the other value grows: `n <= i` survives a round of a
//! loop that increments `n` at most once and its counter `i` once.
//!
//! (Mechanized as arithmetic lemmas: `OrderUpdates` of the bounds model.)

use super::join::ordered;
use super::order::{Bound, Order};
use super::{Bounds, Fact, State, Val, place_mentions};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Local, Rvalue};

/// How an update `d = d op v` moves `d`.
struct Step {
    /// the new value is at least the old one (otherwise: at most)
    up: bool,
    /// the new value differs from the old one
    strict: bool,
    /// the new value is the old one plus or minus one
    by_one: bool,
}

impl Bounds<'_> {
    /// The operation and the operands of integer arithmetic.
    fn arithmetic(&self, rv: &Rvalue) -> Option<(BinOp, Option<Val>, Option<Val>)> {
        let (Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b)) = rv else { return None };
        Some((*op, self.val(a), self.val(b)))
    }

    /// The order between the integer `d = rv` and the operands of the arithmetic `rv` (none of which is `d`), from
    /// the facts `s` before the assignment: see the module documentation.
    pub(super) fn arithmetic_facts(&self, s: &State, d: Local, rv: &Rvalue) -> Vec<Fact> {
        let Some((op, a, b)) = self.arithmetic(rv) else { return Vec::new() };
        let (dv, unsigned) = (Val::L(d), self.is_unsigned(d));
        let other = |v: &Option<Val>| v.clone().filter(|x| *x != dv);
        let constant = |v: &Option<Val>| match v {
            Some(Val::C(c)) => Some(*c),
            _ => None,
        };
        match (op, other(&a), other(&b)) {
            (BinOp::Rem, _, Some(y)) if unsigned => vec![Fact::Lt(dv, y)],
            (BinOp::Div, Some(x), _) if unsigned => vec![Fact::Le(dv, x)],
            (BinOp::Mul, Some(x), _) if unsigned && constant(&b).is_some_and(|c| c >= 1) => vec![Fact::Le(x, dv)],
            (BinOp::Mul, _, Some(y)) if unsigned && constant(&a).is_some_and(|c| c >= 1) => vec![Fact::Le(y, dv)],
            (BinOp::Sub, Some(x), _) => match constant(&b) {
                Some(c) => [vec![ordered(dv.clone(), x.clone(), c > 0)], neighbours(s, &x, &dv, c, false)].concat(),
                None if unsigned => vec![Fact::Le(dv, x)],
                None => Vec::new(),
            },
            (BinOp::Add, x, y) => match (constant(&a), constant(&b)) {
                (Some(c), _) | (_, Some(c)) => {
                    let Some(x) = x.filter(|v| !matches!(v, Val::C(_))).or(y.filter(|v| !matches!(v, Val::C(_))))
                    else {
                        return Vec::new();
                    };
                    [vec![ordered(x.clone(), dv.clone(), c > 0)], neighbours(s, &x, &dv, c, true)].concat()
                }
                _ if unsigned => x.into_iter().chain(y).map(|v| Fact::Le(v, dv.clone())).collect(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// How `d = rv` moves `d`, if `rv` is computed from the old value of `d`: `d + c` and `d - c` for a constant
    /// `c`, and for unsigned values `d + y`, `d - y`, `d / y` and `d % y`.
    fn step(&self, d: Local, rv: &Rvalue) -> Option<Step> {
        let (op, a, b) = self.arithmetic(rv)?;
        let dv = Some(Val::L(d));
        let amount = match (op, a == dv, b == dv) {
            (BinOp::Add, true, false) | (BinOp::Sub | BinOp::Div | BinOp::Rem, true, _) => b,
            (BinOp::Add, false, true) => a,
            _ => return None,
        };
        let moved = |up: bool, c: u128| Step { up, strict: c > 0, by_one: c == 1 };
        match (op, amount) {
            (BinOp::Add, Some(Val::C(c))) => Some(moved(true, c)),
            (BinOp::Sub, Some(Val::C(c))) => Some(moved(false, c)),
            (BinOp::Add, _) if self.is_unsigned(d) => Some(moved(true, 0)),
            (BinOp::Sub | BinOp::Div | BinOp::Rem, _) if self.is_unsigned(d) => Some(moved(false, 0)),
            _ => None,
        }
    }

    /// The facts that survive the assignment `d = rv` although they involve the old value of `d` (see the module
    /// documentation): the orders between the bounds of the old value, and for an update the bounds the new value
    /// keeps.
    pub(super) fn carried_facts(&self, order: &Order, d: Local, rv: &Rvalue) -> Vec<Fact> {
        let dv = Val::L(d);
        let (below, above) = (order.neighbours(&dv, false), order.neighbours(&dv, true));
        let mut out = projected(order, &dv, &below, &above);
        let step = self.step(d, rv);
        out.extend(below_lengths(order, d, &below, step.as_ref()));
        let Some(step) = step else { return out };
        let ty = self.body.local(d).ty;
        let same_type = |v: &Val| matches!(v, Val::L(l) if self.body.local(*l).ty == ty);
        out.extend(successor_bounds(order, &dv, &step, &above, &same_type));
        let (behind, ahead) = if step.up { (below, above) } else { (above, below) };
        // the bound `v` of the old value, on the side the step moves away from (`behind`) or towards
        let bound = |v: Val, strict: bool, behind: bool| {
            if step.up == behind { ordered(v, dv.clone(), strict) } else { ordered(dv.clone(), v, strict) }
        };
        out.extend(behind.into_iter().map(|(v, strict)| bound(v, strict || step.strict, true)));
        if step.by_one {
            out.extend(ahead.into_iter().filter(|(_, strict)| *strict).map(|(v, _)| bound(v, false, false)));
        }
        out
    }
}

/// The facts `x <= y + 1` ([`Fact::AtMostNext`]) that an update `step` of `d` leaves, where the old value of `d` is at
/// most the values `above` it:
///
/// - `d` grows by one: `d <= y + 1` for every loop counter `y` (a local below some value) of the type of `d` that the
///   old value was at most (not below: that gives `d <= y`), also where both held the same constant;
/// - `d` grows by at least one: `x <= d` for every `x <= d + 1` of the old value; by any amount: `x <= d + 1` stays;
/// - `d` shrinks: `d <= y + 1` of the old value stays, and becomes `d <= y` if it shrank by at least one.
///
/// So a counter `n <= i` that grows by one in a round of a loop, before the loop's counter `i` does, is at most
/// `i + 1` in between and at most `i` again after `i += 1`.
fn successor_bounds(
    order: &Order,
    d: &Val,
    step: &Step,
    above: &[Bound],
    same_type: &dyn Fn(&Val) -> bool,
) -> Vec<Fact> {
    let mut out = Vec::new();
    if step.up {
        let below = order.successor_facts(d, true).into_iter();
        out.extend(below.map(|x| if step.strict { Fact::Le(x, d.clone()) } else { Fact::AtMostNext(x, d.clone()) }));
        if step.by_one {
            // Only loop counters `y` (locals below some value) of the type of `d` are kept, where `d + 1` may be proven
            // from `d <= y < n`: the facts cost time. Locals holding the same constant count (`n` and `i` both start
            // at 0); a constant bound `d <= c + 1` is one of intervals, which the range analysis has.
            let at_most = above.iter().filter(|(y, strict)| !*strict && y != d).map(|(y, _)| y.clone());
            let wanted = |y: &Val| same_type(y) && order.strictly_bounded(y);
            let at_most = at_most.chain(order.same_constant(d)).filter(wanted);
            out.extend(at_most.map(|y| Fact::AtMostNext(d.clone(), y)));
        }
    } else {
        let above_next = order.successor_facts(d, false).into_iter();
        let bound = |y: Val| if step.strict { Fact::Le(d.clone(), y) } else { Fact::AtMostNext(d.clone(), y) };
        out.extend(above_next.map(bound));
    }
    out
}

/// `d = x + 1` (`up`) or `d = x - 1`, for the amount `c = 1`: `d` is still at most every value above `x` (at least
/// every value below `x`).
fn neighbours(s: &State, x: &Val, d: &Val, c: u128, up: bool) -> Vec<Fact> {
    if c != 1 {
        return Vec::new();
    }
    let beyond = |f: &Fact| match f {
        Fact::Lt(y, z) if up && y == x && z != d => Some(Fact::Le(d.clone(), z.clone())),
        Fact::Lt(z, y) if !up && y == x && z != d => Some(Fact::Le(z.clone(), d.clone())),
        _ => None,
    };
    s.iter().filter_map(beyond).collect()
}

/// The bounds by lengths that hold after an assignment to `d`, of which the old value was at most the lengths of some
/// sequences (it was such a length, or bounded by one): the values `below` the old value are below those lengths
/// (if another name of the old value stays, that name is), and after an update `step` the new value of `d` is
/// too if it moved down (strictly if it changed), or up by one from strictly below.
fn below_lengths(order: &Order, d: Local, below: &[Bound], step: Option<&Step>) -> Vec<Fact> {
    let dv = Val::L(d);
    let name = order.equals(&dv).into_iter().next();
    let mut out = Vec::new();
    // (a sequence indexed by `d` is another one after the assignment)
    for (seq, strict) in order.lengths_above(&dv).into_iter().filter(|(seq, _)| !place_mentions(seq, d)) {
        let bounded = |x: &Val, strict: bool| Fact::BelowLen { x: x.clone(), seq: seq.clone(), strict };
        match &name {
            Some(name) => out.push(bounded(name, strict)),
            None => out.extend(below.iter().filter(|(x, _)| *x != dv).map(|(x, sx)| bounded(x, *sx || strict))),
        }
        match step {
            Some(step) if !step.up => out.push(bounded(&dv, strict || step.strict)),
            Some(step) if step.by_one && strict => out.push(bounded(&dv, false)),
            _ => {}
        }
    }
    out
}

/// The largest number of pairs of a lower and an upper bound that an overwritten local leaves as order facts: the
/// facts of a state must not grow with the square of the bounds of each local (states of code that is not reached
/// relate everything to everything).
const MAX_PROJECTED: usize = 16;

/// The orders that hold without the value `d`, which lies between the values `below` and `above` it: if another
/// name of the value stays (an equal local, its constant), the bounds of that name; otherwise `x <= y` for every
/// `x` below and `y` above (strict if one of the two orders is).
fn projected(order: &Order, d: &Val, below: &[Bound], above: &[Bound]) -> Vec<Fact> {
    let named = |(v, _): &&Bound| v != d;
    if let Some(name) = order.equals(d).into_iter().next() {
        let lower = below.iter().filter(named).map(|(x, strict)| (x.clone(), name.clone(), *strict));
        let upper = above.iter().filter(named).map(|(y, strict)| (name.clone(), y.clone(), *strict));
        return lower.chain(upper).filter_map(|(x, y, strict)| meaningful(x, y, strict)).collect();
    }
    if below.len() * above.len() > MAX_PROJECTED {
        return Vec::new();
    }
    let pairs = below.iter().filter(named).flat_map(|l| above.iter().filter(named).map(move |u| (l, u)));
    pairs.filter_map(|((x, sx), (y, sy))| meaningful(x.clone(), y.clone(), *sx || *sy)).collect()
}

/// `x < y` or `x <= y` as a fact, unless it says nothing (`x <= x`, an order of two constants).
fn meaningful(x: Val, y: Val, strict: bool) -> Option<Fact> {
    let trivial = x == y || matches!((&x, &y), (Val::C(_), Val::C(_)));
    (!trivial).then(|| ordered(x, y, strict))
}
