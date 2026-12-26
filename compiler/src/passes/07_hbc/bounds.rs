//! Bounds checks (`B`), analysis notes §8.
//!
//! A *must* analysis over integer locals with the facts
//!
//! - `Eq(a, b)`: the locals hold the same value (from copies),
//! - `Const(a, c)`: `a` holds the constant `c`,
//! - `LenOf(a, P)`: `a` holds the current length of the sequence at place `P`,
//! - `BelowLen { x, seq, strict }`: `x <= len(seq)`, or `x < len(seq)` if `strict`: a bound by a length that no local
//!   needs to hold (what remains of `LenOf(hi, P)` when `hi` moves down: `mut hi := a.len`, then `hi = mid`; and
//!   `0 < len(P)` after a `push` to `P`),
//! - `Loaded(a, P)`: `a` holds the current value of the integer at the place `P`, a field or an element (`this.at`,
//!   reached through a link, or a part of a local or a global); a later load of `P` gets the same value (`Eq`).
//!   Operands read straight from such a place are values of their own (`Val::P`), the same as a local holding it,
//!   so `if this.at <= this.s.len { this.s[this.at..] }` is proven as with the field copied into a local,
//! - `LenIs { seq, base, k }`: the sequence holds `base + k` elements (`base`: a local or 0), known from the pushes that
//!   built a new growable array: `new` (or a literal) gives 0, a `push` adds one, `i = 0` makes a constant length
//!   relative to `i`, and `i = i + 1` (exact) takes one off a relative one, so a loop that pushes once per round of
//!   its counter keeps `len = i` (mechanized as the loop invariant `push_loop_len` of the bounds model),
//! - for a midpoint `mid = lo + (hi - lo) / 2` (or `(lo + hi) / 2` where `lo <= hi` is known) of unsigned values
//!   (`midpoint`): `lo <= mid <= hi`, and `mid < hi` where `lo < hi` is known,
//! - `Computed(d, op, x, y)`: `d` holds the result of the exact arithmetic `x op y`, so that the same computation
//!   on equal values later is the same value (`Eq`), and `SumAtMost { x, y, bound }`: `x + y <= bound`, from a product
//!   `x = i * y` with `i < k` and `bound = k * y`, which bounds a row-major index `i * n + j` ([`computed`]),
//! - `Cmp(c, op, x, y)`: the boolean `c` holds `x op y` for a comparison `op` of integers (`<`, `<=`, `>`, `>=`, `==`,
//!   `!=`), or its negation (`c = !d` of such a `d`),
//! - `Lt(x, y)`, `Le(x, y)`: `x < y` / `x <= y` holds: on the edges of a branch on a compared boolean (the `false`
//!   edge of `x < y` gives `y <= x`), between the result of exact arithmetic and its operands (`d <= a` after an
//!   unsigned `d = a - b`, which panics instead of wrapping), and for the new value of an updated local the bounds
//!   of the old value that still hold ([`updates`]),
//! - `AtMostNext(x, y)`: `x <= y + 1`, what remains of `x <= y` when `x` grows by one; it becomes `x <= y` again when
//!   `y` grows, and the join weakens `x <= y` of one path to it, so a counter incremented at most once per round of
//!   a loop keeps `n <= i` with the loop's counter `i` (an inductive invariant found by the join; mechanized as
//!   `loop_counter` in `CounterBound.lean`),
//! - `Checked { index, len, by }`: the bounds check `by` passed, so `index < len` (check subsumption: a later check of
//!   the same values, read into other temporaries, is proven and reported as subsumed by `by` if `by` stays;
//!   mechanized as `opt_abort_iff` / `opt_final_iff` of the bounds subsumption model, whose `eq` / `isLen` facts are
//!   `Eq` / `LenOf` here),
//! - `Le(0, d)` for a signed `d` that is not negative (a non-negative constant, a sum of such values, a cast that keeps
//!   the value), and `d <= x` / `x <= d` for an integer cast `d = x as T` ([`signed`]: the order facts relate values as
//!   mathematical integers, also across types, so a signed counter below `a.len as i32` proves `a[i as usize]`),
//! - `False(c)`, `True(c)`: the boolean `c` is `false` / `true`,
//! - `When(c, f)`: if the boolean `c` is `true`, `f` holds. The facts that hold where `c` is computed hold whenever it
//!   is `true`, and a path on which `c` is `false` keeps them at a join: this is how the facts of the left operand of
//!   `a && b` survive the join of the two paths of `&&`, so that `if i < s.len && i < t.len { s[i] = t[i] }` is proven,
//! - `Unless(c, f)`: if `c` is `false`, `f` holds (`c = !d` of a `d` with `When(d, f)`: `if !ok { return }`). A
//!   comparison `c` gives both: `When(c, x < n)` and `Unless(c, n <= x)`, and a join where the other path has
//!   `True(c)` turns the facts of a path into `Unless(c, f)`: the facts of both operands of `a || b` hold on its
//!   `false` edge ([`join`]),
//! - for `x == y` the orders `x <= y` and `y <= x`, and for `x != y` the strict order `x < y` where `x <= y` is known
//!   (`0 < n` from `n != 0` for an unsigned `n`; `i < a.len` from `i <= a.len` and `i != a.len`), on the edges of a
//!   branch and as implications of the compared boolean.
//!
//! Constants are integer literals that are not negative and reads of immutable globals with a constant initializer
//! ([`Bounds::constant`]).
//!
//! A check `index < len` is proven if `index` is a constant smaller than a constant `len` (constant indices into
//! arrays, whose length is part of the type), or if `index < len` follows from the order facts, where lengths of
//! the same sequence are the same value. This covers `for i in 0..a.len { a[i] }` (the length is read once before
//! the loop and again at the access; the sequence is not reassigned, and its length cannot change in between) and
//! element loops (`for x in a`). A slice `p[lo..hi]` is proven if `lo <= hi <= len` follows
//! ([`elide_ordered_overflow_and_slice_checks`]): `s[..k]` after `if k > s.len { return }`, `s[s.len - k..]`.
//!
//! *Soundness.* Facts are only generated by the statements that establish them and are killed by every statement that
//! may invalidate them: an assignment to a local kills all facts mentioning it; a length fact is killed by writes to
//! places that may contain its sequence (not by writes to its elements, nor by its destruction: a destroyed place is
//! not read before it is assigned again, which kills the fact), by moves out of them and — for *volatile* sequences
//! (reached through a dereference, globals, growable arrays and slices in locals whose address is taken or in the
//! elements of an array that came from such a local or from outside, [`super::element_origins`]) — by every
//! call (other than printing; user destructors run by destructions count as calls) and every write through a
//! dereference of a value that may contain a sequence (overwriting a number cannot change a length; overwriting a link
//! or an owner changes no sequence, only which one a place found through a stored link or owner names). A fact about
//! the value of a place (`Loaded`, `Val::P`) is killed like a length by writes to places that may contain it and, if
//! the place is *volatile* (reached through a dereference, or in a global), by every call, every write through a
//! dereference or into a global (whatever its type: overwriting a number may change it), every write to a local whose
//! address is taken, and every `push`/`pop` of an array it may lie in; a part of a local whose address is taken ends by
//! the rules for such locals. The handle of a growable array in a local that no link points into is reached by nothing
//! but the local, and the length of a slice is part of its value, so calls keep their lengths (a link to the local
//! reaches both). `push` and `pop` run no code of the program and change the length of their own array only: they kill
//! its facts and, if it is volatile, those of the volatile sequences of the same type (an array of another type is
//! another array). An unsigned `d = a % b` is below `b` (a zero divisor panics first). A local whose address is taken
//! may also change through the link (`bump(&mut i)`, `*r = 50`): every fact mentioning such a local is killed by the
//! same calls and writes through a dereference, and when other threads may run (lock acquisition and release). Other
//! threads change shared-mutable storage only where the thread holds no lock that excludes them, and a fact is
//! generated only from what the thread reads under its locks; so the acquisition and release of a `lock` block on
//! shared-mutable storage kill the facts about volatile places, except that inner locks (D142) keep what the open
//! blocks hold (`Held`, [`Hold`]): an inner acquisition only adds to the locks of the thread, and an inner release
//! gives up only the places of its own block. The length of the growable array an inner lock binding `b` locks
//! (`len(*b)`) stays known until the block ends — other threads cannot resize it, they would need an inner write lock
//! on the place or around it — and everything reached through the binding of an inner read or write lock (or of a root
//! lock that is not a frame) stays known; the thread's own writes kill facts by the rules above. Facts never cross the
//! acquisition or release of a root lock, nor the end of the block that holds them (analysis notes `locked-facts.md`).
//! A fact holds at a program point only if it holds on every path to it, including loop back edges: the join ([`join`])
//! keeps the facts both states have, the facts of the state reached first that the other state entails (as they are or
//! weakened to an order), and `When(c, f)` from a path on which `c` may be `true` if `c` is `false` on the other path,
//! which is sound because the implication holds there vacuously. A `False(c)` fact is kept only if every path has it,
//! so that exception adds facts at most once per join point and boolean. At a loop head the join infers invariants: the
//! facts of the loop entry that the body re-establishes. The module [`join`] states why the result is sound and why the
//! iteration terminates.
//!
//! *Pointers without a dereference.* An element of a slice (`s[i]`) is a place in the slice's target, and a slice of
//! an array stored in a local (`a[..]`) points into the local's own storage: such a slice makes the local addressed
//! like a link to it, and a place through a slice index counts as reached through a dereference
//! ([`Lengths::through_pointer`]) wherever the rules above speak of one.

use std::collections::{BTreeSet, HashMap};

mod computed;
mod hints;
mod join;
mod length_sums;
mod order;
mod preconditions;
mod shared;
mod signed;
mod updates;

use self::hints::Hints;
use self::join::join;
use self::order::{Order, RecentOrders};
use self::preconditions::Search;
use super::dataflow::{forward_at, loop_heads};
use super::lengths::{Lengths, Overwrite, Resize, replaces};
use super::midpoint::{Form, Midpoints};
use super::preconditions::{place_text, variable_text};
use super::summaries::{Summaries, destroyed_places, runs_destructors};
use super::transient_links::TransientLinks;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BlockId, Body, Callee, Const, InnerMode, InstrId, Local, LockMode, Operand, Place, Projection, RtOp, RtOpKind,
    Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Val {
    L(Local),
    C(u128),
    /// the current value of the integer at a place with a projection, or in a global (an operand read straight from
    /// a field: `this.at <= this.s.len`)
    P(Place),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Fact {
    Eq(Local, Local),
    Const(Local, u128),
    LenOf(Local, Place),
    /// the local holds the current value of the integer at the place (which has a projection or is a global)
    Loaded(Local, Place),
    /// the sequence at `seq` holds `base + k` elements (`base`: a local, `None` for 0), known from the pushes that
    /// built a new growable array: `k` after `k` pushes, `i` in a loop that pushes once per round of its counter `i`
    LenIs { seq: Place, base: Option<Local>, k: u128 },
    /// `x <= len(seq)`, or `x < len(seq)` if `strict`
    BelowLen { x: Val, seq: Place, strict: bool },
    /// `c` holds `x op y` (`op` is `Lt`, `Le`, `Gt`, `Ge`, or `Eq` / `Ne` of integers)
    Cmp(Local, BinOp, Val, Val),
    /// the integer local holds `x op y` of exact arithmetic (`+`, `-`, `*`, `/`, `%`; [`computed`])
    Computed(Local, BinOp, Val, Val),
    /// `x + y <= bound` (`x = i * y` with `i < k` and `bound = k * y`, unsigned; [`computed`])
    SumAtMost { x: Val, y: Val, bound: Val },
    Lt(Val, Val),
    Le(Val, Val),
    /// `x <= y + 1`: what remains of `x <= y` when `x` grows by one, until `y` grows too ([`updates`]; a counter
    /// incremented at most once per round of a loop stays at most the loop's counter)
    AtMostNext(Val, Val),
    /// the bounds check `by` passed: `index < len` (an `Lt` that names the check, for the report)
    Checked { index: Val, len: Val, by: InstrId },
    False(Local),
    True(Local),
    When(Local, Box<Fact>),
    /// if the boolean is `false`, the fact holds (`d = !c` of a `c` with `When(c, f)`)
    Unless(Local, Box<Fact>),
    /// the `lock` block on shared-mutable storage whose binding is the local is open: the binding links the place it
    /// locks, and the block holds its lock ([`Hold`] says what the lock keeps other threads from changing)
    Held(Local),
}

/// Why a residual bounds check is not proven where nothing more specific is known.
const UNKNOWN_INDEX: &str = "the index is computed at run time and not known to be smaller than the length";

/// The facts at a point, ordered: where they contradict each other (two constants for one value, in code that is
/// not reached) the outcome of a query must not depend on the order in which they are visited.
type State = BTreeSet<Fact>;

/// An integer operation `dest = x op y` whose overflow check the order facts may make unnecessary
/// ([`Bounds::arithmetic_candidate`]).
struct Arithmetic {
    /// the integer type of the result
    ty: TyId,
    /// the destination if it is a whole local (the product rules relate it to earlier products)
    dest: Option<Local>,
    op: BinOp,
    x: Val,
    y: Val,
}

/// The positions (block, statement) of statements of a body.
type Positions = Vec<(usize, usize)>;

/// Whether the value is the local `l` or the value of a place that mentions it.
fn val_mentions(v: &Val, l: Local) -> bool {
    val_names(v, &|x| x == l)
}

fn mentions_local(f: &Fact, l: Local) -> bool {
    names_local(f, &|x| x == l)
}

/// Whether the value is a local that `is` selects or the value of a place that names one ([`place_names`]).
fn val_names(v: &Val, is: &impl Fn(Local) -> bool) -> bool {
    match v {
        Val::L(y) => is(*y),
        Val::P(q) => place_names(q, is),
        Val::C(_) => false,
    }
}

/// Whether the fact names a local that `is` selects: as a value, in a place, as a condition, or in the fact that a
/// condition implies. (One walk over the fact instead of one per local, for a set of locals.)
fn names_local(f: &Fact, is: &impl Fn(Local) -> bool) -> bool {
    let v = |x: &Val| val_names(x, is);
    match f {
        Fact::Eq(a, b) => is(*a) || is(*b),
        Fact::Const(a, _) | Fact::False(a) | Fact::True(a) | Fact::Held(a) => is(*a),
        Fact::LenOf(a, p) | Fact::Loaded(a, p) => is(*a) || place_names(p, is),
        Fact::LenIs { seq, base, .. } => place_names(seq, is) || base.is_some_and(is),
        Fact::BelowLen { x, seq, .. } => v(x) || place_names(seq, is),
        Fact::Cmp(c, _, x, y) | Fact::Computed(c, _, x, y) => is(*c) || v(x) || v(y),
        Fact::SumAtMost { x, y, bound } => v(x) || v(y) || v(bound),
        Fact::Lt(x, y) | Fact::Le(x, y) | Fact::AtMostNext(x, y) | Fact::Checked { index: x, len: y, .. } => {
            v(x) || v(y)
        }
        Fact::When(c, f) | Fact::Unless(c, f) => is(*c) || names_local(f, is),
    }
}

/// Whether the fact is about the boolean (or the lock binding) `l`, or holds depending on its value.
fn about_bool(f: &Fact, l: Local) -> bool {
    match f {
        Fact::Cmp(c, ..) | Fact::False(c) | Fact::True(c) | Fact::Held(c) => *c == l,
        Fact::When(c, _) | Fact::Unless(c, _) => *c == l,
        _ => false,
    }
}

/// Whether the fact is about integers and sequences only, not about booleans (a comparison, a constant boolean or an
/// implication) or a held lock: the facts that may become implications.
fn is_plain(f: &Fact) -> bool {
    !matches!(f, Fact::When(..) | Fact::Unless(..) | Fact::Cmp(..) | Fact::False(_) | Fact::True(_) | Fact::Held(_))
}

/// The length fact in `f` (also inside an implication).
fn len_fact(f: &Fact) -> Option<&Place> {
    match f {
        Fact::LenOf(_, q) | Fact::LenIs { seq: q, .. } | Fact::BelowLen { seq: q, .. } => Some(q),
        Fact::When(_, f) | Fact::Unless(_, f) => len_fact(f),
        _ => None,
    }
}

/// The places of the integer values `f` is about (`Loaded`, `Val::P`; also inside an implication): the fact holds only
/// while they keep their values.
fn value_places(f: &Fact) -> Vec<&Place> {
    fn of(v: &Val) -> Option<&Place> {
        match v {
            Val::P(q) => Some(q),
            _ => None,
        }
    }
    match f {
        Fact::Loaded(_, q) | Fact::BelowLen { x: Val::P(q), .. } => vec![q],
        Fact::Cmp(_, _, x, y)
        | Fact::Computed(_, _, x, y)
        | Fact::Lt(x, y)
        | Fact::Le(x, y)
        | Fact::AtMostNext(x, y)
        | Fact::Checked { index: x, len: y, .. } => of(x).into_iter().chain(of(y)).collect(),
        Fact::SumAtMost { x, y, bound } => of(x).into_iter().chain(of(y)).chain(of(bound)).collect(),
        Fact::When(_, f) | Fact::Unless(_, f) => value_places(f),
        _ => Vec::new(),
    }
}

/// The facts `d = q` gives for a load of the integer at `q`: `q` holds the value now, and so does every local that
/// loaded it before while it has not changed since (`Eq`).
fn loaded(s: &State, d: Local, q: &Place) -> Vec<Fact> {
    let earlier = s.iter().filter_map(|f| match f {
        Fact::Loaded(e, p) if p == q && *e != d => Some(Fact::Eq(d.min(*e), d.max(*e))),
        _ => None,
    });
    earlier.chain([Fact::Loaded(d, q.clone())]).collect()
}

/// `d = 0`: the lengths known as constants, as lengths relative to `d` (`len = d + k`), so that a loop that counts
/// `d` up once per push keeps them (`counted_up`).
fn counted_from_zero(s: &State, d: Local) -> Vec<Fact> {
    let relative = |f: &Fact| match f {
        Fact::LenIs { seq, base: None, k } if !place_mentions(seq, d) => {
            Some(Fact::LenIs { seq: seq.clone(), base: Some(d), k: *k })
        }
        _ => None,
    };
    s.iter().filter_map(relative).collect()
}

/// `d = d + 1` (exact: the addition panics instead of wrapping): a length relative to `d` is one smaller relative to
/// the new value (`len = d + k` becomes `len = d' + (k - 1)`).
fn counted_up(s: &State, d: Local, rv: &Rvalue) -> Vec<Fact> {
    let (Rvalue::Binary(BinOp::Add, a, b) | Rvalue::UncheckedBinary(BinOp::Add, a, b)) = rv else { return Vec::new() };
    let is_d = |o: &Operand| o.place().and_then(Place::whole_local) == Some(d);
    let one = |o: &Operand| matches!(o, Operand::Const(Const::Int { value: 1, .. }));
    if !(is_d(a) && one(b) || one(a) && is_d(b)) {
        return Vec::new();
    }
    let shifted = |f: &Fact| match f {
        Fact::LenIs { seq, base: Some(x), k } if *x == d && *k >= 1 => {
            Some(Fact::LenIs { seq: seq.clone(), base: Some(d), k: k - 1 })
        }
        _ => None,
    };
    s.iter().filter_map(shifted).collect()
}

/// The locals a length fact depends on besides its sequence: the local holding the length, the base of a relative
/// length, the conditions of implications, the index locals of the sequence's place, the locals of the place of a
/// bounded value.
fn len_holders(f: &Fact) -> Vec<Local> {
    let indices = |q: &Place| -> Vec<Local> {
        q.projection.iter().filter_map(|p| match p {
            Projection::Index(i) => Some(*i),
            _ => None,
        }).collect()
    };
    let locals = |q: &Place| [q.global.is_none().then_some(q.local).into_iter().collect(), indices(q)].concat();
    match f {
        Fact::LenOf(a, q) => [vec![*a], indices(q)].concat(),
        Fact::LenIs { seq, base, .. } => [base.iter().copied().collect(), indices(seq)].concat(),
        Fact::BelowLen { x: Val::L(x), seq, .. } => [vec![*x], indices(seq)].concat(),
        Fact::BelowLen { x: Val::P(p), seq, .. } => [locals(p), indices(seq)].concat(),
        Fact::BelowLen { seq, .. } => indices(seq),
        Fact::When(c, g) | Fact::Unless(c, g) => [vec![*c], len_holders(g)].concat(),
        _ => Vec::new(),
    }
}

/// The order `x op y` of a comparison `op` (`<`, `<=`, `>`, `>=`) as an `Lt` or `Le` fact; `negated`: of
/// `!(x op y)`.
fn order_fact(op: BinOp, x: &Val, y: &Val, negated: bool) -> Option<Fact> {
    let (x, y) = (x.clone(), y.clone());
    Some(match (op, negated) {
        (BinOp::Lt, false) | (BinOp::Ge, true) => Fact::Lt(x, y),
        (BinOp::Le, false) | (BinOp::Gt, true) => Fact::Le(x, y),
        (BinOp::Gt, false) | (BinOp::Le, true) => Fact::Lt(y, x),
        (BinOp::Ge, false) | (BinOp::Lt, true) => Fact::Le(y, x),
        _ => return None,
    })
}

/// The facts of `d = !c`: the negated comparison, and what `c` implies when `d` is the other way round.
fn negation_facts(s: &State, d: Local, c: Local) -> Vec<Fact> {
    if c == d {
        return vec![];
    }
    let negation = |f: &Fact| match f {
        Fact::Cmp(e, op, x, y) if *e == c => Some(Fact::Cmp(d, negated(*op), x.clone(), y.clone())),
        Fact::When(e, g) if *e == c => Some(Fact::Unless(d, g.clone())),
        Fact::Unless(e, g) if *e == c => Some(Fact::When(d, g.clone())),
        Fact::False(e) if *e == c => Some(Fact::True(d)),
        Fact::True(e) if *e == c => Some(Fact::False(d)),
        _ => None,
    };
    let mut out: Vec<Fact> = s.iter().filter_map(negation).collect();
    out.retain(|f| !matches!(f, Fact::When(_, g) | Fact::Unless(_, g) if mentions_local(g, d)));
    out
}

/// The fact `f` about the boolean `from` as a fact about its copy `to`.
fn renamed_bool(f: &Fact, from: Local, to: Local) -> Option<Fact> {
    match f {
        Fact::Cmp(c, op, x, y) if *c == from => Some(Fact::Cmp(to, *op, x.clone(), y.clone())),
        Fact::False(c) if *c == from => Some(Fact::False(to)),
        Fact::True(c) if *c == from => Some(Fact::True(to)),
        Fact::When(c, g) if *c == from && !mentions_local(g, to) => Some(Fact::When(to, g.clone())),
        Fact::Unless(c, g) if *c == from && !mentions_local(g, to) => Some(Fact::Unless(to, g.clone())),
        _ => None,
    }
}

/// The comparison of the negation `!c`.
fn negated(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        _ => BinOp::Eq,
    }
}

/// What the lock of each binding of a `lock` block on shared-mutable storage keeps ([`Hold`]): from the mode in which
/// the block acquires the place the binding links (`Body::sync_bindings`). A place locked by several blocks gets the
/// weakest of their modes; a binding whose lock is a frame (other threads write parts of the storage meanwhile) or is
/// not acquired in the body (an atomic or erased lock) keeps nothing.
fn holds(body: &Body) -> HashMap<Local, Hold> {
    // (`None` < `Some`, `Length` < `Whole`: the minimum is the weakest)
    let mut modes: HashMap<&Place, Option<Hold>> = HashMap::new();
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    for st in statements {
        let StatementKind::Rt(op) = &st.kind else { continue };
        let acquired: Vec<(&Place, Option<Hold>)> = match &op.kind {
            RtOpKind::AcquireLocks { targets } => targets
                .iter()
                .map(|(p, mode)| (p, (*mode != LockMode::Frame).then_some(Hold::Whole)))
                .collect(),
            RtOpKind::InnerLock { targets, .. } => targets
                .iter()
                .map(|t| {
                    let hold = match t.mode {
                        InnerMode::Read | InnerMode::Write => Hold::Whole,
                        InnerMode::Intention(_) => Hold::Length,
                    };
                    (&t.place, Some(hold))
                })
                .collect(),
            _ => continue,
        };
        for (p, hold) in acquired {
            let weakest = modes.get(p).map_or(hold, |old| (*old).min(hold));
            modes.insert(p, weakest);
        }
    }
    let kept = body.sync_bindings.iter().filter_map(|(b, p)| Some((*b, (*modes.get(p)?)?)));
    kept.collect()
}

/// Whether the open bindings `open` keep other threads from changing `q` (`need`: its length, or also the values in
/// it): `q` is reached through a binding whose lock holds everything in its place, or it is the growable array the
/// binding locks itself and only its length is needed.
fn held(open: &HashMap<Local, Hold>, q: &Place, need: Hold) -> bool {
    let through_binding = q.global.is_none() && q.projection.first() == Some(&Projection::Deref);
    through_binding
        && match open.get(&q.local) {
            Some(Hold::Whole) => true,
            Some(Hold::Length) => need == Hold::Length && q.projection.len() == 1,
            None => false,
        }
}

fn place_mentions(p: &Place, l: Local) -> bool {
    place_names(p, &|x| x == l)
}

/// Whether the place is in a local that `is` selects or indexed by one.
fn place_names(p: &Place, is: &impl Fn(Local) -> bool) -> bool {
    (p.global.is_none() && is(p.local)) || p.projection.iter().any(|x| matches!(x, Projection::Index(i) if is(*i)))
}

/// What the lock of an open `lock` block on shared-mutable storage keeps other threads from changing, as seen through
/// its binding `b` (analysis notes `locked-facts.md`; D142).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Hold {
    /// the length of the growable array the binding locks itself (`len(*b)`): an inner lock whose block locks
    /// further (an intention mark) excludes the inner write locks of other threads on the place and around it,
    /// but not those on places inside it (the elements)
    Length,
    /// everything reached through the binding (`*b` and the places inside it): a read or write lock that is not a
    /// frame, or an inner read or write lock, excludes every other thread that could write there
    Whole,
}

pub(crate) struct Bounds<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// what may change the lengths of the body's sequences
    lengths: Lengths<'r>,
    /// the midpoints of unsigned values the body computes
    midpoints: Midpoints<'r>,
    /// the bindings of `lock` blocks on shared-mutable storage whose locks keep facts about the locked place while
    /// the block is open ([`Fact::Held`]), with what they keep
    holds: HashMap<Local, Hold>,
    /// the locals linked only for the duration of single calls (none without the call summaries)
    transient: TransientLinks,
    /// the orders of the states the analysis asked about last ([`Self::order`])
    orders: RecentOrders,
}

impl<'r> Bounds<'r> {
    /// The analysis without call summaries: every local whose address is taken may change at every call.
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Bounds<'r> {
        let holds = holds(body);
        let (lengths, midpoints) = (Lengths::new(rel, body), Midpoints::new(rel, body));
        let (transient, orders) = (TransientLinks::default(), RecentOrders::default());
        Bounds { rel, body, lengths, midpoints, holds, transient, orders }
    }

    /// The analysis with the call summaries: a local whose links each live for one call only is changed by those
    /// calls ([`Self::transient_call`]) and by statements naming it, not by other calls or writes through links
    /// ([`super::transient_links`]).
    pub fn with_summaries(rel: &'r TypeRel<'r>, body: &'r Body, summaries: &Summaries) -> Bounds<'r> {
        let transient = TransientLinks::find(rel, body, summaries);
        let lengths = Lengths::without_transient(rel, body, &transient.locals());
        let (midpoints, orders) = (Midpoints::new(rel, body), RecentOrders::default());
        Bounds { rel, body, lengths, midpoints, holds: holds(body), transient, orders }
    }

    /// The operand as a value of the order facts: a whole local, or an integer constant that is not negative
    /// ([`Self::constant`]).
    fn val(&self, op: &Operand) -> Option<Val> {
        if let Some(c) = self.constant(op) {
            return Some(Val::C(c));
        }
        match op {
            Operand::Const(_) => None,
            Operand::Copy(p) | Operand::Move(p) if let Some(l) = p.whole_local() => Some(Val::L(l)),
            // a part of a place, or a global, as it is now (not a move out of it, which ends what is known about it)
            Operand::Copy(p) => Some(Val::P(p.clone())),
            _ => None,
        }
    }

    /// The value of an integer constant that is not negative: a literal ([`Self::int_const`]), or a read of an
    /// immutable global with a constant initializer (`usize N = 1000`), whose value no call or write changes.
    fn constant(&self, op: &Operand) -> Option<u128> {
        match op {
            Operand::Const(c) => self.int_const(c),
            Operand::Copy(p) | Operand::Move(p) => u128::try_from(self.rel.static_const(p)?).ok(),
        }
    }

    fn kill_local(s: &mut State, l: Local) {
        s.retain(|f| !mentions_local(f, l));
    }

    /// Whether the value at `q` may change through aliases (calls, writes through links or into globals): it is
    /// reached through a pointer (a dereference, an element of a slice: [`Lengths::through_pointer`]), lies in a
    /// global or in elements that links from elsewhere lead to ([`Lengths::in_linked_elements`]).
    fn volatile_value(&self, q: &Place) -> bool {
        self.found_by_pointer(q) || self.lengths.in_linked_elements(q)
    }

    /// Whether `q` is reached through a pointer or lies in a global: it may be any linked storage of the body.
    fn found_by_pointer(&self, q: &Place) -> bool {
        q.global.is_some() || self.lengths.through_pointer(q)
    }

    /// A write to (or a move out of) the place `p`: it ends the length facts of the sequences it may replace. A
    /// write inside an element (`a[i] = x`, `(*s)[i] = x`) leaves the length of the sequence as it is.
    fn write(&self, s: &mut State, p: &Place) {
        s.retain(|f| !len_fact(f).is_some_and(|q| replaces(p, q)));
        self.overwrite_values(s, p);
    }

    /// The destruction of the value at `p`: like a write, except that the length facts of the sequences in it stay.
    /// The destroyed place is not read again before it is assigned a new value, which ends them; until then they
    /// relate the locals that read the lengths (`if a.len == 0 { return }` and then `a.len - 1` where the
    /// destruction of `a` at the end of the function comes between the read of the length and the subtraction).
    fn destroy(&self, s: &mut State, p: &Place) {
        self.overwrite_values(s, p);
    }

    /// What a write to `p` ends besides the lengths of the sequences it replaces: the values of the places it may
    /// change, and the facts a write through a link may invalidate.
    fn overwrite_values(&self, s: &mut State, p: &Place) {
        let changed = self.changed_values(p);
        s.retain(|f| !value_places(f).into_iter().any(&changed));
        if self.lengths.through_pointer(p) {
            // a value without sequences, links or owners in it cannot change a length elsewhere when it is
            // overwritten (`v[i] = 0` through a link), but it may be a local that a link points to; one with links
            // or owners but no sequence (`heap.items[i] = item`) changes only what stored pointers lead to
            match self.lengths.overwrite(p) {
                Overwrite::Nothing => self.kill_addressed(s),
                Overwrite::Pointers => self.kill_reached(s, |q| self.lengths.through_stored_pointer(q)),
                Overwrite::Sequences => self.kill_aliased(s),
            }
        } else {
            let changed = self.changed_lengths(p);
            s.retain(|f| !len_fact(f).is_some_and(&changed));
        }
    }

    /// The places whose value a write to `p` may change: those in `p` and around it, and for a write that may reach a
    /// value loaded through a link or from a global the volatile ones ([`Self::volatile_value`]). That is any write
    /// through a link or a slice, into a global, into a local a link or slice may point into or into elements that are
    /// linked. Only the first may change elements that are linked but named by a local (they are the storage of no
    /// other local).
    fn changed_values(&self, p: &Place) -> impl Fn(&Place) -> bool {
        let indirect = self.lengths.through_pointer(p);
        let aliasing = self.lengths.may_be_linked(p);
        let reached =
            move |q: &Place| if indirect { self.volatile_value(q) } else { aliasing && self.found_by_pointer(q) };
        move |q| replaces(p, q) || reached(q)
    }

    /// The sequences elsewhere whose length a direct write to `p` (not through a pointer) may change: a write to storage
    /// that links may point to may replace a sequence a link with an unknown target reaches (`r := id(&mut v)`, then
    /// `v = [7]`: `r.len` is the new length), or a link or owner on the way to one.
    fn changed_lengths(&self, p: &Place) -> impl Fn(&Place) -> bool {
        let written = self.lengths.may_be_linked(p).then(|| self.rel.place_ty(&self.body.locals, p));
        move |q| written.is_some_and(|w| w.is_none_or(|w| self.rel.write_may_reach(&self.body.locals, q, w)))
    }

    /// The facts a call of `callee` may invalidate: those of [`Self::kill_aliased`], except the lengths and values the
    /// callee's write summary keeps ([`Lengths::survives_call`], [`Lengths::value_survives_call`]).
    fn kill_at_call(&self, s: &mut State, callee: &Callee) {
        let addressed = self.lengths.addressed();
        s.retain(|f| {
            let kept = match len_fact(f) {
                Some(q) => {
                    let resized = self.lengths.volatile(q) && !self.lengths.survives_call(callee, q);
                    !resized && !len_holders(f).iter().any(|l| addressed.contains(l))
                }
                None => !names_local(f, &|l| addressed.contains(&l)),
            };
            let changed = |q: &Place| self.volatile_value(q) && !self.lengths.value_survives_call(callee, q);
            kept && !value_places(f).into_iter().any(changed)
        });
    }

    /// Kills the facts about locals whose address is taken (a write through a link may change them).
    fn kill_addressed(&self, s: &mut State) {
        self.kill_reached(s, |_| false)
    }

    /// Kills the facts that a write through a link may invalidate: lengths of sequences reached through
    /// dereferences (or shared), the values of volatile places, and every fact about a local whose address is taken.
    fn kill_aliased(&self, s: &mut State) {
        self.kill_reached(s, |_| true);
        s.retain(|f| !value_places(f).into_iter().any(|q| self.volatile_value(q)));
    }

    /// The end of the `lock` blocks whose bindings link the places `released`: their bindings no longer hold.
    fn release(&self, s: &mut State, released: impl Fn(&Place) -> bool) {
        let closed = |b: &Local| self.body.sync_bindings.get(b).is_some_and(&released);
        s.retain(|f| !matches!(f, Fact::Held(b) if closed(b)));
    }

    /// Kills what [`Self::kill_aliased`] kills, except the facts about places that the locks of open `lock` blocks
    /// keep other threads from changing ([`held`]): at the acquisition and release of an inner lock (D142), other
    /// threads may write the parts of the storage that the thread does not hold, never those it holds.
    fn kill_unheld(&self, s: &mut State) {
        let open: HashMap<Local, Hold> = s
            .iter()
            .filter_map(|f| match f {
                Fact::Held(b) => self.holds.get(b).map(|h| (*b, *h)),
                _ => None,
            })
            .collect();
        let addressed = self.lengths.addressed();
        s.retain(|f| {
            !len_fact(f).is_some_and(|q| self.lengths.volatile(q) && !held(&open, q, Hold::Length))
                && !names_local(f, &|l| addressed.contains(&l))
                && !value_places(f).into_iter().any(|q| self.volatile_value(q) && !held(&open, q, Hold::Whole))
        });
    }

    /// Kills the facts that a write through a link may invalidate if it may change the volatile lengths `lost`: the
    /// facts about those lengths, and every fact about a local whose address is taken.
    fn kill_reached(&self, s: &mut State, lost: impl Fn(&Place) -> bool) {
        s.retain(|f| {
            !len_fact(f).is_some_and(|q| self.lengths.volatile(q) && lost(q))
                && !names_local(f, &|l| self.lengths.addressed().contains(&l))
        });
    }

    /// `dest = rv`: the write to `dest` and the moves out of the operands end the facts they change; a whole local
    /// `d` then gets the facts of its new value ([`Self::assigned_facts`]).
    fn assign(&self, s: &mut State, dest: &Place, rv: &Rvalue) {
        for o in rv.operands() {
            if let Operand::Move(p) = o
                && (!p.projection.is_empty()
                    || self.rel.place_ty(&self.body.locals, p).is_some_and(|t| !self.rel.is_int(t)))
            {
                self.write(s, p);
            }
        }
        self.write(s, dest);
        let Some(d) = dest.whole_local() else {
            return;
        };
        // facts derived from the old value of `d` are computed before `d` is killed
        let mut new: State = self.assigned_facts(s, d, rv).into_iter().collect();
        new.extend(counted_up(s, d, rv));
        if self.int_ty(d).is_some() {
            new.extend(self.integer_facts(s, d, rv));
        }
        Self::kill_local(s, d);
        self.keep_unwritten(&mut new, d);
        s.extend(new);
    }

    /// Of the facts `new` about the new value of the whole local `d`, computed from the state before the write to `d`,
    /// keeps those that hold after it. In them `d` stands for the new value, and everything else has to be a value the
    /// write leaves as it is: `l = *p + 1` gives `*p < l` for the value `*p` had before, and if `p` links to `l`, the
    /// write has just changed it. So the facts end that a write to `d` ends ([`Self::changed_values`],
    /// [`Self::changed_lengths`]), and those about a place indexed by `d`, which is another place now.
    ///
    /// Every rule that generates facts for an assignment has to pass its facts through here.
    fn keep_unwritten(&self, new: &mut State, d: Local) {
        let written = Place::local(d);
        let (values, lengths) = (self.changed_values(&written), self.changed_lengths(&written));
        new.retain(|f| {
            let value_changed = value_places(f).into_iter().any(|q| place_mentions(q, d) || values(q));
            // (the length of `d` itself is that of the new value: `d = new [..]`)
            let length_changed = len_fact(f).is_some_and(|q| *q != written && (place_mentions(q, d) || lengths(q)));
            !value_changed && !length_changed
        });
    }

    /// The facts `d = rv` establishes about the new value of the whole local `d`, computed from the facts about the
    /// operands and the old value of `d`.
    fn assigned_facts(&self, s: &State, d: Local, rv: &Rvalue) -> Vec<Fact> {
        match rv {
            // (a negative constant has no `Val` and gives no fact: see `signed`)
            Rvalue::Use(o @ (Operand::Const(Const::Int { .. }) | Operand::Copy(_)))
                if let Some(value) = self.constant(o) =>
            {
                match value {
                    0 => [vec![Fact::Const(d, 0)], counted_from_zero(s, d)].concat(),
                    _ => vec![Fact::Const(d, value)],
                }
            }
            Rvalue::Use(Operand::Const(Const::Int { .. })) => vec![],
            Rvalue::NewBuffer => vec![Fact::LenIs { seq: Place::local(d), base: None, k: 0 }],
            Rvalue::Use(Operand::Copy(q) | Operand::Move(q))
                if q.whole_local().is_some_and(|l| l != d) =>
            {
                let same_ty = self.body.local(q.local).ty == self.body.local(d).ty;
                if same_ty && self.rel.is_int(self.body.local(d).ty) {
                    vec![Fact::Eq(d.min(q.local), d.max(q.local))]
                } else if self.is_bool(q.local) {
                    // a copy of a boolean carries what is known about it
                    s.iter().filter_map(|f| renamed_bool(f, q.local, d)).collect()
                } else {
                    vec![]
                }
            }
            // a field or an element of integer type
            Rvalue::Use(Operand::Copy(q))
                if (q.global.is_some() || !q.projection.is_empty())
                    && !place_mentions(q, d)
                    && self.rel.place_ty(&self.body.locals, q).is_some_and(|t| self.rel.is_int(t)) =>
            {
                loaded(s, d, q)
            }
            // (the length of a growable array in a local whose address is taken is volatile: calls and
            // writes through links end the fact)
            Rvalue::Len(p) => match self.rel.place_ty(&self.body.locals, p).map(|t| self.rel.kind(t)) {
                Some(TyKind::Array { len, .. }) => vec![Fact::Const(d, len.value() as u128)],
                _ if !place_mentions(p, d) => vec![Fact::LenOf(d, p.clone())],
                _ => vec![],
            },
            // the binding of a `lock` block on shared-mutable storage: its block is open now
            Rvalue::Link { .. } if self.holds.contains_key(&d) => vec![Fact::Held(d)],
            Rvalue::Use(Operand::Const(Const::Bool(false))) => vec![Fact::False(d)],
            Rvalue::Use(Operand::Const(Const::Bool(true))) => vec![Fact::True(d)],
            // a comparison of integers (floats are not ordered where one is NaN: `!(x < y)` is not `y <= x`)
            Rvalue::Binary(op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne), a, b)
                if self.operand_int_ty(a).is_some() && self.operand_int_ty(b).is_some() =>
            {
                match (self.val(a), self.val(b)) {
                    (Some(x), Some(y)) if x != Val::L(d) && y != Val::L(d) => {
                        self.comparison(s, d, Fact::Cmp(d, *op, x, y))
                    }
                    // a comparison of values the facts cannot name (an element: the last part of
                    // `j > lo && j <= a.len && a[j - 1] > x`): what holds now still holds whenever it is true
                    _ => self.facts_when_true(s, d),
                }
            }
            Rvalue::Unary(UnOp::Not, Operand::Copy(c) | Operand::Move(c)) if c.whole_local().is_some() => {
                negation_facts(s, d, c.local)
            }
            // any other boolean: the facts that hold now hold whenever it is `true` (`a && x == y`)
            _ if self.is_bool(d) => self.facts_when_true(s, d),
            _ => vec![],
        }
    }

    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => self.assign(s, dest, rv),
            StatementKind::SetNone(p) => self.write(s, p),
            // a dead local keeps the value it had (facts about it stay true); it gets a new value only after
            // `StorageLive`, so the facts end there. Keeping them matters for temporaries such as the length read by a
            // loop condition (`while i < this.v.len { this.v[i] }`), which die before the branch. The facts about a
            // boolean (and those that hold depending on its value) are used only where it is read, which a dead local
            // is not: they end with it, so that the implications of the many conditions of a long body do not pile up.
            StatementKind::StorageLive(l) => Self::kill_local(s, *l),
            StatementKind::StorageDead(l) => s.retain(|f| !about_bool(f, *l)),
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => {
                // user destructors are implicit calls
                if runs_destructors(self.rel, self.body, st) {
                    self.kill_aliased(s);
                }
                for p in destroyed_places(st).map(|(ps, _)| ps).unwrap_or_default() {
                    self.destroy(s, p);
                    if let Some(b) = p.whole_local() {
                        s.retain(|f| *f != Fact::Held(b));
                    }
                }
            }
            // other threads may change shared-mutable storage while the thread does not hold its lock
            StatementKind::ReleaseLocks { targets } => {
                self.release(s, |p| targets.iter().any(|(q, _)| q == p));
                self.kill_aliased(s);
            }
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. }) => self.kill_aliased(s),
            // what the open blocks hold stays as it is: an inner lock only adds to what the thread holds, and its
            // release gives up only the places of its own block (analysis notes `locked-facts.md`)
            StatementKind::ReleaseInner { places, .. } => {
                self.release(s, |p| places.contains(p));
                self.kill_unheld(s);
            }
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. }) => {
                self.kill_unheld(s)
            }
            StatementKind::Rt(op) => self.passed(s, op),
            StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
        }
    }

    /// A bounds check that does not fail establishes `index < len` (check subsumption). The fact is generated whether
    /// or not the facts prove the check already: the transfer function must not depend on what is known (a state that
    /// loses the proving facts in a later round of a loop would otherwise never get the fact of the passed check).
    /// [`rests_on_residual`] tells the checks a passed check really proves from those proven without one.
    fn passed(&self, s: &mut State, op: &RtOp) {
        if let RtOpKind::CheckBounds { index, len } = &op.kind
            && let (Some(index), Some(len)) = (self.val(index), self.val(len))
        {
            s.insert(Fact::Checked { index, len, by: op.id });
        }
    }

    /// The order facts about the integer `d = rv`, computed from the facts about its operands and its old value
    /// (before `d` is assigned): those of arithmetic, midpoints, signs and casts, and the bounds of the old value
    /// that the new one keeps ([`updates`]).
    fn integer_facts(&self, s: &State, d: Local, rv: &Rvalue) -> Vec<Fact> {
        let mut out = self.arithmetic_facts(s, d, rv);
        out.extend(self.computed_facts(s, d, rv));
        // the other rules read the order of the values: they give nothing for an unsigned local without facts that
        // is neither a midpoint nor a cast (most temporaries)
        let ordered = self.midpoints.of(rv).is_some()
            || matches!(rv, Rvalue::Cast(..))
            || !self.is_unsigned(d)
            || s.iter().any(|f| mentions_local(f, d));
        if ordered {
            let order = self.order(s);
            out.extend(self.midpoint_facts(&order, d, rv));
            out.extend(self.signed_facts(&order, d, rv));
            out.extend(self.carried_facts(&order, d, rv));
        }
        out
    }

    /// `d = rv` computes a midpoint of `lo` and `hi` ([`Midpoints`]): `lo <= d <= hi` (for `(lo + hi) / 2` only where
    /// `lo <= hi` is known), and `d < hi` where `lo < hi` is known.
    fn midpoint_facts(&self, order: &Order, d: Local, rv: &Rvalue) -> Vec<Fact> {
        let Some(m) = self.midpoints.of(rv) else { return Vec::new() };
        let (lo, hi, mid) = (Val::L(m.lo), Val::L(m.hi), Val::L(d));
        let mut out = Vec::new();
        if m.form == Form::Halved || order.holds(&lo, &hi, false) {
            out.extend([Fact::Le(lo.clone(), mid.clone()), Fact::Le(mid.clone(), hi.clone())]);
        }
        if order.holds(&lo, &hi, true) {
            out.push(Fact::Lt(mid, hi));
        }
        out
    }

    /// The facts of a boolean `d` that holds the comparison `cmp`: the comparison, the facts that hold now, which
    /// hold whenever `d` is `true` (computed before `d` is assigned), and the orders that hold whenever `d` is `true`
    /// and whenever it is `false`. The latter survive the join after `a || x < n`, whose `false` edge needs `n <= x`.
    fn comparison(&self, s: &State, d: Local, cmp: Fact) -> Vec<Fact> {
        let mut out = self.facts_when_true(s, d);
        if let Fact::Cmp(_, op, x, y) = &cmp {
            out.extend(self.compared(s, *op, x, y, true).into_iter().map(|f| Fact::When(d, Box::new(f))));
            out.extend(self.compared(s, *op, x, y, false).into_iter().map(|f| Fact::Unless(d, Box::new(f))));
        }
        out.push(cmp);
        out
    }

    /// The order facts that hold where the comparison `x op y` evaluates to `holds`, given the facts `s`: an order
    /// (`n <= x` where `x < n` is `false`), both orders of an equality, and for a disequality `x != y` the strict
    /// order `x < y` where `x <= y` is known (an unsigned value is at least 0: `n != 0` gives `0 < n`).
    fn compared(&self, s: &State, op: BinOp, x: &Val, y: &Val, holds: bool) -> Vec<Fact> {
        match (op, holds) {
            (BinOp::Eq, true) | (BinOp::Ne, false) => {
                vec![Fact::Le(x.clone(), y.clone()), Fact::Le(y.clone(), x.clone())]
            }
            (BinOp::Eq, false) | (BinOp::Ne, true) => {
                let order = self.order(s);
                let at_most = |a: &Val, b: &Val| {
                    order.holds(a, b, false) || *a == Val::C(0) && matches!(b, Val::L(l) if self.is_unsigned(*l))
                };
                let strict = [(x, y), (y, x)].into_iter().filter(|(a, b)| at_most(a, b));
                strict.map(|(a, b)| Fact::Lt(a.clone(), b.clone())).collect()
            }
            _ => order_fact(op, x, y, !holds).into_iter().collect(),
        }
    }

    /// The facts that hold now as implications of the boolean `d`, which is assigned now (they hold whenever it is
    /// `true`).
    fn facts_when_true(&self, s: &State, d: Local) -> Vec<Fact> {
        let now = s.iter().filter(|f| is_plain(f)).filter(|f| !mentions_local(f, d));
        now.map(|f| Fact::When(d, Box::new(f.clone()))).collect()
    }

    /// Whether the local is a `u1`.
    fn is_bool(&self, l: Local) -> bool {
        matches!(self.rel.kind(self.body.local(l).ty), TyKind::Bool)
    }

    /// Whether `x < y` follows for a value `y` whose type has no larger values than `ty`, the type of the result of
    /// `x + 1`: then the increment cannot overflow. The order facts relate values as mathematical integers, also
    /// across types (casts, and the joins and updates that carry a bound through a value of another type: `n <= i <
    /// len` for a `u8` counter `n` and a `usize` loop counter `i`), so the value `y` reached must be checked: a local
    /// or place of a type with a largest value no larger, or a constant no larger.
    fn below_value_of_type(&self, order: &Order, ty: TyId, x: &Val) -> bool {
        let type_max = |ty: TyId| match self.rel.kind(ty) {
            TyKind::Int(i) => Some(i.range().1),
            _ => None,
        };
        let Some(max) = type_max(ty) else { return false };
        let fits = |y: &Val| match y {
            Val::C(c) => i128::try_from(*c).is_ok_and(|c| c <= max),
            Val::L(l) => type_max(self.body.local(*l).ty).is_some_and(|m| m <= max),
            Val::P(q) => self.rel.place_ty(&self.body.locals, q).and_then(type_max).is_some_and(|m| m <= max),
        };
        order.below_fitting_value(x, fits)
    }

    /// Whether the local is an unsigned integer.
    fn is_unsigned(&self, l: Local) -> bool {
        matches!(self.rel.kind(self.body.local(l).ty), TyKind::Int(i) if !i.is_signed())
    }

    fn terminator(&self, s: &mut State, b: usize, t: &TerminatorKind) {
        if let TerminatorKind::Call { callee, args, destination, .. } = t {
            self.transient_call(s, b, callee);
            let printing = callee.keeps_facts();
            if let Some(resize) = self.lengths.resize(callee, args) {
                let push = matches!(callee, Callee::Intrinsic { kind: Intrinsic::Push, .. });
                self.resize(s, &resize, push, args);
            } else if !printing {
                self.kill_at_call(s, callee);
                for a in args {
                    if let Operand::Copy(p) | Operand::Move(p) = a {
                        self.write(s, p);
                    }
                }
            }
            self.write(s, destination);
            if let Some(d) = destination.whole_local() {
                Self::kill_local(s, d);
            }
        }
    }

    /// The call ending block `b` is given the only links to the transiently linked locals of
    /// [`TransientLinks::at_call`]. Through such a link (a shared one too: unsafe code may write through it) it may
    /// change everything in the local except the lengths of the growable arrays and slices in its own storage (not
    /// reached through a pointer) that its length summary keeps.
    fn transient_call(&self, s: &mut State, b: usize, callee: &Callee) {
        for &l in self.transient.at_call(b) {
            // the values of places in the local, and every other fact about it
            self.overwrite_values(s, &Place::local(l));
            let kept = |q: &Place| {
                q.global.is_none()
                    && q.local == l
                    && !self.lengths.through_pointer(q)
                    && matches!(
                        self.rel.place_ty(&self.body.locals, q).map(|t| self.rel.kind(t)),
                        Some(TyKind::Buffer(_) | TyKind::Slice { .. })
                    )
                    && self.lengths.survives_call(callee, q)
            };
            s.retain(|f| !mentions_local(f, l) || len_fact(f).is_some_and(kept));
        }
    }

    fn edges(&self, b: usize, s: &State) -> Vec<(BlockId, Option<State>)> {
        let mut s = s.clone();
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(&mut s, &st.kind);
        }
        self.terminator(&mut s, b, &bb.terminator.kind);
        match &bb.terminator.kind {
            TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ }
                if c.whole_local().is_some() =>
            {
                // the facts each edge adds, from the facts at the end of the block
                let (mut on_then, mut on_else) = (Vec::new(), Vec::new());
                for f in &s {
                    match f {
                        Fact::Cmp(x, op, a, b) if *x == c.local => {
                            on_then.extend(self.compared(&s, *op, a, b, true));
                            on_else.extend(self.compared(&s, *op, a, b, false));
                        }
                        Fact::When(x, f) if *x == c.local => on_then.push((**f).clone()),
                        Fact::Unless(x, f) if *x == c.local => on_else.push((**f).clone()),
                        _ => {}
                    }
                }
                // an edge the facts show not to be taken is not reached: a state for it would make the joins after
                // it lose what the other paths know (the path of the call in `a || f()` reaches the join of `||`
                // after the path of `a`, whose edges are then followed with `True` alone)
                let taken = |value: bool| !s.contains(&if value { Fact::False(c.local) } else { Fact::True(c.local) });
                let then_state = taken(true).then(|| {
                    let mut t = s.clone();
                    t.extend(on_then);
                    t
                });
                let else_state = taken(false).then(|| {
                    s.extend(on_else);
                    s
                });
                vec![(*then, then_state), (*else_, else_state)]
            }
            k => super::dataflow::on_all_edges(k, Some(s)),
        }
    }

    /// Whether `index < len` follows from the facts.
    fn proves(&self, s: &State, index: &Val, len: &Val) -> bool {
        self.order(s).holds(index, len, true)
    }

    /// The order facts of the state `s` ([`RecentOrders`]: built once for the states asked about repeatedly).
    fn order(&self, s: &State) -> std::rc::Rc<Order> {
        self.orders.of(s)
    }

    /// `push` / `pop` (`resize`): the facts about the lengths it may change end ([`Lengths::resized`]), except that a
    /// `push` adds one to the known length of its array and leaves it not empty (`0 < len`: the last element of an
    /// array just pushed to is at `len - 1`); the values moved in or out are written.
    fn resize(&self, s: &mut State, resize: &Resize, push: bool, args: &[Operand]) {
        let grown: Vec<Fact> = match resize.buffer() {
            Some(buffer) if push => {
                let counted = s.iter().filter_map(|f| match f {
                    Fact::LenIs { seq, base, k } if seq == buffer => {
                        Some(Fact::LenIs { seq: seq.clone(), base: *base, k: k + 1 })
                    }
                    _ => None,
                });
                let not_empty = Fact::BelowLen { x: Val::C(0), seq: buffer.clone(), strict: true };
                counted.chain([not_empty]).collect()
            }
            _ => Vec::new(),
        };
        s.retain(|f| !len_fact(f).is_some_and(|q| self.lengths.resized(resize, q)));
        // an element of the array may be another one afterwards (`pop` then `push`)
        let in_array = |q: &Place| {
            resize.buffer().is_none_or(|b| replaces(b, q))
                || resize.is_aliased() && self.volatile_value(q)
                || resize.is_linked() && self.lengths.through_pointer(q)
        };
        s.retain(|f| !value_places(f).into_iter().any(in_array));
        s.extend(grown);
        for a in args.iter().skip(1) {
            if let Operand::Move(p) = a {
                self.write(s, p);
            }
        }
    }

    /// The states at the starts of the blocks (`None` for unreachable blocks).
    fn block_states(&self) -> Vec<Option<State>> {
        let transfer = |b: usize, s: &State| self.edges(b, s);
        let unsigned = |l: Local| self.is_unsigned(l);
        let heads = loop_heads(self.body);
        let join = |b: usize, acc: &mut State, new: &State| join(acc, new, heads[b], &self.orders, &unsigned);
        forward_at(self.body, State::new(), &join, &transfer)
    }

    /// Calls `f` for every statement `wanted` selects in a reached block, with the facts before it, its block and
    /// its index. The analysis runs only for a body with such a statement, and a block is executed only up to the
    /// last one.
    fn each_wanted(&self, wanted: impl Fn(&Statement) -> bool, mut f: impl FnMut(&State, usize, usize, &Statement)) {
        if !self.body.blocks.iter().flat_map(|bb| &bb.statements).any(&wanted) {
            return;
        }
        for (b, s) in self.block_states().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let statements = &self.body.blocks[b].statements;
            let Some(last) = statements.iter().rposition(&wanted) else { continue };
            for (i, st) in statements[..=last].iter().enumerate() {
                if wanted(st) {
                    f(&s, b, i, st);
                }
                self.statement(&mut s, &st.kind);
            }
        }
    }

    /// The positions (block, statement) of the integer operations whose overflow checks the order facts make
    /// unnecessary ([`Self::proven_arithmetic`]) and of the slices `p[lo..hi]` whose bounds are proven,
    /// `lo <= hi <= len`: both from one run of the analysis.
    fn proven_arithmetic_and_slices(&self) -> (Positions, Positions) {
        let (mut arithmetic, mut slices) = (Vec::new(), Vec::new());
        let wanted = |st: &Statement| self.arithmetic_candidate(&st.kind).is_some() || is_slice(st);
        self.each_wanted(wanted, |s, b, i, st| {
            if self.arithmetic_proven(s, &st.kind) {
                arithmetic.push((b, i));
            }
            if let StatementKind::Assign(_, Rvalue::SliceOf { place, lo, hi, .. }) = &st.kind
                && self.slice_proven(s, place, lo, hi.as_ref())
            {
                slices.push((b, i));
            }
        });
        (arithmetic, slices)
    }

    /// The positions (block, statement) of the integer `a - b` (unsigned), `a + 1` and unsigned `a * b`, `a + b`
    /// whose overflow checks the order facts make unnecessary: `b <= a`, `a < y` for some `y` whose type fits in that
    /// of `a` ([`Self::below_value_of_type`]), a sum beside a length ([`Self::sum_beside_lengths`]), and a
    /// result at most a product computed before ([`Self::bounded_by_product`]).
    fn proven_arithmetic(&self) -> Positions {
        let mut out = Vec::new();
        let is_candidate = |st: &Statement| self.arithmetic_candidate(&st.kind).is_some();
        self.each_wanted(is_candidate, |s, b, i, st| {
            if self.arithmetic_proven(s, &st.kind) {
                out.push((b, i));
            }
        });
        out
    }

    /// Whether the statement is an integer operation ([`Self::arithmetic_candidate`]) whose overflow check the facts
    /// `s` before it make unnecessary (see [`Self::proven_arithmetic`]).
    ///
    /// The rules other than the product rules need only the type of the result, so they also apply where the
    /// result is stored straight into a place with a projection (`this.at += 1` through a link). The facts are those
    /// before the statement, about its operands; where the destination is stored does not matter.
    fn arithmetic_proven(&self, s: &State, st: &StatementKind) -> bool {
        let Some(Arithmetic { ty, dest, op, x, y }) = self.arithmetic_candidate(st) else { return false };
        let order = self.order(s);
        let by_product = |order: &Order| dest.is_some_and(|d| self.bounded_by_product(s, order, d, op, &x, &y));
        match op {
            BinOp::Sub => order.holds(&y, &x, false),
            BinOp::Add if y == Val::C(1) && self.below_value_of_type(&order, ty, &x) => true,
            BinOp::Add if x == Val::C(1) && self.below_value_of_type(&order, ty, &y) => true,
            BinOp::Add => self.sum_beside_lengths(&order, ty, &x, &y) || by_product(&order),
            BinOp::Mul => by_product(&order),
            _ => false,
        }
    }

    /// The checked integer operation `dest = x op y` of a statement, if one of the rules of
    /// [`Self::proven_arithmetic`] may apply to it: an unsigned `a - b`, `a + b` or `a * b`, or an `a + 1`. (The
    /// analysis need not run for a body without one.)
    fn arithmetic_candidate(&self, st: &StatementKind) -> Option<Arithmetic> {
        let StatementKind::Assign(dest, Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, y)) = st else {
            return None;
        };
        let ty = self.rel.place_ty(&self.body.locals, dest)?;
        let TyKind::Int(int) = self.rel.kind(ty) else { return None };
        let (x, y) = (self.val(x)?, self.val(y)?);
        let increment = *op == BinOp::Add && (x == Val::C(1) || y == Val::C(1));
        let candidate = Arithmetic { ty, dest: dest.whole_local(), op: *op, x, y };
        (increment || !int.is_signed()).then_some(candidate)
    }

    /// Whether `lo <= hi <= len` holds for the slice `place[lo..hi]` (`hi` is the length if absent).
    fn slice_proven(&self, s: &State, place: &Place, lo: &Operand, hi: Option<&Operand>) -> bool {
        let order = self.order(s);
        let len = self.length(s, place);
        let (Some(lo), hi) = (self.val(lo), hi.map(|h| self.val(h))) else { return false };
        let hi = match hi {
            Some(Some(h)) => Some(h),
            Some(None) => return false,
            None => None,
        };
        // the bounds are unsigned: 0 is at most everything
        let le = |a: &Val, b: Option<&Val>| *a == Val::C(0) || b.is_some_and(|b| order.holds(a, b, false));
        match (&hi, &len) {
            (Some(h), len) => le(&lo, Some(h)) && le(h, len.as_ref()),
            (None, len) => le(&lo, len.as_ref()),
        }
    }

    /// The length of the sequence at `place` as a value: the constant length of an array, or a local holding the
    /// current length (the target of a slice has the length of the slice, the element storage of a growable array
    /// the length of the array: `(*this.s)[..]` that of `this.s`).
    fn length(&self, s: &State, place: &Place) -> Option<Val> {
        let ty = self.rel.place_ty(&self.body.locals, place);
        if let Some(TyKind::Array { len, .. }) = ty.map(|t| self.rel.kind(t)) {
            return Some(Val::C(len.value() as u128));
        }
        let target_of = place.projection.split_last().filter(|(last, _)| **last == Projection::Deref).map(|(_, rest)| {
            Place { projection: rest.to_vec(), ..place.clone() }
        });
        let sequence = target_of.filter(|p| {
            let kind = self.rel.place_ty(&self.body.locals, p).map(|t| self.rel.kind(t));
            matches!(kind, Some(TyKind::Slice { .. } | TyKind::Buffer(_)))
        });
        s.iter().find_map(|f| match f {
            Fact::LenOf(l, q) if q == place || Some(q) == sequence.as_ref() => Some(Val::L(*l)),
            _ => None,
        })
    }

    /// The verdicts of the bounds checks of the body, and the checks among the proven ones that an earlier check
    /// subsumes (they are proven only with the facts of passed checks), each with that check.
    pub fn run(&self) -> (HashMap<InstrId, Verdict>, HashMap<InstrId, InstrId>) {
        let mut out = HashMap::new();
        let mut subsumed = HashMap::new();
        let hints = std::cell::OnceCell::new();
        let search = std::cell::OnceCell::new();
        self.each_check(|s, b, id, values| {
            let proven = values.as_ref().is_some_and(|(i, n)| self.proves(s, i, n));
            if let (Some((i, n)), true) = (&values, proven)
                && let Some(by) = self.subsuming(s, i, n)
            {
                subsumed.insert(id, by);
            }
            let v = if proven {
                Verdict::Proven
            } else {
                let advice = values.as_ref().and_then(|(i, n)| {
                    // (no precondition helps an index into shared storage: the length may change before the lock)
                    if let Some(a) = shared::advice(self, &self.order(s), self.check_span(b, id), i, n) {
                        return Some(a);
                    }
                    let missing = search.get_or_init(|| Search::new(self)).as_ref().and_then(|p| p.missing(s, id, i, n));
                    missing.or_else(|| hints.get_or_init(|| Hints::new(self)).advice(s, b, i, n))
                });
                let (why, remedy, missing) = match advice {
                    Some(a) => (a.why, Some(a.remedy), a.condition.map(|c| c.holds)),
                    None => (UNKNOWN_INDEX.to_string(), None, None),
                };
                let condition = self.check_condition(b, id).or(missing);
                Verdict::Residual(vec![Reason::new(ReasonKind::DynamicIndex, why).remedy(remedy).condition(condition)])
            };
            out.insert(id, v);
        });
        let subsumed = rests_on_residual(subsumed, &out);
        (out, subsumed)
    }

    /// What the check `id` in the block `block` tests, as a condition in the source (`i < xs.len`), if the index is a
    /// variable there and the sequence has a name.
    fn check_condition(&self, block: usize, id: InstrId) -> Option<String> {
        let RtOpKind::CheckBounds { index, len } = self.body.blocks[block].statements.iter().find_map(|st| match &st.kind {
            StatementKind::Rt(op) if op.id == id => Some(&op.kind),
            _ => None,
        })?
        else {
            return None;
        };
        Some(format!("{} < {}.len", variable_text(self.body, index)?, self.measured_sequence(len)?))
    }

    /// The source text of the sequence whose length the operand `len` was read from.
    fn measured_sequence(&self, len: &Operand) -> Option<String> {
        let local = len.place()?.whole_local()?;
        let mut lengths = self.body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(d, Rvalue::Len(p)) if d.whole_local() == Some(local) => Some(p),
            _ => None,
        });
        place_text(self.rel, self.body, lengths.next()?)
    }

    /// The source span of the check `id` in the block `block`.
    fn check_span(&self, block: usize, id: InstrId) -> Span {
        let statements = &self.body.blocks[block].statements;
        let check = statements.iter().find(|st| matches!(&st.kind, StatementKind::Rt(op) if op.id == id));
        check.map_or(self.body.span, |st| st.origin.span)
    }

    /// The bounds checks the facts prove.
    fn proven_checks(&self) -> std::collections::HashSet<InstrId> {
        let mut out = std::collections::HashSet::new();
        self.each_check(|s, _, id, values| {
            if values.is_some_and(|(i, n)| self.proves(s, &i, &n)) {
                out.insert(id);
            }
        });
        out
    }

    /// Calls `f` for every bounds check of the body in a reached block, with the facts before it, its block, its id
    /// and its index and length as values (`None` if one is not a value of the facts).
    fn each_check(&self, mut f: impl FnMut(&State, usize, InstrId, Option<(Val, Val)>)) {
        let is_check =
            |st: &Statement| matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckBounds { .. }));
        self.each_wanted(is_check, |s, b, _, st| {
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::CheckBounds { index, len } = &op.kind
            {
                f(s, b, op.id, self.val(index).zip(self.val(len)));
            }
        });
    }

    /// The passed check that proves `index < len` where the other facts do not: the first one that proves it alone
    /// with them, or else the first one (several are needed together).
    fn subsuming(&self, s: &State, index: &Val, len: &Val) -> Option<InstrId> {
        let (checks, rest): (State, State) = s.iter().cloned().partition(|f| matches!(f, Fact::Checked { .. }));
        if checks.is_empty() || self.proves(&rest, index, len) {
            return None;
        }
        let by = |f: &Fact| match f {
            Fact::Checked { by, .. } => Some(*by),
            _ => None,
        };
        let alone = checks.iter().find(|c| {
            let mut with: State = rest.clone();
            with.insert((*c).clone());
            self.proves(&with, index, len)
        });
        alone.or(checks.first()).and_then(by)
    }
}

/// The subsumed checks that rest on a check that stays, each with that check: a check subsumed by a proven one is
/// proven by the facts that prove that one (its values are the same), and a chain of subsumed checks ends at the
/// first of them.
fn rests_on_residual(
    subsumed: HashMap<InstrId, InstrId>,
    verdicts: &HashMap<InstrId, Verdict>,
) -> HashMap<InstrId, InstrId> {
    let first = |mut by: InstrId| {
        // (a chain visits each check at most once: bounded by the number of subsumed checks)
        for _ in 0..subsumed.len() {
            match subsumed.get(&by) {
                Some(earlier) => by = *earlier,
                None => break,
            }
        }
        by
    };
    let stays = |by: &InstrId| matches!(verdicts.get(by), Some(Verdict::Residual(_)));
    subsumed.iter().map(|(id, by)| (*id, first(*by))).filter(|(_, by)| stays(by)).collect()
}

/// Removes the overflow checks of the unsigned `a - b` with `b <= a`, of the `a + 1` with `a < y` and of the unsigned
/// products and row-major sums below a product computed before (`i * n + j` below `n * n`) that the order facts prove
/// (as `ranges::elide_overflow_checks` does for the ones its intervals prove), and the bounds checks of the slices
/// `p[lo..hi]` whose bounds they prove (they become `checked: false`; not instrumentation sites: they have no verdicts;
/// the report lists the overflow checks that remain). One run of the analysis per body serves both: it reads a checked and an unchecked operation
/// alike, so the overflow checks it removes do not change the facts the slices are proven with. The overflow rules
/// other than those of products also hold where the result is stored straight into a field or element (`ts.pointer
/// += 1` through a link): they need only the type of the result and the facts about the operands before the
/// statement, which end at every write or call that may change them like all facts about places.
pub(crate) fn elide_ordered_overflow_and_slice_checks(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>) {
    for body in bodies.values_mut() {
        let (arithmetic, slices) = Bounds::new(rel, body).proven_arithmetic_and_slices();
        for (block, statement) in arithmetic {
            let StatementKind::Assign(_, rv) = &mut body.blocks[block].statements[statement].kind else { continue };
            if let Rvalue::Binary(op, a, b) = rv {
                *rv = Rvalue::UncheckedBinary(*op, a.clone(), b.clone());
            }
        }
        for (block, statement) in slices {
            let st = &mut body.blocks[block].statements[statement].kind;
            if let StatementKind::Assign(_, Rvalue::SliceOf { checked, .. }) = st {
                *checked = false;
            }
        }
    }
}

/// Whether the statement takes a slice `p[lo..hi]`.
fn is_slice(st: &Statement) -> bool {
    matches!(&st.kind, StatementKind::Assign(_, Rvalue::SliceOf { .. }))
}

/// Whether the order facts prove that the integer operation of the statement `statement` of the block `block` of
/// `body` cannot overflow (for the search of missing preconditions, D242).
pub(crate) fn proves_arithmetic(rel: &TypeRel, body: &Body, block: usize, statement: usize) -> bool {
    Bounds::new(rel, body).proven_arithmetic().contains(&(block, statement))
}

