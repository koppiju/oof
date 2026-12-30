//! Integer ranges: elimination of overflow checks.
//!
//! A forward interval analysis over the integer locals of a body. It knows, at every program point, an interval
//! ([`Interval`]) containing the value of each *tracked* local. An `Add`, `Sub` or `Mul` whose mathematical result
//! lies in the range of its type for all values in the intervals of its operands cannot overflow: it becomes
//! [`Rvalue::UncheckedBinary`], which the code generator emits without the check (so does the negation `-x` of a
//! signed integer whose interval excludes the smallest value, as `0 - x`).
//!
//! Intervals come from constants (immutable constant globals included), copies, casts (`u8 as i64` is in
//! `0..=255`), interval arithmetic (saturating `+|` and `-|` clamp to the type), remainders and divisions by positive
//! divisors, masks, right shifts, the lengths
//! of arrays (constant) and of other sequences (at most `isize::MAX` for elements that occupy memory:
//! [`super::length_bound`]), the elements of constant arrays and of the slices of them ([`super::elements`]), the
//! ranges of the values functions return and of the values of fields ([`Summaries`]), the width of a type for a count of
//! its bits ([`super::known_results::counts_bits`]),
//! the results of the compiler-known functions `max`, `min`, `clamp` and `saturating_pow`
//! ([`super::known_results`]), and from branches. Characters are bytes: a `char` has the interval of a `u8`
//! (`c <= 'Z'` bounds `c as u8 + 32`; no arithmetic is defined on `char` itself).
//!
//! *Optional payloads.* A stable local of an optional integer type (`?usize`) has an interval too: it holds the
//! payload whenever the local holds one (for `none` any interval is right; the analysis uses the point 0). It comes
//! from `some(x)`, copies and calls (the summary of a function returning `?usize` is the hull of the payloads it
//! returns: `index_of` returns indices below a length), and it is read only through the payload projection
//! (`c := t.index_of(&':') else ..` makes `c + 1` safe). The whole optional is never an operand of comparisons or
//! arithmetic; a write into it (to its payload) ends its interval.
//!
//! *Slices.* The interval of a stable local with a slice is that of its length ([`slice_lengths`]); a slice of an array is
//! no longer than the array ([`super::view_lengths`]). What all calls of a function pass for a slice holds for the
//! parameter ([`views`]).
//!
//! *Sums.* A local that a loop only adds to is bounded by the number of the additions ([`accumulators`]).
//!
//! Everything else has the range of its type. Three kinds of facts connect branches with intervals ([`State`]):
//!
//! - *comparisons*: a boolean holds `a rel b` ([`Cmp`]). On the edges of a branch on it both operands are refined
//!   (`i < n` gives `i <= max(n) - 1` on the true edge, which is why a loop counter below a bound of its own type
//!   is incremented without a check);
//! - *orders* `a <= b` between locals, from the same edges, from copies, from `d = a + y` / `d = a - y` with `y` not
//!   negative (`a <= d` / `d <= a`) and from the arguments of `max` and `min`: what intervals cannot express about
//!   two unknown values (`b - a` is not negative; `a != b` then means `a < b`, as at the end of `for i in a..=b`);
//! - *implied intervals*: what holds whenever a boolean has a certain value, for the conditions `a && b` and
//!   `a || b`, whose value is computed on two paths.
//!
//! A boolean `d = !c` holds the negation of what `c` holds: its comparison negated, its constant flipped, and its
//! implied intervals with the other value (`if !(x < 100 && y < 100) { return }`).
//!
//! *Soundness.* Only locals that can change by nothing but an assignment to the whole local are tracked: integer locals
//! that are not shared-mutable and that no link through which they may change is taken of
//! ([`TypeRel::writable_through_links`]: a `mut` link or raw address, and a shared link where unsafe code may write
//! through it, [`super::shared_writes`]; this is more conservative than ending the facts at the calls and writes that
//! may reach a linked local, as the bounds analysis does). The same holds for the booleans with facts. Everything known
//! about a local ends with every assignment to it, with a call that stores its result in it and with `StorageLive`. A
//! checked operation that is not proven panics on overflow, so after it its result is in the range of the type: results
//! are intersected with that range, never wrapped; a cast wraps, so its result is known only if the source fits the
//! target type. The join keeps the hull of the intervals and the facts that hold on all paths. The ranges of returned
//! values and of fields are justified at [`summaries`] and in [`fields`].
//!
//! *Termination.* At loop heads the join widens: a growing bound jumps to the next *landmark* (the constants of the
//! body and their neighbours, the bounds of the integer types), and after [`WIDENING_STEPS`] changes of a loop head
//! only to the bounds of the integer types. The refinement by the loop condition recovers the bound inside the
//! loop. Implied intervals do not live across loop heads.

mod accumulators;
mod failures;
mod fields;
mod interval;
mod lookups;
mod orders;
mod reach;
mod refined;
mod slice_lengths;
mod steps;
mod unstored;
mod views;

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use self::accumulators::Caps;
use self::fields::{Field, Unanalysed, declared_int, int_field};
use self::interval::Interval;
use self::lookups::{Lookups, Reads};
use self::orders::Orders;
use self::refined::{Intervals, Refined};
pub(crate) use self::reach::{CallSite, Reach, reach};
pub(crate) use self::steps::{Direction, Steps};
use self::unstored::Unstored;
use self::views::{ClosedFunctions, PassedViews, ViewParam, ViewPart};
use super::dataflow::{Edges, forward_at, loop_heads, on_all_edges};
use super::elements::{self, ElementResults, Elements};
use super::known_results::{KnownResult, counts_bits, known_result};
use super::local_map::LocalMap;
use super::types::TypeRel;
use super::view_lengths::ViewLengths;
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Const, Local, Operand, Place, Projection, RETURN_PLACE, RtOp, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use super::sorted_defs;
use crate::utils::cancel;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The intervals of locals, in a map that is cheap to clone ([`LocalMap`]): the analysis clones its state for every
/// block and every branch edge, and a function with many calls tracks a local per call.
type LocalRanges = LocalMap<Interval>;

/// How often the in-state of a loop head may grow towards landmarks before growing bounds jump to the bounds of the
/// type.
const WIDENING_STEPS: u32 = 12;

/// How often the summaries are recomputed with those of the previous round (the range of a returned value reaches
/// a caller's caller, and the fields it is stored in, in the next round).
const SUMMARY_ROUNDS: usize = 3;

/// What the analysis of a body may assume about the rest of the program.
#[derive(Debug, Default, PartialEq)]
struct Summaries {
    /// for functions returning an integer: an interval containing every value the function returns. A function
    /// without an entry may return any value of its return type
    returns: HashMap<DefId, Interval>,
    /// *field range invariants*: for integer fields of structs, an interval containing every value a
    /// load of the field yields. A field without an entry may hold any value of its type
    fields: HashMap<Field, Interval>,
    /// for the parameters that are slices, and whose arguments are known at every call ([`views`]): the interval of the
    /// lengths of the slices passed, and that of their elements
    views: HashMap<ViewParam, Interval>,
    /// the parameters `views` is about (the same in every round)
    closed: Rc<ClosedFunctions>,
    /// the functions returning an element of one of their view parameters ([`ElementResults`]): a call passing a
    /// constant array (or a view of one) for it returns a value in the range of its elements. The same in every
    /// round (a property of the bodies alone)
    element_results: Rc<ElementResults>,
}

/// What a body contributes to the summaries.
#[derive(Debug, Default)]
struct BodySummary {
    /// the hull of the values the body returns, if it returns an integer and more is known than its type
    returned: Option<Interval>,
    /// for every integer field the body stores to: the hull of the stored values
    stores: HashMap<Field, Interval>,
    /// what the calls of the body pass for the parameters that are views
    passed: PassedViews,
}

/// The results of the analysis of one body, with the summary entries it read ([`lookups`]).
#[derive(Debug)]
struct BodyResults {
    reads: Reads,
    summary: BodySummary,
    /// the positions (block, statement) of the operations that cannot overflow
    sites: Vec<(usize, usize)>,
}

impl BodyResults {
    fn of(rel: &TypeRel, body: &Body, summaries: &Summaries) -> BodyResults {
        let mut ranges = Ranges::new(rel, body, summaries);
        let states = ranges.solved();
        let (summary, sites) = ranges.results(states);
        BodyResults { reads: ranges.summaries.reads(), summary, sites }
    }
}

/// The *result range summaries* of a program: for functions returning an integer (or `char`, or an optional
/// integer), an interval containing every value (every payload) the function returns. They are the
/// [`Summaries::returns`] of the analysis and hold in every execution in which every call established the
/// preconditions of its callee (see [`summaries_with_results`]); the conditions pass ([`super::conditions`]) reads
/// them at calls.
/// With them come the element results of the program ([`ElementResults`]).
#[derive(Debug, Default)]
pub(crate) struct ResultRanges {
    returns: HashMap<DefId, Interval>,
    element_results: Rc<ElementResults>,
}

impl ResultRanges {
    fn of_summaries(summaries: Summaries) -> ResultRanges {
        ResultRanges { returns: summaries.returns, element_results: summaries.element_results }
    }

    /// The bounds `(lo, hi)` of the values `f` returns (of the payloads, for an optional), if more is known than
    /// its return type.
    pub(crate) fn of(&self, f: DefId) -> Option<(i128, i128)> {
        self.returns.get(&f).map(|r| (r.lo, r.hi))
    }

    /// The position of the view parameter whose element `f` returns, if it returns one ([`ElementResults`]).
    pub(crate) fn element_result(&self, f: DefId) -> Option<usize> {
        self.element_results.get(&f).copied()
    }
}

/// The result range summaries of the program `bodies`.
pub(crate) fn result_ranges(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> ResultRanges {
    ResultRanges::of_summaries(summaries_with_results(rel, bodies).0)
}

/// Turns every integer `Add`, `Sub` and `Mul` of the bodies that is proven not to overflow, and every shift whose
/// amount is proven in range, into [`Rvalue::UncheckedBinary`]. Returns the result range summaries it used (for
/// the division checks, [`super::conditions::elide_checks`]) and the prover with all of its summaries (for
/// the advice on the checks that remain).
pub(crate) fn elide_overflow_checks(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>) -> (ResultRanges, OverflowProver) {
    let (summaries, mut results) = summaries_with_results(rel, bodies);
    for (def, body) in bodies.iter_mut() {
        let sites = match results.remove(def) {
            Some(r) if r.reads.agree_with(&summaries) => r.sites,
            _ => BodyResults::of(rel, body, &summaries).sites,
        };
        for (block, statement) in sites {
            let StatementKind::Assign(dest, rv) = &mut body.blocks[block].statements[statement].kind else { continue };
            match rv {
                Rvalue::Binary(op, a, b) => *rv = Rvalue::UncheckedBinary(*op, a.clone(), b.clone()),
                // `-x` is `0 - x`, which the code generator emits without a check
                Rvalue::Unary(UnOp::Neg, o) => {
                    let Some(ty) = rel.place_ty(&body.locals, dest) else { continue };
                    let zero = Operand::Const(Const::Int { value: 0, ty });
                    *rv = Rvalue::UncheckedBinary(BinOp::Sub, zero, o.clone());
                }
                _ => {}
            }
        }
    }
    let results = ResultRanges { returns: summaries.returns.clone(), element_results: summaries.element_results.clone() };
    (results, OverflowProver { summaries: Rc::new(summaries) })
}

/// The errors of the operations of the bodies that always fail ([`failures`]), in the order of the bodies and of the
/// source, once per operation (the instances of a generic function share it). The functions of the library are left
/// out.
///
/// Each operation reported then assigns its destination to itself, which leaves its value unknown: the analyses after
/// this one go on past the operation as if its check had passed, with an unknown result, instead of deriving a
/// contradiction (`y = x + 3` with `x` always `u32::MAX`) that would make the code after it unreachable and hide its
/// diagnostics (`y / z` with `z` always 0 is the second error). The program is rejected, so the changed bodies are
/// never compiled; the operations not reported (in the library) are left as they are.
///
/// Each body is analysed once, without the summaries of returned values and fields (they cost several rounds over
/// the program, and an error needs no more precision than a body alone gives), and only if one of its operations may
/// fail in some state ([`Ranges::failures`]).
pub(crate) fn report_always_failing(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>) -> Vec<Diag> {
    let program = rel.tcx.program;
    let none = Summaries::default();
    let mut seen = FxHashSet::default();
    let mut errors = Vec::new();
    for def in sorted_defs(bodies) {
        let module = rel.tcx.def_module(def);
        if program.module(module).is_library() {
            continue;
        }
        let failures = Ranges::new(rel, &bodies[&def], &none).failures();
        let body = bodies.get_mut(&def).expect("a body of the program");
        let source = &program.module(module).source;
        let mut found: Vec<Diag> = failures.iter().map(|f| f.error(body, module, source)).collect();
        found.retain(|d| seen.insert((d.module, d.span, d.msg.clone())));
        found.sort_by_key(|d| d.span.lo);
        errors.extend(found);
        for f in &failures {
            f.forget_result(body);
        }
    }
    errors
}

/// The overflow proofs of single bodies with the summaries of a program: for the search of missing preconditions
/// (D242), which runs the analysis again on a body with a precondition assumed. Cheap to clone.
#[derive(Debug, Clone)]
pub(crate) struct OverflowProver {
    summaries: Rc<Summaries>,
}

impl OverflowProver {
    /// The prover with the summaries of the program `bodies`.
    pub(crate) fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> OverflowProver {
        OverflowProver { summaries: Rc::new(summaries_with_results(rel, bodies).0) }
    }

    /// Whether the analysis proves that the operation of the statement `statement` of the block `block` of `body`
    /// cannot overflow (or, for a shift, that its amount is in range).
    pub(crate) fn proves(&self, rel: &TypeRel, body: &Body, block: usize, statement: usize) -> bool {
        BodyResults::of(rel, body, &self.summaries).sites.contains(&(block, statement))
    }
}

/// The summaries of the program.
///
/// *Soundness.* Every round starts from summaries that hold in every execution (none in the first round) and
/// yields summaries that hold, so the iteration may stop at any point, also for recursive functions. For a field:
/// assume the summaries of the previous round. Then every store to the field in a reachable block writes a value
/// in the interval the analysis computes for the stored value, hence in the hull of these intervals over all
/// bodies. A load of the field yields a value written by an earlier store, because the inventory of stores is
/// complete for the fields that get an invariant ([`fields`]: stores to the field, constructions of the struct;
/// everything else copies values that satisfy the invariant already), except for the values listed in [`unstored`]:
/// a struct that an intrinsic builds gets no invariant, and that of a struct in a global contains the 0 its storage
/// starts with. By induction over the steps of an execution
/// every load yields a value in the hull.
///
/// Also returns the results of the last analysis of every body. A body is analysed again in a round only if a
/// summary entry it read changed ([`lookups`]): with the same entries it gives the same results.
fn summaries_with_results(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> (Summaries, HashMap<DefId, BodyResults>) {
    let (unanalysed, unstored) = (Unanalysed::of_program(rel, bodies), Unstored::of_program(rel, bodies));
    let element_results = Rc::new(elements::element_results(rel, bodies));
    let closed = Rc::new(views::closed_functions(rel, bodies));
    let unknown =
        || Summaries { element_results: element_results.clone(), closed: closed.clone(), ..Summaries::default() };
    let mut summaries = unknown();
    let mut results: HashMap<DefId, BodyResults> = HashMap::new();
    for _ in 0..SUMMARY_ROUNDS {
        let mut next = unknown();
        for (def, body) in bodies {
            cancel::checkpoint();
            if results.get(def).is_none_or(|r| !r.reads.agree_with(&summaries)) {
                results.insert(*def, BodyResults::of(rel, body, &summaries));
            }
            let body_summary = &results[def].summary;
            next.returns.extend(body_summary.returned.map(|r| (*def, r)));
            for (field, range) in &body_summary.stores {
                record_store(&mut next.fields, *field, *range);
            }
        }
        next.views = views::joined(results.values().map(|r| &r.summary.passed));
        for (_, range) in next.fields.iter_mut().filter(|(field, _)| unstored.is_zeroed(field.0)) {
            *range = range.hull(Interval::point(0));
        }
        let type_of = |field: Field| declared_int(rel, field).map(Interval::of);
        let says_more = |field: Field, range: &Interval| type_of(field).is_some_and(|all| !all.within(*range));
        let is_complete = |field: Field| unanalysed.is_analysed(field) && !unstored.is_made(field.0);
        next.fields.retain(|field, range| is_complete(*field) && says_more(*field, range));
        if next == summaries {
            break;
        }
        summaries = next;
    }
    (summaries, results)
}

/// Adds a store of a value in `range` to the hull of the values stored to `field`.
fn record_store(stores: &mut HashMap<Field, Interval>, field: Field, range: Interval) {
    stores.entry(field).and_modify(|stored| *stored = stored.hull(range)).or_insert(range);
}

/// The integer types of the language.
const INT_TYPES: [IntTy; 10] = [
    IntTy::U8,
    IntTy::U16,
    IntTy::U32,
    IntTy::U64,
    IntTy::Usize,
    IntTy::I8,
    IntTy::I16,
    IntTy::I32,
    IntTy::I64,
    IntTy::Isize,
];

/// The bounds of an interval and their neighbours.
fn around(i: Interval) -> [i128; 6] {
    [i.lo - 1, i.lo, i.lo + 1, i.hi - 1, i.hi, i.hi + 1]
}

/// The value of a constant operand: an integer literal (negative ones are stored in two's complement), or a read of
/// an immutable global variable with a constant initializer.
fn constant(rel: &TypeRel, o: &Operand) -> Option<i128> {
    match o {
        Operand::Const(c) => elements::int_literal(c),
        Operand::Copy(p) | Operand::Move(p) => rel.static_const(p),
    }
}

/// The widening targets a body suggests: the constants it mentions and their negations (the bound of a remainder
/// of a negative value) and the bounds of the ranges its callees return and of the fields it loads, each with its
/// neighbours (bounds are often one off: `i < 10`).
fn body_landmarks(rel: &TypeRel, body: &Body, summaries: &Lookups) -> BTreeSet<i128> {
    let representable = Interval::of(IntTy::I64).hull(Interval::of(IntTy::U64));
    let mut landmarks = BTreeSet::new();
    for bb in &body.blocks {
        let rvalues = bb.statements.iter().filter_map(|st| match &st.kind {
            StatementKind::Assign(_, rv) => Some(rv),
            _ => None,
        });
        for o in rvalues.flat_map(Rvalue::operands) {
            if let Some(c) = constant(rel, o).filter(|c| Interval::point(*c).within(representable)) {
                landmarks.extend(around(Interval { lo: -c.abs(), hi: c.abs() }));
            }
            let field = o.place().and_then(|p| int_field(rel, body, p));
            if let Some(loaded) = field.and_then(|(field, _)| summaries.field(field)) {
                landmarks.extend(around(loaded));
            }
        }
        if let TerminatorKind::Call { callee: Callee::Fn(f), .. } = &bb.terminator.kind
            && let Some(returned) = summaries.returned(*f)
        {
            landmarks.extend(around(returned));
        }
    }
    landmarks
}

/// An operand of a comparison: a tracked local or a constant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Val {
    Local(Local),
    Const(i128),
}

/// The relation of a comparison fact, between its operands in order (`>` and `>=` are stored with the operands
/// swapped).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rel {
    Lt,
    Le,
    Eq,
    Ne,
}

/// A comparison held by a boolean local: the local is true iff `a rel b`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Cmp {
    rel: Rel,
    a: Val,
    b: Val,
}

impl Cmp {
    /// The comparison `a op b`, if `op` is a comparison operator.
    fn new(op: BinOp, a: Val, b: Val) -> Option<Cmp> {
        let (rel, a, b) = match op {
            BinOp::Lt => (Rel::Lt, a, b),
            BinOp::Le => (Rel::Le, a, b),
            BinOp::Gt => (Rel::Lt, b, a),
            BinOp::Ge => (Rel::Le, b, a),
            BinOp::Eq => (Rel::Eq, a, b),
            BinOp::Ne => (Rel::Ne, a, b),
            _ => return None,
        };
        Some(Cmp { rel, a, b })
    }

    /// The comparison that holds iff this one does not.
    fn negated(self) -> Cmp {
        let Cmp { rel, a, b } = self;
        match rel {
            Rel::Lt => Cmp { rel: Rel::Le, a: b, b: a },
            Rel::Le => Cmp { rel: Rel::Lt, a: b, b: a },
            Rel::Eq => Cmp { rel: Rel::Ne, a, b },
            Rel::Ne => Cmp { rel: Rel::Eq, a, b },
        }
    }

    fn mentions(&self, l: Local) -> bool {
        self.a == Val::Local(l) || self.b == Val::Local(l)
    }
}

/// What a boolean `d = !c` holds, taken from the facts about `c`.
struct Negation {
    /// the comparison `d` holds
    cmp: Option<Cmp>,
    /// the constant value of `d`
    value: Option<bool>,
    /// `(v, intervals)`: whenever `d` holds `v`, the locals are in these intervals
    implied: Vec<(bool, LocalRanges)>,
}

impl Negation {
    /// Records the facts for `d`, which has just been assigned (its old facts are forgotten). Facts about `d`
    /// itself cannot be among them: `c` is another local and `d` is a boolean, which no interval is about.
    fn apply(self, s: &mut State, d: Local) {
        if let Some(cmp) = self.cmp {
            s.cmps.insert(d, cmp);
        }
        if let Some(v) = self.value {
            s.bools.insert(d, v);
        }
        for (v, ranges) in self.implied {
            s.implied.insert((d, v), ranges);
        }
    }
}

/// What is known at a program point.
#[derive(Debug, Clone, Default)]
struct State {
    /// the intervals of the tracked locals known to be smaller than the range of their type (a local without an
    /// entry may hold any value of its type)
    ranges: LocalRanges,
    /// the comparisons held by boolean locals
    cmps: FxHashMap<Local, Cmp>,
    /// `(a, b)`: the tracked locals hold `a <= b` (from branches and copies). Intervals cannot express how two
    /// unknown values relate: these facts prove `b - a` non-negative and turn `a != b` into `a < b`
    orders: Orders,
    /// the boolean locals holding a known constant
    bools: FxHashMap<Local, bool>,
    /// `(c, v) -> intervals`: whenever the boolean local `c` holds `v`, the locals are in these intervals (in
    /// addition to `ranges`; only intervals that say more are stored). Created where a path on which `c` is a
    /// constant joins others: the value of a short-circuit condition (`i < n && f(i)`) is `false` on the path that
    /// skips the right operand, so where it is `true` the facts of the other path hold (`i < n`)
    implied: FxHashMap<(Local, bool), LocalRanges>,
    /// how often the state grew by a join, for the in-states of loop heads (see [`WIDENING_STEPS`])
    growths: u32,
}

impl State {
    /// Whether `a <= b` follows from the order facts (which are transitive).
    fn ordered(&self, a: Local, b: Local) -> bool {
        let (mut seen, mut pending) = (BTreeSet::from([a]), vec![a]);
        while let Some(x) = pending.pop() {
            if x == b {
                return true;
            }
            pending.extend(self.orders.above(x).filter(|y| seen.insert(*y)));
        }
        false
    }

    /// Records `a <= b`, if both are locals.
    fn order(&mut self, a: Val, b: Val) {
        if let (Val::Local(a), Val::Local(b)) = (a, b)
            && a != b
        {
            self.orders.insert((a, b));
        }
    }

    /// Removes the implied intervals that say nothing beyond the intervals that hold anyway.
    fn prune_implied(&mut self) {
        let State { ranges, implied, .. } = self;
        for implied_ranges in implied.values_mut() {
            implied_ranges.retain(|l, r| ranges.get(l).is_none_or(|known| !known.within(*r)));
        }
        implied.retain(|_, implied_ranges| !implied_ranges.is_empty());
    }

    /// The local `d` now holds the value of `source`: it is ordered like it.
    fn copy_orders(&mut self, d: Local, source: Local) {
        let renamed = |l: Local| if l == source { d } else { l };
        let of_source = self.orders.iter().filter(|(a, b)| *a == source || *b == source);
        let copies: Vec<(Local, Local)> = of_source.map(|(a, b)| (renamed(*a), renamed(*b))).collect();
        self.orders.extend(copies);
        self.orders.extend([(d, source), (source, d)]);
    }
}

/// The range analysis of one body.
struct Ranges<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// the summaries, every read recorded
    summaries: Lookups<'r>,
    /// the integer type of every tracked local (see the module documentation)
    tracked: Vec<Option<IntTy>>,
    /// the payload type of every stable optional integer local (`?usize`): its interval holds the payload if the
    /// local holds one (see the module documentation)
    payloads: Vec<Option<IntTy>>,
    /// the stable locals that hold a slice: their interval is that of its length ([`slice_lengths`])
    slices: Vec<bool>,
    /// the locals that change only by assignments to the whole local: the tracked locals and the booleans that may
    /// hold comparison facts
    stable: Vec<bool>,
    /// the element ranges of the body's constant arrays and of the views of them ([`Elements`])
    elements: Elements,
    /// the most elements the slices in the locals of the body can have ([`ViewLengths`])
    view_lengths: ViewLengths,
    /// the bounds of the accumulators found so far ([`accumulators`])
    caps: Caps,
    /// widening targets, see the module documentation
    landmarks: BTreeSet<i128>,
    /// the widening targets that remain after [`WIDENING_STEPS`]: the bounds of the integer types and their
    /// neighbours
    type_landmarks: BTreeSet<i128>,
    loop_heads: Vec<bool>,
}

impl<'r> Ranges<'r> {
    fn new(rel: &'r TypeRel<'r>, body: &'r Body, summaries: &'r Summaries) -> Ranges<'r> {
        let addressed = rel.writable_through_links(body);
        let stable: Vec<bool> =
            body.locals.iter().enumerate().map(|(i, d)| !d.sync && !addressed.contains(&Local(i as u32))).collect();
        let int_of = |i: usize| int_kind(rel.kind(body.locals[i].ty)).filter(|_| stable[i]);
        let tracked = (0..body.locals.len()).map(int_of).collect();
        let payload_of = |i: usize| match rel.kind(body.locals[i].ty) {
            TyKind::Optional(inner) if stable[i] => int_kind(rel.kind(*inner)),
            _ => None,
        };
        let payloads = (0..body.locals.len()).map(payload_of).collect();
        let is_slice = |i: usize| matches!(rel.kind(body.locals[i].ty), TyKind::Slice { .. });
        let slices = (0..body.locals.len()).map(|i| stable[i] && is_slice(i)).collect();
        let type_landmarks: BTreeSet<i128> = INT_TYPES.iter().flat_map(|int| around(Interval::of(*int))).collect();
        let summaries = Lookups::new(summaries);
        let passed = |l: Local, part: ViewPart| summaries.view((body.owner, l, part));
        let elements = Elements::of(rel, body, &|l| passed(l, ViewPart::Elements).map(|r| (r.lo, r.hi)));
        let view_lengths = ViewLengths::of(rel, body, &|l| u64::try_from(passed(l, ViewPart::Length)?.hi).ok());
        let mut landmarks = body_landmarks(rel, body, &summaries);
        landmarks.extend(&type_landmarks);
        let loop_heads = loop_heads(body);
        let caps = Caps::default();
        Ranges {
            rel,
            body,
            summaries,
            tracked,
            payloads,
            slices,
            stable,
            elements,
            view_lengths,
            caps,
            landmarks,
            type_landmarks,
            loop_heads,
        }
    }

    // ---- values ----

    fn int_of(&self, ty: TyId) -> Option<IntTy> {
        int_kind(self.rel.kind(ty))
    }

    /// The type of a tracked local (the locals with intervals and the operands of comparison facts are tracked), or
    /// the payload type of an optional local with an interval, or that of the length of a slice ([`slice_lengths`]).
    fn int(&self, l: Local) -> IntTy {
        let length = self.slices[l.0 as usize].then_some(IntTy::Usize);
        self.tracked[l.0 as usize].or(self.payloads[l.0 as usize]).or(length).expect("a local with an interval")
    }

    /// The optional local with a payload interval whose payload the place is (`(o as some)`), with the payload type.
    fn payload_of(&self, p: &Place) -> Option<(Local, IntTy)> {
        (p.global.is_none() && p.projection == [Projection::Payload]).then_some(())?;
        Some((p.local, self.payloads[p.local.0 as usize]?))
    }

    /// The interval of the payload `rv` assigns to an optional local with a payload interval: that of `some(x)`, of
    /// the copy of another such local, and for `none` the point 0 (there is no payload: any interval holds).
    fn payload_rvalue(&self, s: &State, rv: &Rvalue) -> Option<Interval> {
        match rv {
            Rvalue::Some(o) => Some(self.operand(s, o)?.1),
            Rvalue::Use(Operand::Const(Const::None { .. })) => Some(Interval::point(0)),
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
                let q = p.whole_local().filter(|q| self.payloads[q.0 as usize].is_some())?;
                Some(self.local(s, q, self.int(q)))
            }
            _ => None,
        }
    }

    /// The tracked local a place is, with its type.
    fn tracked_local(&self, p: &Place) -> Option<(Local, IntTy)> {
        let l = p.whole_local()?;
        Some((l, self.tracked[l.0 as usize]?))
    }

    /// Whether the interval [`Self::operand`] gives an operand depends on the state: it is a tracked local or the
    /// payload of an optional local with an interval.
    fn reads_state(&self, o: &Operand) -> bool {
        o.place().is_some_and(|p| self.tracked_local(p).or(self.payload_of(p)).is_some())
    }

    /// The interval of a tracked local of type `int`.
    fn local(&self, s: &State, l: Local, int: IntTy) -> Interval {
        s.ranges.get(&l).copied().unwrap_or(Interval::of(int))
    }

    /// The type and interval of an integer operand (`None` for operands of other types).
    fn operand(&self, s: &State, o: &Operand) -> Option<(IntTy, Interval)> {
        let int = match o {
            Operand::Const(Const::Int { ty, .. }) => self.int_of(*ty)?,
            Operand::Const(Const::Char(_)) => IntTy::U8,
            Operand::Const(_) => return None,
            Operand::Copy(p) | Operand::Move(p) => self.int_of(self.rel.place_ty(&self.body.locals, p)?)?,
        };
        if let Some((l, _)) = o.place().and_then(|p| self.tracked_local(p).or(self.payload_of(p))) {
            return Some((int, self.local(s, l, int)));
        }
        let field = o.place().and_then(|p| int_field(self.rel, self.body, p));
        if let Some(loaded) = field.and_then(|(field, _)| self.summaries.field(field)) {
            return Some((int, loaded));
        }
        let all = Interval::of(int);
        let element = o.place().and_then(|p| self.elements.of_read(p));
        if let Some(element) = element.and_then(|(lo, hi)| Interval::new(lo, hi)?.meet(all)) {
            return Some((int, element));
        }
        // nothing is assumed about a constant outside the range of its type
        let known = constant(self.rel, o).map(Interval::point).filter(|v| v.within(all));
        Some((int, known.unwrap_or(all)))
    }

    /// The interval of the operand of a cast to an integer type: an integer, or a boolean (`false` is 0, `true` 1).
    fn cast_source(&self, s: &State, o: &Operand) -> Option<Interval> {
        if let Some((_, range)) = self.operand(s, o) {
            return Some(range);
        }
        let ty = match o {
            Operand::Const(Const::Bool(_)) => return Interval::new(0, 1),
            Operand::Const(_) => return None,
            Operand::Copy(p) | Operand::Move(p) => self.rel.place_ty(&self.body.locals, p)?,
        };
        matches!(self.rel.kind(ty), TyKind::Bool).then_some(Interval { lo: 0, hi: 1 })
    }

    /// The mathematical result of the integer operation `a op b` on operands of one type (a shift amount may have
    /// another), with that type. A saturating addition or subtraction (`+|`, `-|`) yields that of the exact one
    /// clamped to the range of the type: it never overflows.
    fn arith(&self, s: &State, op: BinOp, a: &Operand, b: &Operand) -> Option<(IntTy, Interval)> {
        let ((int, x), (int_b, y)) = (self.operand(s, a)?, self.operand(s, b)?);
        (int == int_b || op == BinOp::Shr).then_some(())?;
        let exact = match op {
            BinOp::AddSat => BinOp::Add,
            BinOp::SubSat => BinOp::Sub,
            op => op,
        };
        let mut result = x.arith(exact, y)?;
        let local = |o: &Operand| o.place().and_then(|p| self.tracked_local(p)).map(|(l, _)| l);
        if let (BinOp::Sub, Some(a), Some(b)) = (exact, local(a), local(b))
            && s.ordered(b, a)
        {
            result.lo = result.lo.max(0);
        }
        if exact != op {
            let all = Interval::of(int);
            result = Interval { lo: result.lo.clamp(all.lo, all.hi), hi: result.hi.clamp(all.lo, all.hi) };
        }
        Some((int, result))
    }

    /// The interval of the value `rv` evaluates to, if more is known than the range of its type.
    fn rvalue(&self, s: &State, rv: &Rvalue) -> Option<Interval> {
        match rv {
            Rvalue::Use(o) => Some(self.operand(s, o)?.1),
            // a cast does not panic: a value outside the target type wraps (or saturates)
            Rvalue::Cast(o, to) => {
                let target = Interval::of(self.int_of(*to)?);
                self.cast_source(s, o).filter(|r| r.within(target))
            }
            // the negation of a signed integer is checked; that of an unsigned one wraps
            Rvalue::Unary(UnOp::Neg, o) => {
                let (int, range) = self.operand(s, o)?;
                int.is_signed().then_some(Interval { lo: -range.hi, hi: -range.lo })
            }
            Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b) => Some(self.arith(s, *op, a, b)?.1),
            Rvalue::Len(p) => self.length(s, p),
            _ => None,
        }
    }

    /// Whether the statement is an integer `Add`, `Sub` or `Mul`, or the negation of a signed integer, that cannot
    /// overflow: for all operand values in their intervals the mathematical result is in the range of the type the
    /// operation is computed in; or an integer shift that cannot panic: its amount is in `0..bits` of the shifted
    /// type for all values in its interval (a shift wraps, only an out-of-range amount panics).
    fn cannot_overflow(&self, s: &State, st: &StatementKind) -> bool {
        let StatementKind::Assign(dest, rv) = st else { return false };
        let dest_int = self.rel.place_ty(&self.body.locals, dest).and_then(|t| self.int_of(t));
        match rv {
            Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
                self.arith(s, *op, a, b).is_some_and(|(int, r)| dest_int == Some(int) && r.within(Interval::of(int)))
            }
            Rvalue::Binary(BinOp::Shl | BinOp::Shr, a, b) => match (self.operand(s, a), self.operand(s, b)) {
                (Some((int, _)), Some((_, amount))) => amount.within(Interval { lo: 0, hi: int.bits() as i128 - 1 }),
                _ => false,
            },
            Rvalue::Unary(UnOp::Neg, o) => self.operand(s, o).is_some_and(|(int, r)| {
                let negated = Interval { lo: -r.hi, hi: -r.lo };
                int.is_signed() && dest_int == Some(int) && negated.within(Interval::of(int))
            }),
            _ => false,
        }
    }

    // ---- transfer ----

    /// Ends what is known about the value of `l`.
    fn forget(s: &mut State, l: Local) {
        s.ranges.remove(&l);
        s.cmps.retain(|c, cmp| *c != l && !cmp.mentions(l));
        s.orders.retain(|(a, b)| *a != l && *b != l);
        s.bools.remove(&l);
        s.implied.retain(|(c, _), _| *c != l);
        for ranges in s.implied.values_mut() {
            ranges.remove(&l);
        }
    }

    /// Records that the tracked local `l` of type `int` holds a value in `range` (the interval is stored only if it
    /// says more than the type). Facts about its value are unaffected: used as is for refinements, after
    /// [`Self::forget`] for assignments.
    fn narrow(ranges: &mut impl Intervals, l: Local, int: IntTy, range: Interval) {
        ranges.set(l, (!Interval::of(int).within(range)).then_some(range));
    }

    /// The tracked local `l` is assigned a value in `range` (any value of its type if `None`), which is in the
    /// range of its type (the operation panicked otherwise).
    fn assign(s: &mut State, l: Local, int: IntTy, range: Option<Interval>) {
        Self::forget(s, l);
        Self::narrow(&mut s.ranges, l, int, in_type(range, int));
    }

    /// The operand of a comparison fact.
    fn val(&self, s: &State, o: &Operand) -> Option<(IntTy, Val)> {
        let (int, range) = self.operand(s, o)?;
        match o.place().and_then(|p| self.tracked_local(p)) {
            Some((l, _)) => Some((int, Val::Local(l))),
            None if range.lo == range.hi => Some((int, Val::Const(range.lo))),
            None => None,
        }
    }

    /// The comparison fact of `c = a op b`: for comparisons of integers of one type, held by a stable boolean.
    fn comparison(&self, s: &State, c: Local, op: BinOp, a: &Operand, b: &Operand) -> Option<Cmp> {
        let ((int, x), (int_b, y)) = (self.val(s, a)?, self.val(s, b)?);
        (int == int_b && self.stable[c.0 as usize]).then_some(())?;
        Cmp::new(op, x, y)
    }

    /// What the stable boolean `d = !c` holds (computed before `d` is assigned): the negation of the comparison of `c`,
    /// the other constant, and the intervals `c` implies with the other value, so that the edges of
    /// `if !(x < 100 && y < 100) { return }` refine like those of `if x >= 100 || y >= 100 { return }`.
    fn negation(&self, s: &State, d: Local, rv: &Rvalue) -> Option<Negation> {
        let Rvalue::Unary(UnOp::Not, o) = rv else { return None };
        let c = o.place().and_then(Place::whole_local).filter(|c| *c != d && self.stable[c.0 as usize])?;
        self.stable[d.0 as usize].then_some(())?;
        let cmp = s.cmps.get(&c).map(|cmp| cmp.negated());
        let value = s.bools.get(&c).map(|v| !v);
        let implied = [false, true].into_iter().filter_map(|v| Some((!v, s.implied.get(&(c, v))?.clone()))).collect();
        Some(Negation { cmp, value, implied })
    }

    /// The order between the tracked local `d` and a tracked operand `x` of `d = x + y` or `d = x - y` with `y`
    /// not negative: `(x, d)` (`x <= d`) for the sum, `(d, x)` for the difference. The result is exact (a checked
    /// operation panics instead of wrapping, an unchecked one is proven not to overflow), so `used + 1` is at least
    /// `used`. (Computed before the assignment; none if `x` is `d`.)
    fn offset_order(&self, s: &State, d: Local, rv: &Rvalue) -> Option<(Local, Local)> {
        let (Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) | Rvalue::UncheckedBinary(op @ (BinOp::Add | BinOp::Sub), a, b)) = rv
        else {
            return None;
        };
        self.tracked[d.0 as usize]?;
        let local = |o: &Operand| o.place().and_then(|p| self.tracked_local(p)).map(|(l, _)| l).filter(|l| *l != d);
        let not_negative = |o: &Operand| self.operand(s, o).is_some_and(|(_, r)| r.lo >= 0);
        match op {
            BinOp::Add if not_negative(b) => local(a).map(|x| (x, d)),
            BinOp::Add if not_negative(a) => local(b).map(|x| (x, d)),
            BinOp::Sub if not_negative(b) => local(a).map(|x| (d, x)),
            _ => None,
        }
    }

    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                let Some(d) = dest.whole_local() else {
                    // a write into an optional local (its payload) changes its payload
                    if dest.global.is_none() && self.payloads[dest.local.0 as usize].is_some() {
                        Self::forget(s, dest.local);
                    }
                    return;
                };
                if let Some(int) = self.payloads[d.0 as usize] {
                    let range = self.payload_rvalue(s, rv);
                    return Self::assign(s, d, int, range);
                }
                // computed from the values before the assignment (`i = i + 1`)
                let of_slice = self.slices[d.0 as usize];
                let range = if of_slice { self.length_of_slice(s, rv) } else { self.rvalue(s, rv) };
                let cmp = match rv {
                    Rvalue::Binary(op, a, b) => self.comparison(s, d, *op, a, b).filter(|c| !c.mentions(d)),
                    _ => None,
                };
                let negation = self.negation(s, d, rv);
                let offset = self.offset_order(s, d, rv);
                match self.tracked[d.0 as usize] {
                    Some(int) => Self::assign(s, d, int, range),
                    None if of_slice => Self::assign(s, d, IntTy::Usize, range),
                    None => Self::forget(s, d),
                }
                // the length of a slice, and a copy of the slice, are copies of the length
                if let Rvalue::Len(p) | Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) = rv
                    && let Some(slice) = self.slice_local(p).filter(|slice| *slice != d)
                    && (of_slice || self.tracked[d.0 as usize].is_some())
                {
                    s.copy_orders(d, slice);
                }
                if let Some(cmp) = cmp {
                    s.cmps.insert(d, cmp);
                }
                if let Some(negation) = negation {
                    negation.apply(s, d);
                }
                if let Some((a, b)) = offset {
                    s.order(Val::Local(a), Val::Local(b));
                }
                if let Rvalue::Use(o) = rv
                    && let Some((source, _)) = o.place().and_then(|p| self.tracked_local(p))
                    && self.tracked[d.0 as usize].is_some()
                    && source != d
                {
                    s.copy_orders(d, source);
                }
                if let Rvalue::Use(Operand::Const(Const::Bool(v))) = rv
                    && self.stable[d.0 as usize]
                {
                    s.bools.insert(d, *v);
                }
            }
            // a dead local keeps its value until its storage is live again (as in the bounds analysis)
            StatementKind::StorageLive(l) => Self::forget(s, *l),
            // an optional local without a payload
            StatementKind::SetNone(p) if p.global.is_none() && self.payloads[p.local.0 as usize].is_some() => {
                match p.whole_local() {
                    Some(l) => Self::assign(s, l, self.int(l), Some(Interval::point(0))),
                    None => Self::forget(s, p.local),
                }
            }
            // the test of a memory predicate stores its result
            StatementKind::Rt(RtOp { test: Some(p), .. }) => Self::forget(s, p.local),
            // no other statement changes a stable local
            _ => {}
        }
    }

    /// The interval of the values a call of `callee` with the arguments `args` returns, if more is known than its
    /// return type `int`: its result range summary, met with the element range of the argument it returns an element of;
    /// for the operations that count the bits of a value of that type, `0..=bits`.
    fn returned(&self, callee: &Callee, args: &[Operand], int: IntTy) -> Option<Interval> {
        if counts_bits(callee) {
            return Interval::new(0, int.bits().into());
        }
        let Callee::Fn(f) = callee else { return None };
        let summary = self.summaries.returned(*f);
        let element = self.summaries.element_result(*f).and_then(|k| self.elements.of_argument(args.get(k)?));
        match element.and_then(|(lo, hi)| Interval::new(lo, hi)) {
            Some(element) => Some(summary.map_or(element, |r| r.meet(element).unwrap_or(r))),
            None => summary,
        }
    }

    /// The call ending block `b`, if any, assigns its destination.
    fn terminator(&self, s: &mut State, b: usize) {
        let TerminatorKind::Call { callee, args, destination, .. } = &self.body.blocks[b].terminator.kind else { return };
        let Some(d) = destination.whole_local() else { return };
        if let Some(int) = self.payloads[d.0 as usize] {
            return Self::assign(s, d, int, self.returned(callee, args, int));
        }
        let Some(int) = self.tracked[d.0 as usize] else { return Self::forget(s, d) };
        let Some(known) = known_result(self.rel, callee) else { return Self::assign(s, d, int, self.returned(callee, args, int)) };
        // (from the arguments before the assignment, which may be to one of them: `n = n.max(1)`)
        let arguments: Vec<Option<(Interval, Option<Local>)>> = args.iter().map(|a| self.argument(s, b, a)).collect();
        let arg = |i: usize| arguments.get(i).copied().flatten();
        let range = known_range(known, &arg, int);
        let range = self.returned(callee, args, int).map_or(Some(range), |r| r.meet(range));
        Self::assign(s, d, int, range);
        let others = |i: usize| arg(i).and_then(|(_, l)| l).filter(|l| *l != d);
        match known {
            KnownResult::Max => [others(0), others(1)].into_iter().flatten().for_each(|l| s.order(Val::Local(l), Val::Local(d))),
            KnownResult::Min => [others(0), others(1)].into_iter().flatten().for_each(|l| s.order(Val::Local(d), Val::Local(l))),
            KnownResult::Clamp | KnownResult::SaturatingPow => {}
        }
    }

    /// The interval of the value an argument of the call ending block `b` passes, with the tracked local holding it:
    /// the operand, or for a link `&x` to a tracked local `x` taken in the block (the receiver of a method), `x`. A
    /// tracked local changes only by assignments to it, so `*link` is `x` unless the block assigns `x` after the
    /// link is taken.
    fn argument(&self, s: &State, b: usize, a: &Operand) -> Option<(Interval, Option<Local>)> {
        let Some(link) = a.place().and_then(Place::whole_local).filter(|l| matches!(self.rel.kind(self.body.locals[l.0 as usize].ty), TyKind::Link { .. })) else {
            let (_, range) = self.operand(s, a)?;
            return Some((range, a.place().and_then(|p| self.tracked_local(p)).map(|(l, _)| l)));
        };
        let statements = &self.body.blocks[b].statements;
        let assigns = |st: &StatementKind, l: Local| match st {
            StatementKind::Assign(p, _) => p.local == l && p.global.is_none(),
            StatementKind::StorageLive(x) | StatementKind::StorageDead(x) => *x == l,
            _ => false,
        };
        let at = statements.iter().rposition(|st| assigns(&st.kind, link))?;
        let StatementKind::Assign(_, Rvalue::Link { place, .. }) = &statements[at].kind else { return None };
        let (x, int) = self.tracked_local(place)?;
        statements[at + 1..].iter().all(|st| !assigns(&st.kind, x)).then_some(())?;
        Some((self.local(s, x, int), Some(x)))
    }

    /// The interval of a comparison operand, given the intervals of the tracked locals.
    fn interval(&self, ranges: &impl Intervals, v: Val) -> Interval {
        match v {
            Val::Const(c) => Interval::point(c),
            Val::Local(l) => ranges.interval_of(l).unwrap_or(Interval::of(self.int(l))),
        }
    }

    /// Restricts `v` to `lo..=hi` in `ranges`; `false` if no value remains.
    fn restrict(&self, ranges: &mut impl Intervals, v: Val, lo: i128, hi: i128) -> bool {
        let Some(range) = Interval::new(lo, hi).and_then(|r| r.meet(self.interval(ranges, v))) else { return false };
        if let Val::Local(l) = v {
            Self::narrow(ranges, l, self.int(l), range);
        }
        true
    }

    /// Refines the intervals `ranges` of the state `s` by the comparison: both operands are restricted. Returns the
    /// comparison as it was applied (`a != b` of ordered locals is `a < b`), `None` if it cannot hold.
    fn refine(&self, s: &State, ranges: &mut impl Intervals, cmp: Cmp) -> Option<Cmp> {
        // `a != b` is `a < b` where `a <= b` holds
        let cmp = match (cmp.rel, cmp.a, cmp.b) {
            (Rel::Ne, Val::Local(a), Val::Local(b)) if s.ordered(a, b) => Cmp { rel: Rel::Lt, ..cmp },
            (Rel::Ne, Val::Local(a), Val::Local(b)) if s.ordered(b, a) => Cmp { rel: Rel::Lt, a: cmp.b, b: cmp.a },
            _ => cmp,
        };
        let Cmp { rel, a, b } = cmp;
        let (x, y) = (self.interval(ranges, a), self.interval(ranges, b));
        let feasible = match rel {
            Rel::Lt => self.restrict(ranges, a, x.lo, y.hi - 1) && self.restrict(ranges, b, x.lo + 1, y.hi),
            Rel::Le => self.restrict(ranges, a, x.lo, y.hi) && self.restrict(ranges, b, x.lo, y.hi),
            Rel::Eq => {
                let (lo, hi) = (x.lo.max(y.lo), x.hi.min(y.hi));
                self.restrict(ranges, a, lo, hi) && self.restrict(ranges, b, lo, hi)
            }
            Rel::Ne => self.exclude(ranges, a, y) && self.exclude(ranges, b, x),
        };
        (feasible && self.narrow_lengths(s, ranges, a) && self.narrow_lengths(s, ranges, b)).then_some(cmp)
    }

    /// Restricts `v` to the values different from the single value of `other` (if it is one and a bound of `v`).
    fn exclude(&self, ranges: &mut impl Intervals, v: Val, other: Interval) -> bool {
        let range = self.interval(ranges, v);
        if other.lo != other.hi {
            return true;
        }
        let lo = if range.lo == other.lo { range.lo + 1 } else { range.lo };
        let hi = if range.hi == other.lo { range.hi - 1 } else { range.hi };
        self.restrict(ranges, v, lo, hi)
    }

    /// The state on an edge of a branch on the boolean `c`, taken when `c` holds `taken`: refined by the comparison
    /// `c` holds (with its order facts) and by the intervals its value implies. `None` if the edge cannot be taken.
    fn branch(&self, mut s: State, c: Local, taken: bool) -> Option<State> {
        let (ranges, cmp) = self.branch_ranges(&s, c, taken)?;
        for (l, range) in ranges.into_changes() {
            s.ranges.set(l, range);
        }
        if let Some(Cmp { rel, a, b }) = cmp {
            if matches!(rel, Rel::Lt | Rel::Le | Rel::Eq) {
                s.order(a, b);
            }
            if rel == Rel::Eq {
                s.order(b, a);
            }
        }
        Some(s)
    }

    /// The intervals on an edge of a branch on the boolean `c` ([`Self::branch`]), with the comparison it applied;
    /// `None` if the edge cannot be taken. (Only the intervals it changes are recorded, on top of the state's.)
    fn branch_ranges<'s>(&self, s: &'s State, c: Local, taken: bool) -> Option<(Refined<'s>, Option<Cmp>)> {
        if s.bools.get(&c) == Some(&!taken) {
            return None;
        }
        let mut ranges = Refined::new(&s.ranges);
        let cmp = match s.cmps.get(&c) {
            Some(cmp) => Some(self.refine(s, &mut ranges, if taken { *cmp } else { cmp.negated() })?),
            None => None,
        };
        let mut implied = s.implied.get(&(c, taken)).into_iter().flat_map(|i| i.iter());
        let feasible = implied.all(|(l, r)| self.restrict(&mut ranges, Val::Local(l), r.lo, r.hi));
        feasible.then_some((ranges, cmp))
    }

    /// The states leaving block `b` (entered with `s`): refined on the edges of a branch.
    fn edges(&self, b: usize, s: &State) -> Edges<State> {
        let mut s = s.clone();
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(&mut s, &st.kind);
        }
        self.terminator(&mut s, b);
        let branch = match &bb.terminator.kind {
            TerminatorKind::If { cond, then, else_ } => {
                cond.place().and_then(Place::whole_local).map(|c| (c, *then, *else_))
            }
            _ => None,
        };
        match branch {
            Some((c, then, else_)) => vec![(then, self.branch(s.clone(), c, true)), (else_, self.branch(s, c, false))],
            None => on_all_edges(&bb.terminator.kind, Some(s)),
        }
    }

    // ---- join ----

    /// The landmark a bound that moved to `bound` jumps to: the next one in the direction of the move, at most the
    /// bound of the type (`limit`).
    fn widened(&self, bound: i128, limit: i128, exhausted: bool) -> i128 {
        let landmarks = if exhausted { &self.type_landmarks } else { &self.landmarks };
        let next = match bound <= limit {
            true => landmarks.range(bound..=limit).next(),
            false => landmarks.range(limit..=bound).next_back(),
        };
        next.copied().unwrap_or(limit)
    }

    /// The hulls of the intervals of `acc` with those of `new`: the locals whose interval changes,
    /// with their type and the new interval (to be stored with [`Self::narrow`]). `head`: the block, if it is a loop head,
    /// where growing bounds are widened, at most to those of an accumulator ([`accumulators`]).
    fn joined_ranges(&self, acc: &State, new: &State, head: Option<usize>) -> Vec<(Local, IntTy, Interval)> {
        let widen = head.is_some();
        let exhausted = acc.growths >= WIDENING_STEPS;
        // both maps list their locals in increasing order: one walk over `new` finds the interval of each local
        let mut in_new = new.ranges.iter().peekable();
        acc.ranges
            .iter()
            .filter_map(|(l, old)| {
                while in_new.next_if(|(n, _)| *n < l).is_some() {}
                let other = in_new.next_if(|(n, _)| *n == l).map(|(_, r)| *r);
                // (the hull is the old interval where the other one lies within it: the common case, decided before
                // the type of the local is looked up)
                if other.is_some_and(|r| r.within(*old)) {
                    return None;
                }
                let int = self.int(l);
                let all = Interval::of(int);
                let mut joined = old.hull(other.unwrap_or(all));
                if joined == *old {
                    return None;
                }
                if widen && joined.lo < old.lo {
                    joined.lo = self.widened(joined.lo, all.lo, exhausted);
                }
                if widen && joined.hi > old.hi {
                    joined.hi = self.widened(joined.hi, all.hi, exhausted);
                }
                if let Some(cap) = head.and_then(|b| self.caps.at(b, l)) {
                    joined = joined.meet(cap).map_or(*old, |capped| capped.hull(*old));
                    if joined == *old {
                        return None;
                    }
                }
                Some((l, int, joined))
            })
            .collect()
    }

    /// The intervals that hold after the join of two states whenever a boolean has a value: for every boolean
    /// that is a constant in one of the states (or has implied intervals already), the hull of what holds on the
    /// edges of a branch on it in each state. Nothing needs to hold in a state where it never has the value. Where
    /// both states have the value, only the intervals [`State::prune_implied`] may keep are computed.
    /// (`joined`: the intervals the join changes, [`Self::joined_ranges`].)
    fn joined_implied<'s>(
        &self,
        acc: &'s State,
        new: &'s State,
        joined: &[(Local, IntTy, Interval)],
    ) -> FxHashMap<(Local, bool), LocalRanges> {
        let conditions = |s: &'s State| s.implied.keys().copied().chain(s.bools.iter().map(|(c, v)| (*c, !*v)));
        let mut conditions: Vec<(Local, bool)> = conditions(acc).chain(conditions(new)).collect();
        if conditions.is_empty() {
            return FxHashMap::default();
        }
        conditions.sort_unstable();
        conditions.dedup();
        let when = |s, (c, v): (Local, bool)| self.branch_ranges(s, c, v).map(|(ranges, _)| ranges);
        // Of a local that neither refinement changes and that both states bound, the hull is that of the intervals of
        // the states, which the join stores as the local's interval: [`State::prune_implied`] drops it, unless the join
        // forgets the interval because the hull holds every value of the type.
        let unbounded: Vec<(Local, Interval)> = joined
            .iter()
            .filter(|(l, int, hull)| new.ranges.contains_key(l) && Interval::of(*int).within(*hull))
            .map(|(l, _, hull)| (*l, *hull))
            .collect();
        let implied = conditions.into_iter().filter_map(|condition| {
            let ranges = match (when(acc, condition), when(new, condition)) {
                (Some(a), Some(n)) => {
                    let mut changed: Vec<Local> = a.changed().chain(n.changed()).collect();
                    changed.sort_unstable();
                    changed.dedup();
                    let refined = changed.iter().filter_map(|l| Some((*l, a.interval_of(*l)?.hull(n.interval_of(*l)?))));
                    let kept = unbounded.iter().filter(|(l, _)| changed.binary_search(l).is_err()).copied();
                    let mut ranges = LocalRanges::default();
                    for (l, range) in refined.chain(kept) {
                        ranges.insert(l, range);
                    }
                    ranges
                }
                (Some(r), None) | (None, Some(r)) => r.to_ranges(),
                (None, None) => return None,
            };
            Some((condition, ranges))
        });
        implied.collect()
    }

    /// Merges `new` into the in-state `acc` of block `b`; returns whether `acc` changed. Implied intervals do not
    /// live across loop heads (they are not widened).
    fn join(&self, b: usize, acc: &mut State, new: &State) -> bool {
        let head = self.loop_heads[b];
        let joined = self.joined_ranges(acc, new, head.then_some(b));
        let implied = if head { FxHashMap::default() } else { self.joined_implied(acc, new, &joined) };
        let mut changed = !joined.is_empty();
        for (l, int, range) in joined {
            Self::narrow(&mut acc.ranges, l, int, range);
        }
        let old_implied = std::mem::replace(&mut acc.implied, implied);
        acc.prune_implied();
        changed |= acc.implied != old_implied;
        let facts = (acc.cmps.len(), acc.orders.len(), acc.bools.len());
        acc.cmps.retain(|c, cmp| new.cmps.get(c) == Some(cmp));
        acc.orders.retain(|order| new.orders.contains(order));
        acc.bools.retain(|c, v| new.bools.get(c) == Some(v));
        changed |= facts != (acc.cmps.len(), acc.orders.len(), acc.bools.len());
        acc.growths += u32::from(changed);
        changed
    }

    // ---- results ----

    /// The in-state of every reachable block.
    fn solve(&self) -> Vec<Option<State>> {
        let join = |b: usize, acc: &mut State, new: &State| self.join(b, acc, new);
        let transfer = |b: usize, s: &State| self.edges(b, s);
        forward_at(self.body, State::default(), &join, &transfer)
    }

    /// The stores of a statement to integer fields (in the state before it): an assignment to the field, and the
    /// construction of a struct from its parts.
    fn stores(&self, s: &State, st: &StatementKind, stores: &mut HashMap<Field, Interval>) {
        let StatementKind::Assign(dest, rv) = st else { return };
        if let Some((field, int)) = int_field(self.rel, self.body, dest) {
            record_store(stores, field, in_type(self.rvalue(s, rv), int));
        }
        if let Rvalue::Aggregate(AggregateKind::Struct(def), parts) = rv {
            for (index, part) in parts.iter().enumerate() {
                let field = (*def, index as u32);
                if let Some(int) = declared_int(self.rel, field) {
                    record_store(stores, field, in_type(self.operand(s, part).map(|(_, range)| range), int));
                }
            }
        }
    }

    /// What the body contributes to the summaries — the values it returns (if it returns an integer in a tracked
    /// return place) and the values it stores to fields, in its reachable blocks — and the positions (block,
    /// statement) of the operations that cannot overflow. `states`: the in-states of the blocks.
    fn results(&self, states: Vec<Option<State>>) -> (BodySummary, Vec<(usize, usize)>) {
        let mut summary = BodySummary { passed: self.passed_views(), ..BodySummary::default() };
        let mut sites = Vec::new();
        let returns = self.tracked[RETURN_PLACE.0 as usize].or(self.payloads[RETURN_PLACE.0 as usize]);
        for (b, s) in states.into_iter().enumerate() {
            let (Some(mut s), bb) = (s, &self.body.blocks[b]) else { continue };
            for (i, st) in bb.statements.iter().enumerate() {
                if self.cannot_overflow(&s, &st.kind) || self.caps.steps.contains(&(b, i)) {
                    sites.push((b, i));
                }
                self.stores(&s, &st.kind, &mut summary.stores);
                self.statement(&mut s, &st.kind);
            }
            match (&bb.terminator.kind, returns) {
                (TerminatorKind::Call { callee, args, destination, .. }, _) => {
                    if let Some((field, int)) = int_field(self.rel, self.body, destination) {
                        record_store(&mut summary.stores, field, in_type(self.returned(callee, args, int), int));
                    }
                }
                (TerminatorKind::Return, Some(int)) => {
                    let range = self.local(&s, RETURN_PLACE, int);
                    summary.returned = Some(summary.returned.map_or(range, |r| r.hull(range)));
                }
                _ => {}
            }
        }
        summary.returned = summary.returned.filter(|r| returns.is_some_and(|int| !Interval::of(int).within(*r)));
        (summary, sites)
    }
}

/// The interval of the value a compiler-known function returns, from those of its arguments (`arg`; see
/// [`KnownResult`]), which have the type `int` of the result (an argument without an interval may be any value of
/// it: `this.score.min(20)` is at most 20).
fn known_range(known: KnownResult, arg: &dyn Fn(usize) -> Option<(Interval, Option<Local>)>, int: IntTy) -> Interval {
    let all = Interval::of(int);
    let range = |i: usize| arg(i).map_or(all, |(r, _)| r);
    match known {
        KnownResult::Max => Interval { lo: range(0).lo.max(range(1).lo), hi: range(0).hi.max(range(1).hi) },
        KnownResult::Min => Interval { lo: range(0).lo.min(range(1).lo), hi: range(0).hi.min(range(1).hi) },
        KnownResult::Clamp => range(1).hull(range(2)),
        KnownResult::SaturatingPow if range(0).lo >= 1 => Interval { lo: 1, hi: all.hi },
        KnownResult::SaturatingPow => all,
    }
}

/// The integer type whose values a type has, for the analysis: an integer type, or `char`, whose values are the
/// bytes (`u8`; `c <= 'Z'` bounds `c as u8 + 32`). No arithmetic is defined on `char`: only its comparisons, casts and
/// copies use the intervals.
fn int_kind(kind: &TyKind) -> Option<IntTy> {
    match kind {
        TyKind::Int(int) => Some(*int),
        TyKind::Char => Some(IntTy::U8),
        _ => None,
    }
}

/// The interval of a value of type `int` whose mathematical interval is `range` (unknown if `None`): a checked
/// operation yields a value of its type or panics.
fn in_type(range: Option<Interval>, int: IntTy) -> Interval {
    let all = Interval::of(int);
    range.and_then(|r| r.meet(all)).unwrap_or(all)
}
