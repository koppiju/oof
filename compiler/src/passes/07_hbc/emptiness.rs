//! Emptiness obligations (D100): a growable array of linear elements must be empty when it is destroyed (book:
//! `ownership/lifecycle.md`, "Arrays of linear elements"). The obligation is static: an array not proven empty at its
//! destruction is a compile error, in every mode; there is no run-time check.
//!
//! A *must* analysis per body over the growable arrays at *tracked* places — places without a dereference, rooted in
//! a local that is not shared-mutable — with the facts
//!
//! - `Empty(P)`: the array at `P` is empty (after `P = new [T]`, or on the `false` edge of a branch on the result of
//!   `pop(P)`),
//! - `NonEmpty(P)`: the array at `P` holds an element (after `push(P, x)`),
//! - `PopOf(o, P)`: the optional local `o` holds the result of `pop(P)`,
//! - `IsSomeOf(c, o)`: the boolean local `c` holds `is_some(o)`,
//! - `LenOf(n, P)`: the local `n` holds the length of the array at `P`,
//! - `LengthTest(c, P, b)`: the boolean local `c` holds whether the array at `P` is not empty (`b`: `c` is `0 < n`,
//!   `n > 0` or `n != 0` with `LenOf(n, P)`) or is empty (`n == 0`); a branch on `c` tells on each edge.
//!
//! An obligation on `P` is met if `Empty(P)` holds and the destruction it stands before keeps the array empty: the
//! destructors of a destruction run before anything is freed, and one of them (of another variable of the scope, say)
//! may add elements through a link to an addressed `P` ([`Emptiness::filled_by`]). Otherwise it is an error (which
//! says so if `NonEmpty(P)` holds: the array definitely still holds an element). Obligations in blocks reached only
//! if a call that cannot fail fails
//! (`feasibility`) are met. This proves the canonical pattern of spawning contexts into an array and joining them
//! all, `while some(p) = ps.pop() { p->join() }` or `for p in ps { p->join() }` (whose
//! consumed array forgets its elements until its length is 0), right before the array's destruction.
//!
//! The precondition of a parameter (`self: self.len == 0`) holds at the start of the body: every call has proven or checked
//! it.
//!
//! A test of the length can also be an `assume` (`assume a.len == 0`, D104): it branches on its condition like an
//! `if`, so its `true` edge carries the fact.
//!
//! *Soundness.* A fact about `P` is generated only by the statements above and killed by every statement that may
//! change the array: an assignment to, a move out of or the destruction of any place of `P`'s local, and every
//! call taking such a place (`pop` keeps `Empty(P)`: popping an empty array leaves it empty). If a link or raw address
//! to (a part of) the local is created in the body (it is *addressed*), the array may also change through that link:
//! then its facts are killed by every call (except printing and lengths; `push` and `pop` kill them unless their array
//! is a tracked place itself, since the array they change may be reached through a link), every statement that
//! writes through a dereference and every destruction (which may run a destructor). These are all the ways the body
//! or a callee can change an array through a link: a link is used by dereferencing it in the body, by giving it (or
//! what it reaches) to a call, or by a destructor. Other threads
//! cannot change it while a fact holds: a context that uses the local by link holds a view of it, which conflicts
//! with the read of the length that established the fact. Untracked arrays (shared-mutable, or behind a dereference)
//! may change through other threads or links at any time and never get facts. The join is set intersection, so a
//! fact holds at an obligation only if it holds on every path to it.

use std::collections::HashSet;

use super::dataflow::{Edges, Visit, calls_before, forward, on_all_edges};
use super::feasibility::feasible_blocks;
use super::summaries::{destroyed_places, destroyed_values};
use super::types::{Crossing, TypeRel};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::array_at_instantiation;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path};

/// An emptiness obligation: its source span (the destruction), the array and the block it is in.
struct Obligation {
    span: Span,
    buffer: Place,
    block: usize,
}

/// Why an obligation is not met.
enum Unmet {
    /// the array definitely holds an element
    Holds,
    /// the array is empty until the destruction, whose destructors may add elements: this one, if it is known
    Refilled(Option<DefId>),
    /// the array is not known to be empty, for the given reason
    Unknown(&'static str),
}

/// The error for the unmet obligation `ob`: at the destruction (the closing brace of the scope when it ends there),
/// with the declaration of the array and the `push`es that may have added the remaining elements.
fn unmet_error(program: &Program, rel: &TypeRel, body: &Body, ob: &Obligation, why: Unmet) -> Diag {
    let module = def_module(program, body.owner);
    let desc = rel.tcx.place_desc(&body.locals, &ob.buffer);
    let decl = body.local(ob.buffer.local);
    let scope_end = ob.span.contains(decl.span);
    let span = if scope_end { ob.span.last_byte() } else { ob.span };
    let msg = match why {
        Unmet::Holds => format!("`{desc}` holds linear elements and is destroyed while it still holds an element"),
        Unmet::Refilled(_) | Unmet::Unknown(_) => {
            format!("`{desc}` holds linear elements and may not be empty when it is destroyed")
        }
    };
    let mut d = Diag::error(module, span, msg);
    if let Some(name) = decl.name.as_deref().filter(|_| ob.buffer.projection.is_empty()) {
        d = d.local_label(decl.span, format!("`{name}` is declared here"));
        let pushes = calls_before(body, ob.block, |t| match t {
            TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, .. }, args, .. }
                if args.first().and_then(Operand::place) == Some(&ob.buffer) =>
            {
                Visit::Found
            }
            _ => Visit::Continue,
        });
        for p in pushes {
            d = d.local_label(p, format!("an element is added to `{name}` here"));
        }
        if scope_end {
            d = d.local_label(span, format!("`{name}` is destroyed here, at the end of its scope"));
        }
    }
    let linear = "the elements are linear and cannot be destroyed implicitly, so the array must be empty when it is destroyed";
    match why {
        Unmet::Holds => {}
        Unmet::Unknown(reason) => d = d.note(format!("the compiler cannot prove it empty here: {reason}")),
        Unmet::Refilled(destructor) => {
            if let Some(f) = destructor {
                let (def, name) = (program.def(f), item_path(program, f));
                d = d.label(def.module, def.span, format!("`{name}` runs before `{desc}` is destroyed and may add elements to it"));
            }
            return d
                .note(
                    "the array is empty before, but all destructors of a destruction run before anything is freed, and \
                     this one may add elements through a link",
                )
                .note(linear)
                .hint("destroy the value with this destructor first (`discard x`), then empty the array");
        }
    }
    d = d.note(linear).hint(format!(
        "consume the elements: `{desc}->drain((x) => ..)` calls a function for each of them and ends the array, as does \
         the loop `for x in {desc} {{ .. }}`"
    ));
    match why {
        Unmet::Unknown(_) => d.hint(format!(
            "or, if no element is left, end the array with `{desc}->free()`, which checks that when the program runs"
        )),
        _ => d,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Fact {
    Empty(Place),
    NonEmpty(Place),
    PopOf(Local, Place),
    IsSomeOf(Local, Local),
    /// the local holds the length of the array at the place
    LenOf(Local, Place),
    /// the boolean local holds whether the array at the place is not empty (`true`) or is empty (`false`)
    LengthTest(Local, Place, bool),
}

type State = HashSet<Fact>;

/// Whether the fact depends on the value of local `l` (as a holder of a result, the root of an array or an index).
fn mentions(f: &Fact, l: Local) -> bool {
    match f {
        Fact::Empty(p) | Fact::NonEmpty(p) => p.uses_local(l),
        Fact::PopOf(o, p) => *o == l || p.uses_local(l),
        Fact::IsSomeOf(c, o) => *c == l || *o == l,
        Fact::LenOf(n, p) | Fact::LengthTest(n, p, _) => *n == l || p.uses_local(l),
    }
}

/// The local `n` that the comparison `a op b` compares with 0, and whether it holds iff `n` is not 0 (`0 < n`,
/// `n > 0`, `n != 0`) or iff it is 0 (`n == 0`).
pub(crate) fn zero_test(op: BinOp, a: &Operand, b: &Operand) -> Option<(Local, bool)> {
    let zero = |o: &Operand| matches!(o, Operand::Const(Const::Int { value: 0, .. }));
    let local = |o: &Operand| o.place().and_then(Place::whole_local);
    match op {
        BinOp::Lt if zero(a) => Some((local(b)?, true)),
        BinOp::Gt if zero(b) => Some((local(a)?, true)),
        BinOp::Ne | BinOp::Eq if zero(b) => Some((local(a)?, op == BinOp::Ne)),
        BinOp::Ne | BinOp::Eq if zero(a) => Some((local(b)?, op == BinOp::Ne)),
        _ => None,
    }
}

/// The position of the parameter that the precondition `c` says is an empty array (`p.len == 0`), if it says that.
fn empty_parameter(c: &CondExpr) -> Option<usize> {
    let CondExpr::Cmp(CmpOp::Eq, a, b) = c else { return None };
    let length = match (a, b) {
        (length, Term::Int { value: 0, .. }) | (Term::Int { value: 0, .. }, length) => length,
        _ => return None,
    };
    match length {
        Term::Place { base, path, .. } if matches!(path.as_slice(), [TermStep::Len]) => base.arg(),
        _ => None,
    }
}

/// The emptiness analysis of one body.
struct Emptiness<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// locals some part of which is linked or addressed in the body
    addressed: HashSet<Local>,
}

impl<'r> Emptiness<'r> {
    fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Emptiness<'r> {
        let mut addressed = HashSet::new();
        for st in body.blocks.iter().flat_map(|bb| bb.statements.iter()) {
            if let StatementKind::Assign(
                _,
                Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } | Rvalue::RawAddr { place, .. },
            ) = &st.kind
                && place.global.is_none()
            {
                addressed.insert(place.local);
            }
        }
        Emptiness { rel, body, addressed }
    }

    /// Why the array at `p` gets no facts, if it does not.
    fn untracked(&self, p: &Place) -> Option<&'static str> {
        if p.global.is_some() || self.behind_link(p) {
            Some("the array is reached through a dereference or is a global; its length is tracked at run time only")
        } else if self.body.local(p.local).sync {
            Some("the array is `sync` storage; other threads may change it")
        } else if !self.is_buffer(p) {
            Some("the place is not a growable array")
        } else {
            None
        }
    }

    /// Whether the place leaves its local by more than the elements of growable arrays stored in it (which only
    /// the local reaches, unless it is addressed): a dereference, or an element of a slice.
    fn behind_link(&self, p: &Place) -> bool {
        let crossings = self.rel.crossings(&self.body.locals, p);
        p.has_explicit_deref() || crossings.iter().any(|(_, c)| !matches!(c, Crossing::Buffer(_)))
    }

    fn is_buffer(&self, p: &Place) -> bool {
        self.rel.place_ty(&self.body.locals, p).is_some_and(|t| matches!(self.rel.kind(t), TyKind::Buffer(_)))
    }

    fn tracked(&self, p: &Place) -> bool {
        self.untracked(p).is_none()
    }

    /// Kills the facts about the arrays of addressed locals (before an operation that may change them through a link).
    fn through_links(&self, s: &mut State) {
        s.retain(|f| !self.addressed.iter().any(|l| mentions(f, *l)));
    }

    /// Whether the statement may write through a link: an assignment through a dereference or to an element of a
    /// slice, or a destruction (which may run a destructor), except the end of locals that only hold links (D124).
    fn writes_through_links(&self, st: &StatementKind) -> bool {
        let only_links = |p: &Place| {
            p.whole_local().is_some_and(|l| self.rel.tcx.destroys_only_links(self.body.local(l).ty))
        };
        match st {
            StatementKind::Assign(dest, _) | StatementKind::SetNone(dest) => self.behind_link(dest),
            StatementKind::DestroyGroup { places, .. } => !places.iter().all(only_links),
            StatementKind::Drop(_) => true,
            _ => false,
        }
    }

    /// Kills the facts about everything rooted in the local of `p`.
    fn write(s: &mut State, p: &Place) {
        if p.global.is_none() {
            s.retain(|f| !mentions(f, p.local));
        }
    }

    fn statement(&self, s: &mut State, st: &StatementKind) {
        if self.writes_through_links(st) {
            self.through_links(s);
        }
        match st {
            StatementKind::Assign(dest, rv) => {
                // a test of a length, read before its operand (often moved) is killed
                let length_test = match (rv, dest.whole_local()) {
                    (Rvalue::Binary(op, a, b), Some(c)) => zero_test(*op, a, b).and_then(|(n, nonzero)| {
                        // (the least of several, as the facts are not ordered)
                        let array = s.iter().filter_map(|f| match f {
                            Fact::LenOf(m, p) if *m == n => Some(p),
                            _ => None,
                        }).min().cloned();
                        array.map(|p| Fact::LengthTest(c, p, nonzero))
                    }),
                    _ => None,
                };
                for o in rv.operands() {
                    if let Operand::Move(p) = o {
                        Self::write(s, p);
                    }
                }
                Self::write(s, dest);
                match rv {
                    Rvalue::NewBuffer if self.tracked(dest) => {
                        s.insert(Fact::Empty(dest.clone()));
                    }
                    Rvalue::IsSome(o) => {
                        if let (Some(c), Some(o)) = (dest.whole_local(), o.whole_local()) {
                            s.insert(Fact::IsSomeOf(c, o));
                        }
                    }
                    Rvalue::Len(p) if self.tracked(p) => {
                        if let Some(n) = dest.whole_local() {
                            s.insert(Fact::LenOf(n, p.clone()));
                        }
                    }
                    _ => {}
                }
                s.extend(length_test);
            }
            StatementKind::SetNone(p) | StatementKind::Drop(p) => Self::write(s, p),
            StatementKind::DestroyGroup { places, .. } => places.iter().for_each(|p| Self::write(s, p)),
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => s.retain(|f| !mentions(f, *l)),
            StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. }
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
        }
    }

    fn terminator(&self, s: &mut State, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        let buffer = args.first().and_then(Operand::place);
        // `push` and `pop` on an array reached through a link may change any addressed array
        if matches!(callee, Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. })
            && buffer.is_none_or(|b| !self.tracked(b))
        {
            self.through_links(s);
        }
        match (callee, buffer) {
            (Callee::Intrinsic { kind: Intrinsic::Println | Intrinsic::Print | Intrinsic::Len, .. }, _) => {}
            (Callee::Intrinsic { kind: Intrinsic::Push, .. }, Some(b)) => {
                args.iter().filter_map(Operand::place).for_each(|p| Self::write(s, p));
                if self.tracked(b) {
                    s.insert(Fact::NonEmpty(b.clone()));
                }
            }
            (Callee::Intrinsic { kind: Intrinsic::Pop, .. }, Some(b)) => {
                let empty = s.contains(&Fact::Empty(b.clone()));
                Self::write(s, b);
                if empty {
                    s.insert(Fact::Empty(b.clone()));
                }
            }
            _ => {
                self.through_links(s);
                args.iter().filter_map(Operand::place).for_each(|p| Self::write(s, p));
            }
        }
        Self::write(s, destination);
        if let (Callee::Intrinsic { kind: Intrinsic::Pop, .. }, Some(b), Some(o)) =
            (callee, buffer, destination.whole_local())
            && self.tracked(b)
        {
            s.insert(Fact::PopOf(o, b.clone()));
        }
    }

    /// The array that is empty on the `false` edge of a branch on `c`: `c` holds `is_some(o)` and `o` the result of
    /// `pop` on it.
    fn emptied_by(s: &State, c: Local) -> Vec<Place> {
        let tested: Vec<Local> = s
            .iter()
            .filter_map(|f| match f {
                Fact::IsSomeOf(x, o) if *x == c => Some(*o),
                _ => None,
            })
            .collect();
        s.iter()
            .filter_map(|f| match f {
                Fact::PopOf(o, p) if tested.contains(o) => Some(p.clone()),
                _ => None,
            })
            .collect()
    }

    /// The arrays whose length the boolean local `c` tests: with whether `c` holds iff the array is not empty.
    fn length_tested_by(s: &State, c: Local) -> Vec<(Place, bool)> {
        let tests = s.iter().filter_map(|f| match f {
            Fact::LengthTest(x, p, nonzero) if *x == c => Some((p.clone(), *nonzero)),
            _ => None,
        });
        tests.collect()
    }

    /// `s` with the fact that the array at `p` is empty (`true`) or holds an element.
    fn with_emptiness(mut s: State, p: Place, empty: bool) -> State {
        s.remove(&Fact::NonEmpty(p.clone()));
        s.remove(&Fact::Empty(p.clone()));
        s.insert(if empty { Fact::Empty(p) } else { Fact::NonEmpty(p) });
        s
    }

    fn edges(&self, b: usize, s: &State) -> Edges<State> {
        let mut s = s.clone();
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(&mut s, &st.kind);
        }
        self.terminator(&mut s, &bb.terminator.kind);
        if let TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } = &bb.terminator.kind
            && let Some(c) = c.whole_local()
        {
            let (mut yes, mut no) = (s.clone(), s.clone());
            for p in Self::emptied_by(&s, c) {
                no = Self::with_emptiness(no, p, true);
            }
            for (p, nonzero) in Self::length_tested_by(&s, c) {
                yes = Self::with_emptiness(yes, p.clone(), !nonzero);
                no = Self::with_emptiness(no, p, nonzero);
            }
            return vec![(*then, Some(yes)), (*else_, Some(no))];
        }
        on_all_edges(&bb.terminator.kind, Some(s))
    }

    /// Why the obligation on the array at `p` is not met in state `s`; `None` if it is.
    fn unmet(&self, s: &State, p: &Place) -> Option<Unmet> {
        if s.contains(&Fact::Empty(p.clone())) {
            return None;
        }
        if s.contains(&Fact::NonEmpty(p.clone())) {
            return Some(Unmet::Holds);
        }
        let addressed = "a link to the variable holding the array is created, so the array may change through it: \
                         its length is only known from a test (or `assume`) to the next call or write through a link";
        let unknown = "it is not known to have been emptied (by a consuming `for` loop, or by `pop` returning `none`) on \
                       every path";
        Some(Unmet::Unknown(self.untracked(p).unwrap_or(match self.addressed.contains(&p.local) {
            true => addressed,
            false => unknown,
        })))
    }

    /// Whether the destruction that the obligation on the array at `p`, statement `k` of block `b`, stands before may
    /// add elements to the array: it runs a destructor that may change the length of an array of its type, and links
    /// to the array exist. Returns the destructor (`None`: one that is not known).
    fn filled_by(&self, (b, k): (usize, usize), p: &Place) -> Option<Option<DefId>> {
        if !self.addressed.contains(&p.local) {
            return None;
        }
        let statements = &self.body.blocks[b].statements[k..];
        // (only moves of overwritten values into temporaries stand between the two)
        let destruction = statements.iter().find(|st| destroyed_places(&st.kind).is_some())?;
        for q in destroyed_values(&destruction.kind) {
            let Some(ty) = self.rel.place_ty(&self.body.locals, q) else { return Some(None) };
            let fills = |d: &DefId| !self.rel.call_keeps_length(*d, false, &self.body.locals, p);
            if let Some(d) = self.rel.destructors(ty).into_iter().find(fills) {
                return Some(Some(d));
            }
        }
        None
    }

    /// The facts at the start of the body: a parameter with the precondition `p.len == 0` is empty, which every call has
    /// proven or checked.
    fn entry(&self) -> State {
        let Some(sig) = self.rel.tcx.typed.fns.get(&self.body.owner) else { return State::new() };
        let conditions = sig.params.iter().filter_map(|p| p.cond.as_ref()).flat_map(|c| c.expr.conjuncts());
        let arrays = conditions.filter_map(empty_parameter).map(|i| Place::local(Local(i as u32 + 1)));
        arrays.filter(|p| self.tracked(p)).map(Fact::Empty).collect()
    }

    /// The unmet obligations of the body (in the blocks marked `feasible`), with why they are not met.
    fn run(&self, feasible: &[bool]) -> Vec<(Obligation, Unmet)> {
        let join = |acc: &mut State, new: &State| {
            let before = acc.len();
            acc.retain(|f| new.contains(f));
            acc.len() != before
        };
        let transfer = |b: usize, s: &State| self.edges(b, s);
        let ins = forward(self.body, self.entry(), &join, &transfer);
        let mut out = Vec::new();
        for (b, s) in ins.into_iter().enumerate() {
            let Some(mut s) = s.filter(|_| feasible[b]) else { continue };
            for (k, st) in self.body.blocks[b].statements.iter().enumerate() {
                if let StatementKind::EmptyObligation(buffer) = &st.kind
                    && let Some(why) =
                        self.unmet(&s, buffer).or_else(|| self.filled_by((b, k), buffer).map(Unmet::Refilled))
                {
                    out.push((Obligation { span: st.origin.span, buffer: buffer.clone(), block: b }, why));
                }
                self.statement(&mut s, &st.kind);
            }
        }
        out
    }
}

/// The errors of the unmet emptiness obligations of all bodies (`failure_free`: the functions that cannot fail, see
/// `feasibility`).
pub(crate) fn check(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    failure_free: &FxHashSet<DefId>,
) -> Vec<Diag> {
    let mut diags = Vec::new();
    for body in bodies.values() {
        let feasible = feasible_blocks(body, failure_free);
        for (ob, why) in Emptiness::new(rel, body).run(&feasible) {
            let d = unmet_error(program, rel, body, &ob, why);
            let array = rel.tcx.place_ty_id(&body.locals, &ob.buffer);
            diags.push(match array {
                Some(array) => array_at_instantiation(rel.tcx, body.owner, array, d),
                None => d,
            });
        }
    }
    diags.sort_by_key(|d| (d.module, d.span.lo));
    diags
}

/// Removes the emptiness obligations from `bodies` once they are checked: they generate no code.
pub(crate) fn remove_obligations(bodies: &mut FxHashMap<DefId, Body>) {
    for bb in bodies.values_mut().flat_map(|b| b.blocks.iter_mut()) {
        bb.statements.retain(|st| !matches!(st.kind, StatementKind::EmptyObligation(_)));
    }
}
