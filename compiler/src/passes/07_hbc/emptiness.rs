//! Emptiness checks (`E`): a growable array of linear elements must be empty when it is destroyed (book:
//! `hbc/runtime-checks.md`, "E — emptiness").
//!
//! A *must* analysis per body over the growable arrays at *tracked* places — places without a dereference, rooted in
//! a local that is not shared-mutable and whose address is never taken (no link or raw address to any part of it is
//! created in the body, so it changes only by the statements of the body itself) — with the facts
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
//! A check on `P` is proven if `Empty(P)` holds, refuted (a compile error: it fails whenever it is executed) if
//! `NonEmpty(P)` holds, and residual otherwise. This proves the canonical pattern of spawning contexts into an
//! array and joining them all, `while some(p) = ps.pop() { p->join() }` or `for p in ps { p->join() }` (whose
//! consumed array forgets its elements until its length is 0), right before the array's destruction.
//!
//! *Soundness.* A fact about `P` is generated only by the statements above and killed by every statement that may
//! change the array: an assignment to, a move out of or the destruction of any place of `P`'s local, and every
//! call taking such a place (`pop` keeps `Empty(P)`: popping an empty array leaves it empty). Untracked arrays may
//! change through links, other threads or callees and never get facts. The join is set intersection, so a fact
//! holds at a check only if it holds on every path to it.

use std::collections::{HashMap, HashSet};

use super::dataflow::{Edges, Visit, calls_before, forward};
use super::types::TypeRel;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, InstrId, Local, Operand, Place, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::successors;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

/// An emptiness check: its source span, the checked array and the block it is in.
struct CheckSite {
    span: Span,
    buffer: Place,
    block: usize,
}

/// The error for the refuted emptiness check at `site`: at the destruction (the closing brace of the scope when it
/// ends there), with the declaration of the array and the `push`es that may have added the remaining element.
fn refuted(module: ModuleId, body: &Body, site: &CheckSite, msg: String) -> Diag {
    let decl = body.local(site.buffer.local);
    let scope_end = site.span.contains(decl.span);
    let span = if scope_end { site.span.last_byte() } else { site.span };
    let mut d = Diag::error(module, span, msg);
    if let Some(name) = decl.name.as_deref().filter(|_| site.buffer.projection.is_empty()) {
        d = d.local_label(decl.span, format!("`{name}` is declared here"));
        let pushes = calls_before(body, site.block, |t| match t {
            TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, .. }, args, .. }
                if args.first().and_then(Operand::place) == Some(&site.buffer) =>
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
    d.note("the elements are linear and cannot be destroyed implicitly")
        .hint("consume the elements first, e.g. `while some(x) = a.pop() { .. }`")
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

/// Whether the fact depends on the value of local `l` (as a holder of a result or as the root of an array).
fn mentions(f: &Fact, l: Local) -> bool {
    match f {
        Fact::Empty(p) | Fact::NonEmpty(p) => p.local == l,
        Fact::PopOf(o, p) => *o == l || p.local == l,
        Fact::IsSomeOf(c, o) => *c == l || *o == l,
        Fact::LenOf(n, p) | Fact::LengthTest(n, p, _) => *n == l || p.local == l,
    }
}

/// The local `n` that the comparison `a op b` compares with 0, and whether it holds iff `n` is not 0 (`0 < n`,
/// `n > 0`, `n != 0`) or iff it is 0 (`n == 0`).
fn zero_test(op: BinOp, a: &Operand, b: &Operand) -> Option<(Local, bool)> {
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
        if p.global.is_some() || p.has_deref() {
            Some("the array is reached through a dereference or is a global; its length is tracked at run time only")
        } else if self.body.local(p.local).smu {
            Some("the array is shared-mutable; other threads may change it")
        } else if self.addressed.contains(&p.local) {
            Some("a link to the variable holding the array is created; the array may change through it")
        } else if !self.is_buffer(p) {
            Some("the place is not a growable array")
        } else {
            None
        }
    }

    fn is_buffer(&self, p: &Place) -> bool {
        self.rel.place_ty(&self.body.locals, p).is_some_and(|t| matches!(self.rel.kind(t), TyKind::Buffer(_)))
    }

    fn tracked(&self, p: &Place) -> bool {
        self.untracked(p).is_none()
    }

    /// Kills the facts about everything rooted in the local of `p`.
    fn write(s: &mut State, p: &Place) {
        if p.global.is_none() {
            s.retain(|f| !mentions(f, p.local));
        }
    }

    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                // a test of a length, read before its operand (often moved) is killed
                let length_test = match (rv, dest.whole_local()) {
                    (Rvalue::Binary(op, a, b), Some(c)) => zero_test(*op, a, b).and_then(|(n, nonzero)| {
                        let array = s.iter().find_map(|f| match f {
                            Fact::LenOf(m, p) if *m == n => Some(p.clone()),
                            _ => None,
                        });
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
            StatementKind::Rt(_) | StatementKind::ReleaseLocks { .. } | StatementKind::Nop => {}
        }
    }

    fn terminator(&self, s: &mut State, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        let buffer = args.first().and_then(Operand::place);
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
            _ => args.iter().filter_map(Operand::place).for_each(|p| Self::write(s, p)),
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
        successors(&bb.terminator.kind).into_iter().map(|x| (x, Some(s.clone()))).collect()
    }

    /// The verdict of the emptiness check of the array at `p` in state `s`, with the message if it is refuted.
    fn verdict(&self, s: &State, p: &Place) -> Verdict {
        if s.contains(&Fact::Empty(p.clone())) {
            return Verdict::Proven;
        }
        if s.contains(&Fact::NonEmpty(p.clone())) {
            let desc = self.rel.tcx.place_desc(&self.body.locals, p);
            return Verdict::Refuted(format!(
                "`{desc}` holds linear elements and is destroyed while it still holds an element"
            ));
        }
        let detail = self.untracked(p).unwrap_or(
            "the array may still hold elements here: it is not known to have been emptied (`pop` returning `none`) \
             on every path",
        );
        Verdict::Residual(vec![Reason::new(ReasonKind::RemainingElements, detail)])
    }

    /// The verdicts of the emptiness checks of the body, with their sites.
    fn run(&self) -> Vec<(InstrId, Verdict, CheckSite)> {
        let join = |acc: &mut State, new: &State| {
            let before = acc.len();
            acc.retain(|f| new.contains(f));
            acc.len() != before
        };
        let transfer = |b: usize, s: &State| self.edges(b, s);
        let ins = forward(self.body, State::new(), &join, &transfer);
        let mut out = Vec::new();
        for (b, s) in ins.into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            for st in &self.body.blocks[b].statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let RtOpKind::CheckEmpty { buffer } = &op.kind
                {
                    let site = CheckSite { span: st.origin.span, buffer: buffer.clone(), block: b };
                    out.push((op.id, self.verdict(&s, buffer), site));
                }
                self.statement(&mut s, &st.kind);
            }
        }
        out
    }
}

/// Classifies the emptiness checks of all bodies; refuted checks are compile errors unless they are `infeasible`
/// (see `feasibility`).
pub(crate) fn classify(
    rel: &TypeRel,
    program: &Program,
    bodies: &HashMap<DefId, Body>,
    infeasible: &HashSet<InstrId>,
) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let mut verdicts = HashMap::new();
    let mut diags = Vec::new();
    for (d, body) in bodies {
        for (id, v, site) in Emptiness::new(rel, body).run() {
            let v = match v {
                Verdict::Refuted(_) if infeasible.contains(&id) => Verdict::Residual(vec![Reason::new(
                    ReasonKind::RemainingElements,
                    "the array holds an element here, but this point is only reached if a call that cannot fail fails",
                )]),
                v => v,
            };
            if let Verdict::Refuted(msg) = &v {
                diags.push(refuted(def_module(program, *d), body, &site, msg.clone()));
            }
            verdicts.insert(id, v);
        }
    }
    diags.sort_by_key(|d| (d.module, d.span.lo));
    (verdicts, diags)
}
