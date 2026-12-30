//! How futures move through a body (D149), for the analyses that attach facts to the future of a context start:
//! the views the context holds (`access::views`, `concurrency`) and the links it was given (`lifetime::link_flow`).
//! They follow the future from the start of its context to the join that ends it.
//!
//! The facts are kept per *future holder*: a local whose type holds futures — a future, an optional future, an
//! array or a growable array of them (nested) — and nothing else that could hold links, and whose futures only
//! statements that name it can move. So no mutable link, mutable slice or raw address is taken of it anywhere in the
//! body, and no shared one either in a program that may write through shared links (`shared_writes`): through a link
//! the futures of a local change places without a step (`swap(&mut f, &mut g)`, `replace`, a `pop` or a store through
//! the link, also in a callee), and `f->join()` then ends another context than the one whose future was stored in `f`.
//!
//! **Unknown is the default.** A future that is in no holder is out of sight, and the facts of its context are *lost*:
//! they hold for the rest of the body, as if it was never joined. Every use of a holder or of a part of it (`a[0]`)
//! loses its facts, except for these ([`Step`]):
//!
//! - moving a holder into another one as a whole carries them along (`q := p`, `a := [p, q]`, `a.push(p)`); moving a
//!   part out into a holder (`x := move a[i]`, `a.pop()`, `a[0].pop()`, an optional's payload) copies them, and the
//!   holder it leaves keeps them as well;
//! - `Future::join` / `Future::cancel` of a whole holder, or a call that passes it to a parameter its callee joins
//!   ([`joins_argument`]), ends them: the context has finished when the call returns (what such a callee does
//!   with the value of the join is a matter of its summaries, for the analysis that follows the value);
//! - the end of the storage of a holder that no link is taken of ends them too. Futures are linear, so a holder whose
//!   storage ends holds none (a growable array of futures is proven empty before it is destroyed, D100), and every
//!   future that left it did so by one of the uses above, which carried the facts along or lost them;
//! - what only looks at a holder moves nothing: its length, whether an optional is `some`, the memory predicates, room
//!   for more elements, the operations of the instrumentation and the obligations.
//!
//! The matches over statements, rvalues, terminators and intrinsics name every case, so that a new one has to be
//! judged here.
//!
//! *Soundness.* The facts of every context the body starts are lost, or its future lies in a holder whose facts
//! include them, or the context has finished. The start establishes this (its future arrives in a whole holder, or its
//! facts are lost at once), and every statement and call keeps it: a holder changes only by those that name it, since
//! there is no link to write through, and one that names it loses its facts, or is an exception above. A step ends
//! facts only when the one future the holder contains has been joined, or when it can no longer contain one. Facts that
//! are lost are kept for good by the analyses. A future that arrives from elsewhere (a parameter, the result of a call,
//! a local that is no holder) brings no facts: those of its context, if the body started it, were lost where it went
//! out of sight.

use super::concurrency::joins_argument;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashSet;

/// What a statement or call does with the facts of the futures in a holder.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// the futures (`keep`: some of them) in the holder `from` move into the holder `to`
    Move { from: Local, to: Local, keep: bool },
    /// the holder no longer holds the futures: their contexts have finished, or its storage has ended
    End(Local),
    /// the futures in the holder may go where the analysis does not follow them
    Lost(Local),
}

/// The future holders of a body and the steps of its statements and calls.
pub(crate) struct Futures<'r> {
    rel: &'r TypeRel<'r>,
    /// the types of the locals
    types: Vec<TyId>,
    holders: Vec<bool>,
    /// whether any local is a holder: most bodies have none, and then no statement or call has a step
    any: bool,
    /// holders a shared link is created to
    linked: FxHashSet<Local>,
}

impl<'r> Futures<'r> {
    pub(crate) fn new(rel: &'r TypeRel<'r>, body: &Body) -> Futures<'r> {
        let mut holders: Vec<bool> = (0..body.locals.len())
            .map(|l| {
                let ty = body.locals[l].ty;
                l != RETURN_PLACE.0 as usize && holds_futures(rel, ty) && !rel.carries_links(ty)
            })
            .collect();
        let mut linked = FxHashSet::default();
        if holders.contains(&true) {
            for (l, writable) in linked_locals(body) {
                match writable || rel.shared_links_write_globals() {
                    true => holders[l.0 as usize] = false,
                    false => _ = linked.insert(l),
                }
            }
        }
        let any = holders.contains(&true);
        let types = body.locals.iter().map(|l| l.ty).collect();
        Futures { rel, types, holders, any, linked }
    }

    fn ty(&self, l: Local) -> TyId {
        self.types[l.0 as usize]
    }

    /// Whether the body has a future holder.
    pub(crate) fn any(&self) -> bool {
        self.any
    }

    /// Whether the local is a future holder.
    pub(crate) fn holder(&self, l: Local) -> bool {
        self.holders[l.0 as usize]
    }

    /// Whether `p` is a destination of type `u0`, which keeps nothing.
    fn forgets(&self, p: &Place) -> bool {
        p.whole_local().is_some_and(|l| matches!(self.rel.kind(self.ty(l)), TyKind::Unit))
    }

    /// The holder that `p` names as a whole.
    fn whole_holder(&self, p: &Place) -> Option<Local> {
        p.whole_local().filter(|l| self.holder(*l))
    }

    /// The holder that an operand names, itself or a part of it, and whether the operand moves it as a whole.
    fn named(&self, o: &Operand) -> Option<(Local, bool)> {
        let (p, moved) = match o {
            Operand::Move(p) => (p, true),
            Operand::Copy(p) => (p, false),
            Operand::Const(_) => return None,
        };
        let whole = moved && p.projection.is_empty();
        (p.global.is_none() && self.holder(p.local)).then_some((p.local, whole))
    }

    /// The futures of the holders that the operands name go out of sight.
    fn lost<'a>(&self, operands: impl IntoIterator<Item = &'a Operand>) -> Vec<Step> {
        operands.into_iter().filter_map(|o| self.named(o)).map(|(from, _)| Step::Lost(from)).collect()
    }

    /// The step of the futures that the operand names into `to`, if they go to a holder.
    fn stored(&self, o: &Operand, to: Option<Local>) -> Option<Step> {
        let (from, whole) = self.named(o)?;
        Some(to.map_or(Step::Lost(from), |to| Step::Move { from, to, keep: !whole }))
    }

    /// The steps of a statement.
    pub(crate) fn statement(&self, st: &StatementKind) -> Vec<Step> {
        if !self.any {
            return Vec::new();
        }
        match st {
            StatementKind::Assign(dest, rv) => self.assignment(dest, rv),
            StatementKind::StorageDead(l) if self.holder(*l) => {
                vec![if self.linked.contains(l) { Step::Lost(*l) } else { Step::End(*l) }]
            }
            StatementKind::StorageDead(_) | StatementKind::StorageLive(_) => Vec::new(),
            StatementKind::Nop | StatementKind::OverwriteEnd(_) => Vec::new(),
            // no future is destroyed or forgotten (they are linear): these places hold none any more
            StatementKind::SetNone(_) | StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => Vec::new(),
            // the instrumentation and the obligations only look at values
            StatementKind::Rt(_) | StatementKind::EmptyObligation(_) | StatementKind::CondObligation(_) => Vec::new(),
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => Vec::new(),
        }
    }

    /// The steps of `dest = rv`.
    fn assignment(&self, dest: &Place, rv: &Rvalue) -> Vec<Step> {
        match rv {
            // the operands are stored into `dest` as they are, as elements or as a payload
            Rvalue::Use(_) | Rvalue::Aggregate(..) | Rvalue::Some(_) => {
                let to = self.whole_holder(dest);
                rv.operands().into_iter().filter_map(|o| self.stored(o, to)).collect()
            }
            Rvalue::Len(_) | Rvalue::IsSome(_) | Rvalue::Discriminant(_) => Vec::new(),
            Rvalue::NewBuffer | Rvalue::SizeOf(_) => Vec::new(),
            // `linked_locals` accounts for the place
            Rvalue::Link { .. } | Rvalue::RawAddr { .. } | Rvalue::SliceOf { .. } => self.lost(rv.operands()),
            Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::UncheckedBinary(..)
            | Rvalue::Overflows(..)
            | Rvalue::Cast(..)
            | Rvalue::Repeat(..)
            | Rvalue::New(_)
            | Rvalue::Failure(..) => self.lost(rv.operands()),
        }
    }

    /// The steps of a terminator (the start of a context itself is up to the analyses: its facts are new, and lost at
    /// once unless its future arrives in a whole holder).
    pub(crate) fn terminator(&self, t: &TerminatorKind) -> Vec<Step> {
        if !self.any {
            return Vec::new();
        }
        match t {
            TerminatorKind::Call { callee, args, destination, .. } => self.call(callee, args, destination),
            TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } => self.lost([o]),
            TerminatorKind::PanicError { error, text, .. } => self.lost([error].into_iter().chain(text)),
            TerminatorKind::Goto(_) | TerminatorKind::Return => Vec::new(),
            TerminatorKind::Panic(_) | TerminatorKind::Unreachable => Vec::new(),
        }
    }

    /// The steps of a call.
    fn call(&self, callee: &Callee, args: &[Operand], destination: &Place) -> Vec<Step> {
        let step = |(i, o): (usize, &Operand)| {
            let (from, whole) = self.named(o)?;
            match argument_use(self.rel, callee, i) {
                ArgumentUse::Looks => None,
                ArgumentUse::PopsFrom => match self.whole_holder(destination) {
                    Some(to) => Some(Step::Move { from, to, keep: true }),
                    // popping into nothing forgets an element that has been moved out (after a consuming loop)
                    None if o.place().and_then(Place::whole_local).is_some() && self.forgets(destination) => None,
                    None => Some(Step::Lost(from)),
                },
                ArgumentUse::Pushes => self.stored(o, args[0].place().and_then(|p| self.whole_holder(p))),
                ArgumentUse::Joins if whole => Some(Step::End(from)),
                ArgumentUse::Joins | ArgumentUse::Unknown => Some(Step::Lost(from)),
            }
        };
        let called = match callee {
            Callee::Indirect(f) => self.lost([f]),
            Callee::Fn(_) | Callee::Intrinsic { .. } | Callee::Spawn(_) => Vec::new(),
        };
        args.iter().enumerate().filter_map(step).chain(called).collect()
    }
}

/// What a call does with the futures of an argument.
enum ArgumentUse {
    /// it moves none of them
    Looks,
    /// it moves an element of the growable array into its destination
    PopsFrom,
    /// it moves them into the growable array that is its first argument
    Pushes,
    /// it joins the future
    Joins,
    /// anything
    Unknown,
}

/// What a call of `callee` does with the futures of its argument `i`.
fn argument_use(rel: &TypeRel, callee: &Callee, i: usize) -> ArgumentUse {
    let Callee::Intrinsic { kind, .. } = callee else {
        return if joins_argument(rel, callee, i) { ArgumentUse::Joins } else { ArgumentUse::Unknown };
    };
    match kind {
        Intrinsic::Join | Intrinsic::Cancel if joins_argument(rel, callee, i) => ArgumentUse::Joins,
        Intrinsic::Pop if i == 0 => ArgumentUse::PopsFrom,
        Intrinsic::Push if i == 0 => ArgumentUse::Looks,
        Intrinsic::Push => ArgumentUse::Pushes,
        Intrinsic::Len | Intrinsic::Reserve => ArgumentUse::Looks,
        Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => ArgumentUse::Looks,
        Intrinsic::Join | Intrinsic::Cancel | Intrinsic::Pop => ArgumentUse::Unknown,
        Intrinsic::Replace | Intrinsic::Swap | Intrinsic::Ignore | Intrinsic::InPlace(_) | Intrinsic::Cix(_) => {
            ArgumentUse::Unknown
        },
        Intrinsic::Println | Intrinsic::Print | Intrinsic::Cancelled => ArgumentUse::Unknown,
    }
}

/// The locals a link, slice or raw address is taken of, and whether the local may be written through it (through
/// every raw address: a cast makes it mutable).
fn linked_locals(body: &Body) -> impl Iterator<Item = (Local, bool)> + '_ {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| {
        let StatementKind::Assign(_, rv) = &st.kind else { return None };
        let (place, writable) = match rv {
            Rvalue::Link { mutable, place } | Rvalue::SliceOf { mutable, place, .. } => (place, *mutable),
            Rvalue::RawAddr { place, .. } => (place, true),
            Rvalue::Use(_) | Rvalue::Aggregate(..) | Rvalue::Some(_) => return None,
            Rvalue::Repeat(..) | Rvalue::New(_) => return None,
            Rvalue::Unary(..) | Rvalue::Binary(..) | Rvalue::UncheckedBinary(..) | Rvalue::Overflows(..) => return None,
            Rvalue::Cast(..) | Rvalue::Failure(..) | Rvalue::NewBuffer | Rvalue::SizeOf(_) => return None,
            Rvalue::Len(_) | Rvalue::IsSome(_) | Rvalue::Discriminant(_) => return None,
        };
        place.global.is_none().then_some((place.local, writable))
    })
}

/// Whether values of the type hold futures and nothing else that the link analyses track: a future, or an
/// optional, array or growable array of such values.
pub(crate) fn holds_futures(rel: &TypeRel, ty: TyId) -> bool {
    match rel.kind(ty) {
        TyKind::Future(_) => true,
        TyKind::Optional(t) | TyKind::Array { elem: t, .. } | TyKind::Buffer(t) => holds_futures(rel, *t),
        _ => false,
    }
}
