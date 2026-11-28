//! Refutation (must analysis): checks that fail whenever they are executed.
//!
//! [`MustLinks`] computes the facts "holder `h` definitely contains a counted link to `LocalRoot(x)`, to the heap
//! object currently owned by the local owner `x` (`Owned(x)`), or into the element buffer of the local buffer `x`
//! (`BufData(x)`)". A lifetime / relocation check that inspects such a target while the fact holds fails whenever
//! it is executed (book: `hbc/lifetime.md`, "The rule": a program that definitely violates the rule is rejected).
//!
//! **Empty buffers.** A growable array allocates its element storage on its first `push`; before that it has no
//! storage, and a link into it carries a null root, which the runtime neither counts nor checks. A link into the
//! elements is therefore definitely counted only if its creation proves that the storage exists: it links an
//! element (`&b[i]`, which passed its bounds check, so `len > 0`), or it is a slice `b[lo..hi]` with a constant
//! `hi > 0` (or a constant `lo > 0` and no `hi`), since `lo <= hi <= len` is checked. Other slices (`&b`,
//! `b[0..0]`, `b[i..j]`) may be links into an empty buffer and generate no `BufData` fact.

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, InstrId, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::types::{Crossing, TypeRel};

/// What a holder definitely links to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum MustTgt {
    LocalRoot(Local),
    /// the heap object owned by the owner (or `some` optional owner) in the local
    Owned(Local),
    /// the element buffer of the growable array in the local
    BufData(Local),
}

impl MustTgt {
    /// The local the target is defined by.
    fn base(self) -> Local {
        match self {
            MustTgt::LocalRoot(l) | MustTgt::Owned(l) | MustTgt::BufData(l) => l,
        }
    }
}

/// A check that fails whenever it is executed.
#[derive(Debug, Clone)]
pub(crate) struct Refutation {
    pub check: InstrId,
    pub holder: Local,
    pub target: Local,
}

/// The must analysis of one body.
pub(crate) struct MustLinks<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// locals whose address is taken (their contents may change behind the analysis' back)
    addressed: BTreeSet<Local>,
}

/// The definite link of every holder that has one.
type Must = BTreeMap<Local, MustTgt>;

impl<'r> MustLinks<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> MustLinks<'r> {
        let mut addressed = BTreeSet::new();
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(
                    _,
                    Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. },
                ) = &st.kind
                    && place.global.is_none()
                    && rel.first_crossing(&body.locals, place).1 == Crossing::None
                {
                    addressed.insert(place.local);
                }
            }
        }
        MustLinks { rel, body, addressed }
    }

    fn holder(&self, l: Local) -> bool {
        l != RETURN_PLACE
            && !self.addressed.contains(&l)
            && matches!(self.rel.kind(self.body.local(l).ty), TyKind::Link { .. } | TyKind::Slice { .. })
    }

    fn classify(&self, p: &Place) -> Option<MustTgt> {
        if p.global.is_some() {
            return None;
        }
        let cs = self.rel.crossings(&self.body.locals, p);
        let only_payload = |k: usize| p.projection[..k].iter().all(|x| matches!(x, Projection::Payload));
        match cs.as_slice() {
            [] => Some(MustTgt::LocalRoot(p.local)),
            [(k, Crossing::Owner(_))] if only_payload(*k) && !self.addressed.contains(&p.local) => {
                Some(MustTgt::Owned(p.local))
            }
            [(k, Crossing::Buffer(_))] if only_payload(*k) && !self.addressed.contains(&p.local) => {
                Some(MustTgt::BufData(p.local))
            }
            _ => None,
        }
    }

    /// Kills the facts about the contents of `x` (its owned object / buffer).
    fn kill_contents(s: &mut Must, x: Local) {
        s.retain(|_, t| !matches!(t, MustTgt::Owned(l) | MustTgt::BufData(l) if *l == x));
    }

    /// Kills the facts invalidated by writing to `p`: about the contents of its local, and about the local itself
    /// if `p` is the whole local.
    fn overwritten(s: &mut Must, p: &Place) {
        if p.global.is_none() {
            Self::kill_contents(s, p.local);
            if p.projection.is_empty() {
                s.remove(&p.local);
            }
        }
    }

    fn statement(&self, s: &mut Must, st: &StatementKind, refuted: &mut dyn FnMut(Refutation)) -> bool {
        match st {
            StatementKind::Assign(dest, rv) => {
                let generated = match rv {
                    Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => {
                        self.classify(place).filter(|t| !matches!(t, MustTgt::BufData(_)) || proves_storage(rv))
                    }
                    Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) => q.whole_local().and_then(|h| s.get(&h).copied()),
                    _ => None,
                };
                // a whole owner / buffer moved into another local: the facts follow the value
                let rename = match rv {
                    Rvalue::Use(Operand::Move(q)) => q.whole_local().filter(|_| dest.whole_local().is_some()),
                    _ => None,
                };
                for o in rv.operands() {
                    if let Operand::Move(q) = o
                        && q.global.is_none()
                    {
                        match q.whole_local() {
                            Some(h) => {
                                s.remove(&h);
                            }
                            None => Self::kill_contents(s, q.local),
                        }
                    }
                }
                Self::overwritten(s, dest);
                if let (Some(x), Some(d)) = (rename, dest.whole_local()) {
                    if !self.addressed.contains(&d) {
                        for t in s.values_mut() {
                            match t {
                                MustTgt::Owned(l) | MustTgt::BufData(l) if *l == x => *l = d,
                                _ => {}
                            }
                        }
                    } else {
                        Self::kill_contents(s, x);
                    }
                }
                if let (Some(d), Some(g)) = (dest.whole_local(), generated)
                    && self.holder(d)
                {
                    s.insert(d, g);
                }
                true
            }
            StatementKind::SetNone(p) | StatementKind::Drop(p) => {
                Self::overwritten(s, p);
                true
            }
            StatementKind::StorageDead(x) => {
                s.remove(x);
                s.retain(|_, t| t.base() != *x);
                true
            }
            StatementKind::DestroyGroup { places, check, .. } => {
                for p in places {
                    if let Some(h) = p.whole_local() {
                        s.remove(&h);
                    }
                }
                if let Some(id) = check {
                    for p in places {
                        let Some(x) = p.whole_local() else { continue };
                        let hit = s.iter().find(|(_, t)| t.base() == x);
                        if let Some((h, _)) = hit {
                            refuted(Refutation { check: *id, holder: *h, target: x });
                            return false;
                        }
                    }
                    for p in places {
                        if p.global.is_none() {
                            s.retain(|_, t| t.base() != p.local);
                        }
                    }
                }
                true
            }
            StatementKind::StorageLive(_)
            | StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::ReleaseLocks { .. }
            | StatementKind::Nop => true,
        }
    }

    fn terminator(&self, s: &mut Must, t: &TerminatorKind, refuted: &mut dyn FnMut(Refutation)) -> bool {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return true };
        if let Callee::Intrinsic { kind: Intrinsic::Push, site: Some(id) } = callee
            && let Some(x) = args.first().and_then(Operand::place).and_then(Place::whole_local)
            && let Some((h, _)) = s.iter().find(|(_, t)| **t == MustTgt::BufData(x))
        {
            refuted(Refutation { check: *id, holder: *h, target: x });
            return false;
        }
        for a in args {
            if let Some(q) = a.place()
                && q.global.is_none()
            {
                if let (Operand::Move(_), Some(h)) = (a, q.whole_local()) {
                    s.remove(&h);
                }
                Self::kill_contents(s, q.local);
            }
        }
        Self::overwritten(s, destination);
        true
    }

    fn block(&self, b: usize, s: &mut Must, refuted: &mut dyn FnMut(Refutation)) -> bool {
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            if !self.statement(s, &st.kind, refuted) {
                return false;
            }
        }
        self.terminator(s, &bb.terminator.kind, refuted)
    }

    /// All checks that fail whenever they are executed.
    pub fn refutations(&self) -> Vec<Refutation> {
        let join = |acc: &mut Must, new: &Must| {
            let before = acc.len();
            acc.retain(|h, t| new.get(h) == Some(t));
            acc.len() != before
        };
        let transfer = |b: usize, s: &Must| {
            let mut s = s.clone();
            let live = self.block(b, &mut s, &mut |_| {});
            same_on_all_edges(self.body, b, live.then_some(s))
        };
        let ins = forward(self.body, Must::new(), &join, &transfer);
        let mut out = Vec::new();
        for (b, s) in ins.into_iter().enumerate() {
            if let Some(mut s) = s {
                self.block(b, &mut s, &mut |r| out.push(r));
            }
        }
        out
    }
}

/// Whether creating a link into the elements of a growable array by `rv` proves that the array has element storage
/// (see the module documentation, "Empty buffers").
fn proves_storage(rv: &Rvalue) -> bool {
    let positive = |o: &Operand| matches!(o, Operand::Const(Const::Int { value, .. }) if *value > 0);
    let element =
        |p: &Place| p.projection.iter().any(|x| matches!(x, Projection::Index(_) | Projection::ConstIndex(_)));
    match rv {
        Rvalue::Link { place, .. } => element(place),
        Rvalue::SliceOf { place, lo, hi, .. } => element(place) || hi.as_ref().map_or(positive(lo), positive),
        _ => false,
    }
}
