//! Refutation (must analysis): checks that fail whenever they are executed.
//!
//! [`MustLinks`] computes the facts "holder `h` definitely contains a counted link to `LocalRoot(x)`, to the heap
//! object currently owned by the local owner `x` (`Owned(x)`), or into the element buffer of the local buffer `x`
//! (`BufData(x)`)". A lifetime check that inspects such a target while the fact holds fails whenever it is executed
//! (book: `hbc/lifetime.md`, "The rule": a program that definitely violates the rule is rejected). Relocation
//! checks of `push` are not refuted: they run only when the array has to grow (that of a loop that moves the elements
//! out of an array always runs, and is refuted like a lifetime check). Instead the analysis lists the link
//! variables that definitely link into the elements at each relocation check ([`BufferLinks`]); one of them that is
//! also used after the check on every path makes the program wrong whenever the array grows there (D236), which
//! the caller reports, and the others let the report say that the link is there on every path. The same holds for a
//! call that may relocate an array it is lent ([`CallBufferLinks`], see "Lent arrays").
//!
//! **Stored links (D158).** A holder is a local link variable (or a temporary optional link), or a place inside an
//! object that a link was stored into (`this.tail = some(&mut *head)`): a field path from a local, possibly through
//! links. Such a place may be changed behind the analysis' back by every write through a link, by every call and by
//! every destructor, so its fact survives only writes that provably go elsewhere: to a disjoint field of the same
//! local path, or to a local whose address is not taken (for a holder that is not found through a link itself). A
//! link stored inside what the check destroys (the owned objects of a destruction group) is released with it and
//! does not make the check fail.
//!
//! **Empty buffers.** A growable array allocates its element storage on its first `push`; before that it has no
//! storage, and a link into it carries a null root, which the runtime neither counts nor checks. A link into the
//! elements is therefore definitely counted only if its creation proves that the storage exists: it links an
//! element (`&b[i]`, which passed its bounds check, so `len > 0`), or it is a slice `b[lo..hi]` with a constant
//! `hi > 0` (or a constant `lo > 0` and no `hi`), since `lo <= hi <= len` is checked. Other slices (`&b`,
//! `b[0..0]`, `b[i..j]`) may be links into an empty buffer: they generate the weaker `BufView` fact, which refutes
//! nothing and only tells the report that the link is there.
//!
//! **Lent arrays (D236 through calls).** The contents of a local whose address is taken may change behind the
//! analysis' back, so it gets no facts, with one exception: a growable array whose address is taken only to lend it
//! to calls (`add(&mut players, ..)`: a temporary `t = &mut x`, assigned once and used only as the argument of calls)
//! of functions that do not replace the array (`relocating`, *replaces*). Such a callee changes the array only by
//! checked `push`es and `pop`s and by writes to its elements, and keeps no link to it: like a `push` on the array
//! itself, the call returns only if its checks passed, so the element buffer is still where the links point. The
//! calls that lend such an array to a parameter while link variables definitely link into its elements are listed
//! ([`CallBufferLinks`]); whether the callee may relocate the array is decided once the checks it keeps are known.

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, InstrId, Local, Operand, Place, Projection, RETURN_PLACE, RtOpKind, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::summaries::runs_destructors;
use crate::passes::hbc::types::{Crossing, TySet, TypeRel};

/// What a holder definitely links to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum MustTgt {
    LocalRoot(Local),
    /// the heap object owned by the owner (or `some` optional owner) in the local
    Owned(Local),
    /// the element buffer of the growable array in the local
    BufData(Local),
    /// the elements of the growable array in the local, whose element storage may not exist yet (a slice of a
    /// possibly empty array): the link may carry a null root, so it refutes nothing (see "Empty buffers")
    BufView(Local),
}

impl MustTgt {
    /// The local the target is defined by.
    fn base(self) -> Local {
        match self {
            MustTgt::LocalRoot(l) | MustTgt::Owned(l) | MustTgt::BufData(l) | MustTgt::BufView(l) => l,
        }
    }

    /// Whether the target lies in the contents of a local (its owned object or the elements of its buffer).
    fn in_contents_of(self, x: Local) -> bool {
        matches!(self, MustTgt::Owned(l) | MustTgt::BufData(l) | MustTgt::BufView(l) if l == x)
    }
}

/// What definitely contains the link that makes a check fail.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Holder {
    /// a local link variable
    Local(Local),
    /// a place inside an object the link was stored into (D158), e.g. `(*this).tail`
    Stored(Place),
}

/// A check that fails whenever it is executed.
#[derive(Debug, Clone)]
pub(crate) struct Refutation {
    pub check: InstrId,
    pub holder: Holder,
    pub target: Local,
}

/// A link variable that definitely links into the elements of a buffer at its relocation check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ElementLink {
    pub holder: Local,
    /// the creation of the link proves that the element storage exists (`BufData`): the link is counted, so the
    /// check fails whenever the array has to grow (or, for `pop`, whenever it removes an element) while the link
    /// lives; otherwise the array may be empty and the link a null one (`BufView`)
    pub counted: bool,
}

/// The relocation check of a `push` or `pop` on the growable array in the local `buffer`, with the link variables
/// that definitely link into its elements there.
#[derive(Debug, Clone)]
pub(crate) struct BufferLinks {
    pub check: InstrId,
    /// the operation: `Intrinsic::Push`, `Intrinsic::Pop` or `Intrinsic::Reserve`
    pub op: Intrinsic,
    pub buffer: Local,
    pub links: Vec<ElementLink>,
}

/// A call that lends the local growable array `buffer` to the parameter `param` of `callee` (see "Lent arrays"),
/// with the link variables that definitely contain counted links into its elements there.
#[derive(Debug, Clone)]
pub(crate) struct CallBufferLinks {
    /// the block whose terminator is the call
    pub block: usize,
    pub callee: DefId,
    pub param: usize,
    pub buffer: Local,
    pub holders: Vec<Local>,
}

/// The results of the must analysis of a body.
#[derive(Debug, Default)]
pub(crate) struct MustFindings {
    /// the checks that fail whenever they are executed
    pub refutations: Vec<Refutation>,
    /// the relocation checks that link variables definitely link into
    pub relocations: Vec<BufferLinks>,
    /// the calls that lend an array that link variables definitely link into
    pub calls: Vec<CallBufferLinks>,
}

/// The definite links at a program point: of the local holders, and of the places links were stored into.
#[derive(Debug, Clone, Default)]
struct Must {
    locals: BTreeMap<Local, MustTgt>,
    stored: Vec<(Place, MustTgt)>,
}

impl Must {
    /// Keeps the facts about targets for which `keep` holds.
    fn retain_targets(&mut self, keep: impl Fn(MustTgt) -> bool) {
        self.locals.retain(|_, t| keep(*t));
        self.stored.retain(|(_, t)| keep(*t));
    }

    /// Kills the facts about the contents of `x` (its owned object / buffer).
    fn kill_contents(&mut self, x: Local) {
        self.retain_targets(|t| !t.in_contents_of(x));
    }

    /// Kills the facts about targets defined by `x`.
    fn kill_targets_of(&mut self, x: Local) {
        self.retain_targets(|t| t.base() != x);
    }

    /// The targets the contents of `x` moved to `d`: facts about them now name `d`.
    fn rename_contents(&mut self, x: Local, d: Local) {
        let targets = self.locals.values_mut().chain(self.stored.iter_mut().map(|(_, t)| t));
        for t in targets {
            match t {
                MustTgt::Owned(l) | MustTgt::BufData(l) | MustTgt::BufView(l) if *l == x => *l = d,
                _ => {}
            }
        }
    }

    /// The fact of the stored holder `p`.
    fn stored_at(&self, p: &Place) -> Option<MustTgt> {
        self.stored.iter().find(|(q, _)| q == p).map(|(_, t)| *t)
    }

    /// The first holder that definitely contains a counted link to a target defined by `x`, among the local
    /// holders and the stored holders for which `outside` holds.
    fn holder_of(&self, x: Local, outside: impl Fn(&Place) -> bool) -> Option<Holder> {
        let counted_into = |t: &MustTgt| t.base() == x && !matches!(t, MustTgt::BufView(_));
        let local = self.locals.iter().find(|(_, t)| counted_into(t)).map(|(h, _)| Holder::Local(*h));
        let stored = || self.stored.iter().find(|(p, t)| counted_into(t) && outside(p));
        local.or_else(|| stored().map(|(p, _)| Holder::Stored(p.clone())))
    }

    /// Keeps only the facts that hold in `other` too; returns whether facts were dropped.
    fn meet(&mut self, other: &Must) -> bool {
        let before = (self.locals.len(), self.stored.len());
        self.locals.retain(|h, t| other.locals.get(h) == Some(t));
        self.stored.retain(|(p, t)| other.stored_at(p) == Some(*t));
        before != (self.locals.len(), self.stored.len())
    }
}

/// Whether the places `a` and `b` (of locals) provably do not overlap: they start at the same local and select
/// different fields of the same value before any index.
fn disjoint(a: &Place, b: &Place) -> bool {
    if a.global.is_some() || b.global.is_some() || a.local != b.local {
        return false;
    }
    for (x, y) in a.projection.iter().zip(&b.projection) {
        match (x, y) {
            (Projection::Field(i), Projection::Field(j)) if i != j => return true,
            _ if x == y && !matches!(x, Projection::Index(_)) => {}
            _ => return false,
        }
    }
    false
}

/// The relocation check of a loop that moves the elements out of the growable array in a local, and that local.
fn moved_out_elements(st: &StatementKind) -> Option<(InstrId, Local)> {
    let StatementKind::Rt(op) = st else { return None };
    let RtOpKind::CheckBufferUnlinked { buffer } = &op.kind else { return None };
    Some((op.id, buffer.whole_local()?))
}

/// The must analysis of one body.
pub(crate) struct MustLinks<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// locals whose address is taken (their contents may change behind the analysis' back)
    addressed: BTreeSet<Local>,
}

impl<'r> MustLinks<'r> {
    /// `lends(f, i)`: whether the function `f` may be lent an array through its parameter `i` (it does not replace
    /// it, see "Lent arrays").
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body, lends: &dyn Fn(DefId, usize) -> bool) -> MustLinks<'r> {
        let mut addressed = super::link_flow::addressed_locals(rel, body);
        for x in lent_arrays(rel, body, &addressed, lends) {
            addressed.remove(&x);
        }
        MustLinks { rel, body, addressed }
    }

    /// Whether the local `l` is a holder: a link variable, or a temporary optional link (`some(&mut *head)` on its
    /// way into a field). Named optional link variables are no holders: a link they keep past a destruction is
    /// reported by the static obligation of links used afterwards (D124), whose error explains it better.
    fn holder(&self, l: Local) -> bool {
        let decl = self.body.local(l);
        let link = matches!(self.rel.kind(decl.ty), TyKind::Link { .. } | TyKind::Slice { .. });
        l != RETURN_PLACE && !self.addressed.contains(&l) && (link || decl.name.is_none() && self.holds_links(decl.ty))
    }

    /// Whether a value of type `ty` is a link (or slice), or an optional one.
    fn holds_links(&self, ty: TyId) -> bool {
        match self.rel.kind(ty) {
            TyKind::Link { .. } | TyKind::Slice { .. } => true,
            TyKind::Optional(inner) => matches!(self.rel.kind(*inner), TyKind::Link { .. } | TyKind::Slice { .. }),
            _ => false,
        }
    }

    /// Whether `p` can hold a stored link (D158): a field path of a local (through links, without indexing), of
    /// link type.
    fn stored_holder(&self, p: &Place) -> bool {
        p.global.is_none()
            && !p.projection.is_empty()
            && p.projection.iter().all(|x| matches!(x, Projection::Field(_) | Projection::Deref))
            && self.rel.tcx.place_ty_id(&self.body.locals, p).is_some_and(|ty| self.holds_links(ty))
    }

    /// Whether the stored holder `q` provably lies outside of what destroying the local `x` destroys: the objects
    /// `x` owns are released together, with the links between them (book: `hbc/destruction.md`), so a link stored in
    /// one of them does not make the check fail. `q` lies outside if neither `x` nor an object of a type `x` can own
    /// may contain it.
    fn outside_destroyed(&self, q: &Place, x: Local) -> bool {
        let Some(roots) = self.rel.crossing_roots(&self.rel.last_crossing(&self.body.locals, q)) else {
            // a place of a local other than `x`
            return q.local != x;
        };
        let ty = self.body.local(x).ty;
        let mut destroyed = TySet::one(ty);
        destroyed.extend(&self.rel.heap_roots_of_value(ty));
        !roots.intersects(&destroyed)
    }

    /// Kills the facts of the stored holders that a write to (or move out of) `p` may change: those on the same
    /// local, and those the write may reach under another name — a write behind a pointer (or into a global) the
    /// holders found through a link and those in a local whose address is taken; a write to a local whose address
    /// is taken the holders found through a link. Holders provably disjoint from `p` stay.
    fn kill_stored(&self, s: &mut Must, p: &Place) {
        let through_pointer = |p: &Place| self.rel.tcx.through_pointer(&self.body.locals, p);
        let in_memory = p.global.is_some() || through_pointer(p);
        let linked = in_memory || self.addressed.contains(&p.local);
        s.stored.retain(|(q, _)| {
            let may_alias = (linked && through_pointer(q)) || (in_memory && self.addressed.contains(&q.local));
            disjoint(p, q) || (!may_alias && q.local != p.local)
        });
    }

    /// A destruction that runs a user destructor is a call: it may write anything reachable through links, so the
    /// facts of the stored holders end.
    fn destructors(&self, s: &mut Must, st: &StatementKind) {
        if runs_destructors(self.rel, self.body, st) {
            s.stored.clear();
        }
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

    /// Kills the facts invalidated by writing to `p`: about the contents of its local, about the local itself if
    /// `p` is the whole local, and about the stored holders `p` may overlap.
    fn overwritten(&self, s: &mut Must, p: &Place) {
        self.kill_stored(s, p);
        if p.global.is_none() {
            s.kill_contents(p.local);
            if p.projection.is_empty() {
                s.locals.remove(&p.local);
            }
        }
    }

    /// The target `rv` assigns a definite link to, if any.
    fn generated(&self, s: &Must, rv: &Rvalue) -> Option<MustTgt> {
        match rv {
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => match self.classify(place) {
                Some(MustTgt::BufData(x)) if !proves_storage(rv) => Some(MustTgt::BufView(x)),
                t => t,
            },
            Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) | Rvalue::Some(Operand::Copy(q) | Operand::Move(q)) => {
                match q.whole_local() {
                    Some(h) => s.locals.get(&h).copied(),
                    None => s.stored_at(q),
                }
            }
            _ => None,
        }
    }

    fn statement(&self, s: &mut Must, st: &StatementKind, refuted: &mut dyn FnMut(Refutation)) -> bool {
        match st {
            StatementKind::Assign(dest, rv) => {
                let generated = self.generated(s, rv);
                // a whole owner / buffer moved into another local: the facts follow the value
                let rename = match rv {
                    Rvalue::Use(Operand::Move(q)) => q.whole_local().filter(|_| dest.whole_local().is_some()),
                    _ => None,
                };
                for o in rv.operands() {
                    if let Operand::Move(q) = o {
                        self.kill_stored(s, q);
                        if q.global.is_none() {
                            match q.whole_local() {
                                Some(h) => {
                                    s.locals.remove(&h);
                                }
                                None => s.kill_contents(q.local),
                            }
                        }
                    }
                }
                self.overwritten(s, dest);
                if let (Some(x), Some(d)) = (rename, dest.whole_local()) {
                    match self.addressed.contains(&d) {
                        false => s.rename_contents(x, d),
                        true => s.kill_contents(x),
                    }
                }
                match (dest.whole_local(), generated) {
                    (Some(d), Some(g)) if self.holder(d) => {
                        s.locals.insert(d, g);
                    }
                    (None, Some(g)) if self.stored_holder(dest) => s.stored.push((dest.clone(), g)),
                    _ => {}
                }
                true
            }
            StatementKind::SetNone(p) => {
                self.overwritten(s, p);
                true
            }
            StatementKind::Drop(p) => {
                self.destructors(s, st);
                self.overwritten(s, p);
                true
            }
            StatementKind::StorageDead(x) => {
                s.locals.remove(x);
                s.kill_targets_of(*x);
                self.kill_stored(s, &Place::local(*x));
                true
            }
            StatementKind::DestroyGroup { places, check, .. } => {
                // (before the check is judged: a destructor of the group may clear the link that would fail it)
                self.destructors(s, st);
                for p in places {
                    self.kill_stored(s, p);
                    if let Some(h) = p.whole_local() {
                        s.locals.remove(&h);
                    }
                }
                if let Some(id) = check {
                    for p in places {
                        let Some(x) = p.whole_local() else { continue };
                        if let Some(holder) = s.holder_of(x, |q| self.outside_destroyed(q, x)) {
                            refuted(Refutation { check: *id, holder, target: x });
                            return false;
                        }
                    }
                    for p in places {
                        if p.global.is_none() {
                            s.kill_targets_of(p.local);
                        }
                    }
                }
                true
            }
            // (it always reads the count, unlike the check of a `push`, so a definite link makes it fail)
            StatementKind::Rt(_) => {
                let failing = moved_out_elements(st).and_then(|(check, target)| {
                    s.holder_of(target, |_| true).map(|holder| Refutation { check, holder, target })
                });
                let passes = failing.is_none();
                failing.into_iter().for_each(refuted);
                passes
            }
            StatementKind::StorageLive(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. }
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => true,
        }
    }

    /// The relocation check of a `push` is never refuted: it runs only when the array is full, which the analysis
    /// does not know, so a `push` under a definite link need not fail. A call may write anything reachable through
    /// links, so the facts of the stored holders end at it.
    ///
    /// The links into the elements of the array a `push` or `pop` with a relocation check works on stay where they
    /// are: the call returns only if its check passed, so it either left the element storage in place or found no
    /// counted link into it (which contradicts the fact, so the state is unreachable and any fact holds in it).
    fn terminator(&self, s: &mut Must, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        s.stored.clear();
        let checked_buffer = match callee {
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, site: Some(_) } => {
                args.first().and_then(Operand::place).and_then(Place::whole_local)
            }
            _ => None,
        };
        for a in args {
            if let Some(q) = a.place()
                && q.global.is_none()
            {
                if let (Operand::Move(_), Some(h)) = (a, q.whole_local()) {
                    s.locals.remove(&h);
                }
                if q.whole_local() != checked_buffer || matches!(a, Operand::Move(_)) {
                    s.kill_contents(q.local);
                }
            }
        }
        self.overwritten(s, destination);
    }

    /// The relocation check of the `push` or `pop` `t` on a local growable array, with the link variables that
    /// definitely link into its elements in the state `s` before the call (`None` if there is no such check or
    /// link).
    fn buffer_links(&self, s: &Must, t: &TerminatorKind) -> Option<BufferLinks> {
        let TerminatorKind::Call {
            callee: Callee::Intrinsic { kind: op @ (Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve), site: Some(check) }, args, ..
        } = t
        else {
            return None;
        };
        let buffer = args.first().and_then(Operand::place).and_then(Place::whole_local)?;
        let links: Vec<ElementLink> = s
            .locals
            .iter()
            .filter_map(|(h, t)| match t {
                MustTgt::BufData(x) if *x == buffer => Some(ElementLink { holder: *h, counted: true }),
                MustTgt::BufView(x) if *x == buffer => Some(ElementLink { holder: *h, counted: false }),
                _ => None,
            })
            .collect();
        (!links.is_empty()).then_some(BufferLinks { check: *check, op: *op, buffer, links })
    }

    /// The arguments of the call `t` (in block `b`) that lend a local growable array, with the link variables that
    /// definitely contain counted links into its elements in the state `s` before the call.
    fn call_buffer_links(&self, b: usize, s: &Must, t: &TerminatorKind) -> Vec<CallBufferLinks> {
        let TerminatorKind::Call { callee: Callee::Fn(f), args, .. } = t else { return Vec::new() };
        let lent = |a: &Operand| match s.locals.get(&a.place()?.whole_local()?) {
            Some(MustTgt::LocalRoot(x)) if matches!(self.rel.kind(self.body.local(*x).ty), TyKind::Buffer(_)) => Some(*x),
            _ => None,
        };
        let into = |x: Local| -> Vec<Local> {
            s.locals.iter().filter(|(_, t)| **t == MustTgt::BufData(x)).map(|(h, _)| *h).collect()
        };
        args.iter()
            .enumerate()
            .filter_map(|(param, a)| {
                let buffer = lent(a)?;
                let holders = into(buffer);
                (!holders.is_empty()).then_some(CallBufferLinks { block: b, callee: *f, param, buffer, holders })
            })
            .collect()
    }

    fn block(&self, b: usize, s: &mut Must, found: &mut Option<&mut MustFindings>) -> bool {
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            let mut refuted = |r| found.as_mut().map_or((), |f| f.refutations.push(r));
            if !self.statement(s, &st.kind, &mut refuted) {
                return false;
            }
        }
        if let Some(f) = found.as_mut() {
            f.relocations.extend(self.buffer_links(s, &bb.terminator.kind));
            f.calls.extend(self.call_buffer_links(b, s, &bb.terminator.kind));
        }
        self.terminator(s, &bb.terminator.kind);
        true
    }

    /// The checks that fail whenever they are executed, and the relocation checks that link variables definitely
    /// link into.
    pub fn analyze(&self) -> MustFindings {
        let join = |acc: &mut Must, new: &Must| acc.meet(new);
        let transfer = |b: usize, s: &Must| {
            let mut s = s.clone();
            let live = self.block(b, &mut s, &mut None);
            same_on_all_edges(self.body, b, live.then_some(s))
        };
        let ins = forward(self.body, Must::default(), &join, &transfer);
        let mut out = MustFindings::default();
        for (b, s) in ins.into_iter().enumerate() {
            if let Some(mut s) = s {
                self.block(b, &mut s, &mut Some(&mut out));
            }
        }
        out
    }
}

/// The growable arrays among the `addressed` locals of `body` whose address is taken only to lend them to calls of
/// functions that may be lent them (`lends`, see "Lent arrays"): every link to such a local `x` is `t = &x` (or
/// `&mut x`) into a temporary `t` that is assigned only there and is used only as an argument of such calls (or
/// destroyed).
fn lent_arrays(
    rel: &TypeRel,
    body: &Body,
    addressed: &BTreeSet<Local>,
    lends: &dyn Fn(DefId, usize) -> bool,
) -> BTreeSet<Local> {
    let mut lent: BTreeSet<Local> =
        addressed.iter().filter(|x| matches!(rel.kind(body.local(**x).ty), TyKind::Buffer(_))).copied().collect();
    // the lending temporaries and the array each one links to
    let mut temps: BTreeMap<Local, Local> = BTreeMap::new();
    let mut assigned: BTreeMap<Local, usize> = BTreeMap::new();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        let StatementKind::Assign(dest, rv) = &st.kind else { continue };
        if let Some(d) = dest.whole_local() {
            *assigned.entry(d).or_default() += 1;
        }
        let Some(place) = rv.linked_place().or(match rv {
            Rvalue::RawAddr { place, .. } => Some(place),
            _ => None,
        }) else {
            continue;
        };
        // links into the elements cross into the buffer: they take no address of the local
        let in_frame = rel.first_crossing(&body.locals, place).1 == Crossing::None;
        if place.global.is_some() || !lent.contains(&place.local) || !in_frame {
            continue;
        }
        let temp = dest.whole_local().filter(|t| body.local(*t).name.is_none());
        match (rv, place.whole_local(), temp) {
            (Rvalue::Link { .. }, Some(x), Some(t)) => {
                temps.insert(t, x);
            }
            _ => {
                lent.remove(&place.local);
            }
        }
    }
    for (t, x) in &temps {
        if assigned.get(t) != Some(&1) || !only_lent(body, *t, lends) {
            lent.remove(x);
        }
    }
    lent
}

/// Whether the temporary `t` is used only as an argument of calls of functions that may be lent an array through
/// that parameter (`lends`), besides its one assignment and its end.
fn only_lent(body: &Body, t: Local, lends: &dyn Fn(DefId, usize) -> bool) -> bool {
    let mentions = |p: &Place| p.uses_local(t);
    let statements_ok = body.blocks.iter().flat_map(|bb| &bb.statements).all(|st| match &st.kind {
        StatementKind::Assign(dest, rv) => {
            let read = rv.operands().into_iter().filter_map(Operand::place).chain(rv.place()).any(mentions);
            !read && (dest.whole_local() == Some(t) || !mentions(dest))
        }
        StatementKind::Drop(p) | StatementKind::SetNone(p) | StatementKind::EmptyObligation(p) => !mentions(p),
        StatementKind::CondObligation(c) => !c.places().into_iter().any(mentions),
        StatementKind::ReleaseLocks { targets } => !targets.iter().any(|(p, _)| mentions(p)),
        StatementKind::ReleaseInner { root, .. } => !mentions(root),
        StatementKind::DestroyGroup { places, .. } => places.iter().all(|p| !mentions(p) || p.whole_local() == Some(t)),
        StatementKind::StorageLive(_)
        | StatementKind::StorageDead(_)
        | StatementKind::Rt(_)
        | StatementKind::Nop | StatementKind::OverwriteEnd(_) => true,
    });
    statements_ok
        && body.blocks.iter().all(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { callee, args, destination, .. } => {
                let passed = |(j, a): (usize, &Operand)| {
                    a.place().is_some_and(mentions)
                        && !(matches!(callee, Callee::Fn(f) if lends(*f, j)) && a.place().and_then(Place::whole_local) == Some(t))
                };
                !mentions(destination)
                    && !matches!(callee, Callee::Indirect(o) if o.place().is_some_and(mentions))
                    && !args.iter().enumerate().any(passed)
            }
            TerminatorKind::If { cond: o, .. }
            | TerminatorKind::Switch { value: o, .. }
            | TerminatorKind::PanicError { error: o, .. } => !o.place().is_some_and(mentions),
            _ => true,
        })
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
