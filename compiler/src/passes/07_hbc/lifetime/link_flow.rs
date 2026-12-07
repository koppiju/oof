//! The link-flow analysis (may analysis): which link values each holder local may contain.
//!
//! A *holder* is a local variable (or temporary) whose type is a link, a slice, or an optional of those. The
//! analysis computes, flow-sensitively, the set of targets of the links each holder may contain: `Local(x)` (a link
//! into the storage of local `x` of this function), `Param(i)` (derived from link parameter `i`) or `Other`
//! (anything else: links loaded from heap objects, struct fields, call results). On the way it reports [`Event`]s:
//! escapes of links, inspections of headers by lifetime checks, other uses of headers, and retains.

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, Projection, RETURN_PLACE, RtOpKind, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::summaries::Summaries;
use crate::passes::hbc::types::{Crossing, TypeRel};

/// The target of a link value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Tgt {
    /// into the storage of a local of this function
    Local(Local),
    /// derived from link parameter `i` (0-based)
    Param(u32),
    Other,
}

/// A program point of a body: the block and the position in it (the statement index, or the number of statements
/// for the terminator).
pub(crate) type Location = (usize, usize);

/// The possible targets of the links in every holder (holders without an entry hold no link).
pub(crate) type Pts = BTreeMap<Local, BTreeSet<Tgt>>;

/// How a link escapes the holders of its function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Escape {
    /// stored into a place that is not a holder local (field, heap object, global, aggregate, raw pointer)
    Stored(String),
    /// stored into the return place
    Returned,
    /// passed to a function that may retain it (`None`: unknown callee)
    Callee(Option<DefId>),
}

/// What the analysis reports while it runs over the converged states.
#[derive(Debug, Clone)]
pub(crate) enum Event {
    Escape(BTreeSet<Tgt>, Escape),
    /// a lifetime check (of a destruction, or before a move) reads the header of local `root`; `holders` may still
    /// contain links into it
    Inspect {
        root: Local,
        holders: Vec<Local>,
    },
    /// another runtime operation reads or writes the header of the root of one of these targets: in this body, or in
    /// a callee the link is passed to (by its `uses_metadata` summary)
    Uses(BTreeSet<Tgt>),
    /// a retain of the link stored in a place; `Some(targets)` if the place is a whole holder
    Retain(InstrId, Option<BTreeSet<Tgt>>),
}

/// The link-flow analysis of one body.
pub(crate) struct LinkFlow<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// the effects of callees on their link parameters (`retains`, `uses_metadata`)
    pub summaries: &'r Summaries,
    /// links derived from an in-place binding (`Body::in_place`) are tracked as links into the binding itself
    /// (`Tgt::Local` of the binding), for the escape check of `passes::hbc::in_place`; other analyses track them like
    /// any link into the matched value
    pub pin_in_place: bool,
}


/// Places named by a runtime operation (whose roots' metadata it may read or write).
pub(crate) fn rt_places(op: &RtOpKind) -> Vec<&Place> {
    match op {
        RtOpKind::Retain { link } | RtOpKind::Release { link } => vec![link],
        RtOpKind::CheckUnlinked { place }
        | RtOpKind::EnterView { place, .. }
        | RtOpKind::ExitView { place, .. }
        | RtOpKind::CheckAccess { place, .. } => vec![place],
        RtOpKind::CheckBufferUnlinked { buffer } => vec![buffer],
        RtOpKind::SetParent { owner, parent_place } => {
            let mut v = vec![owner];
            v.extend(parent_place.iter());
            v
        }
        RtOpKind::CheckNotAncestor { owner, destination } => vec![owner, destination],
        RtOpKind::AcquireLocks { targets } => targets.iter().map(|(p, _)| p).collect(),
        // the receiver check of a destructor reads the mask passed to it, not the metadata of a root
        RtOpKind::CheckBounds { .. } | RtOpKind::CheckNoLocksHeld { .. } | RtOpKind::FailAssumption { .. } => {
            vec![]
        }
    }
}

impl<'r> LinkFlow<'r> {
    /// Whether `p` lies in the part an in-place binding denotes (in [`Self::pin_in_place`] mode).
    fn pinned(&self, p: &Place) -> bool {
        self.pin_in_place
            && p.global.is_none()
            && self.body.in_place.contains(&p.local)
            && matches!(p.projection.first(), Some(Projection::Deref))
    }

    /// Calls `f` with the state before every statement of the converged solution.
    pub fn before_statements(&self, f: &mut dyn FnMut(&Pts, &StatementKind)) {
        for (b, s) in self.solve().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            for st in &self.body.blocks[b].statements {
                f(&s, &st.kind);
                self.statement(&mut s, &st.kind, &mut |_| {});
            }
        }
    }

    /// Whether the local is a holder.
    pub fn holder(&self, l: Local) -> bool {
        l != RETURN_PLACE && self.rel.is_linkish(self.body.local(l).ty)
    }

    /// Possible targets of a link to `p`.
    pub fn link_root(&self, s: &Pts, p: &Place) -> BTreeSet<Tgt> {
        if p.global.is_some() {
            return [Tgt::Other].into();
        }
        if self.pinned(p) {
            return [Tgt::Local(p.local)].into();
        }
        let crossings = self.rel.crossings(&self.body.locals, p);
        match crossings.first() {
            None => [Tgt::Local(p.local)].into(),
            Some((k, Crossing::Link(_))) if crossings.len() == 1 && self.holder(p.local) => {
                if p.projection[..*k].iter().all(|x| matches!(x, Projection::Payload)) {
                    s.get(&p.local).cloned().unwrap_or_default()
                } else {
                    [Tgt::Other].into()
                }
            }
            _ => [Tgt::Other].into(),
        }
    }

    /// Targets of the links in an operand's value (`None` if the value contains no link).
    pub fn operand_targets(&self, s: &Pts, op: &Operand) -> Option<BTreeSet<Tgt>> {
        let p = op.place()?;
        let ty = self.rel.place_ty(&self.body.locals, p)?;
        if !self.rel.has_links(ty) {
            return None;
        }
        if self.pinned(p) || (self.pin_in_place && p.global.is_none() && self.body.in_place.contains(&p.local)) {
            return Some([Tgt::Local(p.local)].into());
        }
        if p.global.is_none() && self.holder(p.local) && p.projection.iter().all(|x| matches!(x, Projection::Payload)) {
            return Some(s.get(&p.local).cloned().unwrap_or_default());
        }
        Some([Tgt::Other].into())
    }

    fn rvalue_targets(&self, s: &Pts, rv: &Rvalue) -> Option<BTreeSet<Tgt>> {
        match rv {
            Rvalue::Use(o) | Rvalue::Some(o) | Rvalue::Cast(o, _) => self.operand_targets(s, o),
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => Some(self.link_root(s, place)),
            _ => None,
        }
    }

    /// Links into the contents of a holder escape when the holder's own address is taken.
    fn address_taken(&self, s: &Pts, p: &Place, ev: &mut dyn FnMut(Event)) {
        if let Some(h) = self.local_root(p).filter(|h| self.holder(*h))
            && let Some(t) = s.get(&h)
        {
            ev(Event::Escape(t.clone(), Escape::Stored(format!("a link to {}", self.reference(p)))));
        }
    }

    /// A reference to `p` for messages, naming where a temporary's value goes (`TyCx::place_ref_in`).
    fn reference(&self, p: &Place) -> String {
        self.rel.tcx.place_ref_in(self.body, p)
    }

    pub fn desc(&self, p: &Place) -> String {
        self.rel.tcx.place_desc(&self.body.locals, p)
    }

    fn assign_to(&self, s: &mut Pts, dest: &Place, tg: Option<BTreeSet<Tgt>>, ev: &mut dyn FnMut(Event)) {
        match dest.whole_local() {
            Some(d) if self.holder(d) => {
                s.insert(d, tg.unwrap_or_default());
            }
            _ => {
                if let Some(t) = tg.filter(|t| !t.is_empty()) {
                    // also the payload of the return place of a fallible function
                    let kind = if dest.global.is_none() && dest.local == RETURN_PLACE {
                        Escape::Returned
                    } else {
                        Escape::Stored(self.reference(dest))
                    };
                    ev(Event::Escape(t, kind));
                }
            }
        }
    }

    /// Transfer function of a statement; reports its events to `ev`.
    pub fn statement(&self, s: &mut Pts, st: &StatementKind, ev: &mut dyn FnMut(Event)) {
        match st {
            StatementKind::Assign(dest, rv) => {
                let tg = self.rvalue_targets(s, rv);
                match rv {
                    Rvalue::Aggregate(_, ops) => {
                        for o in ops {
                            if let Some(t) = self.operand_targets(s, o).filter(|t| !t.is_empty()) {
                                ev(Event::Escape(
                                    t,
                                    Escape::Stored(self.reference(dest)),
                                ));
                            }
                        }
                    }
                    Rvalue::New(o) | Rvalue::Repeat(o, _) => {
                        if let Some(t) = self.operand_targets(s, o).filter(|t| !t.is_empty()) {
                            ev(Event::Escape(t, Escape::Stored("a heap object".into())));
                        }
                    }
                    Rvalue::RawAddr { place, .. } => {
                        ev(Event::Escape(self.link_root(s, place), Escape::Stored("a raw pointer".into())));
                        self.address_taken(s, place, ev);
                    }
                    Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => self.address_taken(s, place, ev),
                    _ => {}
                }
                for o in rv.operands() {
                    if let Operand::Move(p) = o
                        && let Some(h) = moved_holder(p)
                    {
                        s.remove(&h);
                    }
                }
                self.assign_to(s, dest, tg, ev);
            }
            StatementKind::DestroyGroup { places, check, .. } => {
                for p in places {
                    if let Some(h) = p.whole_local() {
                        s.remove(&h);
                    }
                }
                if check.is_some() {
                    for p in places {
                        if let Some(root) = self.local_root(p) {
                            ev(Event::Inspect { root, holders: self.holders_of(s, root) });
                        } else {
                            // the check reads the header of the root the place lies in (through a link, possibly
                            // into a local of this function or of a caller)
                            ev(Event::Uses(self.link_root(s, p)));
                        }
                    }
                }
            }
            StatementKind::Drop(p) => {
                if let Some(h) = p.whole_local() {
                    s.remove(&h);
                }
                if let Some(x) = self.local_root(p) {
                    // a remaining unelaborated drop is treated as a use of the header
                    ev(Event::Uses([Tgt::Local(x)].into()));
                }
            }
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::Retain { link } => {
                    let t =
                        link.whole_local().filter(|h| self.holder(*h)).map(|h| s.get(&h).cloned().unwrap_or_default());
                    ev(Event::Retain(op.id, t));
                }
                RtOpKind::Release { .. } => {}
                // a lifetime check on the frame storage of a local (before a move out of it), like a checked
                // destruction of the local
                RtOpKind::CheckUnlinked { place } if self.local_root(place).is_some() => {
                    let root = place.local;
                    ev(Event::Inspect { root, holders: self.holders_of(s, root) });
                }
                k => {
                    for p in rt_places(k) {
                        ev(Event::Uses(self.link_root(s, p)));
                    }
                }
            },
            // a dead holder holds nothing: its value was destroyed or moved out before (or, for the result of a failed
            // call, it never held one)
            StatementKind::StorageDead(l) => {
                s.remove(l);
            }
            StatementKind::ReleaseLocks { targets } => {
                ev(Event::Uses(targets.iter().flat_map(|(p, _)| self.link_root(s, p)).collect()));
            }
            StatementKind::StorageLive(_)
            | StatementKind::SetNone(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::Nop => {}
        }
    }

    /// The local whose frame storage `p` lies in, if it does not leave it.
    fn local_root(&self, p: &Place) -> Option<Local> {
        (p.global.is_none() && self.rel.first_crossing(&self.body.locals, p).1 == Crossing::None).then_some(p.local)
    }

    fn holders_of(&self, s: &Pts, root: Local) -> Vec<Local> {
        s.iter().filter(|(_, t)| t.contains(&Tgt::Local(root))).map(|(h, _)| *h).collect()
    }

    /// Transfer function of a terminator (calls); reports its events to `ev`.
    pub fn terminator(&self, s: &mut Pts, t: &TerminatorKind, ev: &mut dyn FnMut(Event)) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        let targets: Vec<Option<BTreeSet<Tgt>>> = args.iter().map(|a| self.operand_targets(s, a)).collect();
        for (i, t) in targets.iter().enumerate() {
            let Some(t) = t.as_ref().filter(|t| !t.is_empty()) else { continue };
            let uses = match callee {
                Callee::Fn(def) => self.summaries.uses_metadata(*def, i) != Some(false),
                // views and isolation checks of the context read the headers of the roots passed by link
                Callee::Spawn(_) => true,
                _ => false,
            };
            if uses {
                ev(Event::Uses(t.clone()));
            }
            let escape = match callee {
                Callee::Fn(def) => match self.summaries.retains(*def, i) {
                    Some(false) => None,
                    Some(true) => Some(Escape::Callee(Some(*def))),
                    None => Some(Escape::Callee(None)),
                },
                Callee::Indirect(_) => Some(Escape::Callee(None)),
                Callee::Spawn(_) => Some(Escape::Stored("a context".into())),
                Callee::Intrinsic { kind, .. } => match kind {
                    Intrinsic::Println | Intrinsic::Print | Intrinsic::Len | Intrinsic::Pop => None,
                    _ => Some(Escape::Stored(format!("the argument of `{}`", kind.name()))),
                },
            };
            if let Some(e) = escape {
                ev(Event::Escape(t.clone(), e));
            }
        }
        for a in args {
            if let Operand::Move(p) = a
                && let Some(h) = p.whole_local()
            {
                s.remove(&h);
            }
        }
        let dty = self.rel.place_ty(&self.body.locals, destination);
        let tg = dty.filter(|t| self.rel.has_links(*t)).map(|_| {
            let mut u: BTreeSet<Tgt> = [Tgt::Other].into();
            if !matches!(callee, Callee::Intrinsic { .. }) {
                for t in targets.iter().flatten() {
                    u.extend(t.iter().copied());
                }
            }
            u
        });
        self.assign_to(s, destination, tg, ev);
    }

    fn entry(&self) -> Pts {
        let mut s = Pts::new();
        for (i, p) in self.body.args().enumerate() {
            if self.holder(p) {
                s.insert(p, [Tgt::Param(i as u32)].into());
            }
        }
        s
    }

    fn block(&self, b: usize, s: &mut Pts, ev: &mut dyn FnMut(Event)) {
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(s, &st.kind, ev);
        }
        self.terminator(s, &bb.terminator.kind, ev);
    }

    /// The targets each holder may contain at some point of the body (the union of the converged states).
    pub fn all_targets(&self) -> Pts {
        let mut out = self.entry();
        let mut add = |s: &Pts| {
            for (h, t) in s {
                out.entry(*h).or_default().extend(t.iter().copied());
            }
        };
        for (b, s) in self.solve().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let bb = &self.body.blocks[b];
            for st in &bb.statements {
                self.statement(&mut s, &st.kind, &mut |_| {});
                add(&s);
            }
            self.terminator(&mut s, &bb.terminator.kind, &mut |_| {});
            add(&s);
        }
        out
    }

    /// The in-state of every block.
    fn solve(&self) -> Vec<Option<Pts>> {
        let join = |acc: &mut Pts, new: &Pts| {
            let mut changed = false;
            for (h, t) in new {
                let e = acc.entry(*h).or_default();
                for x in t {
                    changed |= e.insert(*x);
                }
            }
            changed
        };
        let transfer = |b: usize, s: &Pts| {
            let mut s = s.clone();
            self.block(b, &mut s, &mut |_| {});
            same_on_all_edges(self.body, b, Some(s))
        };
        forward(self.body, self.entry(), &join, &transfer)
    }

    /// Runs the analysis and reports every event of the converged solution (with the block it occurs in).
    pub fn run(&self, ev: &mut dyn FnMut(usize, Event)) {
        for (b, s) in self.solve().into_iter().enumerate() {
            if let Some(mut s) = s {
                self.block(b, &mut s, &mut |e| ev(b, e));
            }
        }
    }
}

/// The local whose whole value a move out of `p` takes: the local itself, or its payload (of an optional, which
/// leaves `none`, or of a fallible call's result, which is not used afterwards).
fn moved_holder(p: &Place) -> Option<Local> {
    (p.global.is_none() && p.projection.iter().all(|x| matches!(x, Projection::Payload))).then_some(p.local)
}
