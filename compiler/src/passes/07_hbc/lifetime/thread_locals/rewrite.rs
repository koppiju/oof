//! Mechanical rewriting of a body: every place and every local it names.
//!
//! The matches are exhaustive on purpose (no wildcard arms): a new statement, operation or terminator of the MIR
//! does not compile until it is listed here, so the rewritten bodies cannot silently keep a stale local.

use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, FieldAvailability, Lent, Local, Operand, PartialMember, Place, Projection,
    RtOpKind, Rvalue, StatementKind, TerminatorKind,
};

/// A rewriting of the places of a body and of the locals it names outside of places.
pub(super) struct Rewrite<'f> {
    /// applied to every place (operands, destinations, the places of runtime operations)
    pub place: &'f mut dyn FnMut(&mut Place),
    /// applied to every local named outside of a place (storage markers, drop flags, lending flags)
    pub local: &'f mut dyn FnMut(&mut Local),
}

impl Rewrite<'_> {
    /// Rewrites the blocks of `body` and the sets of locals it carries.
    pub(super) fn body(&mut self, body: &mut Body) {
        for bb in &mut body.blocks {
            self.block(bb);
        }
        let Body {
            owner: _,
            locals: _,
            arg_count: _,
            blocks: _,
            span: _,
            uncounted_roots,
            uncounted_links,
            unpacked,
            in_place,
            guard_links,
            loop_sequences,
            sync_bindings,
            lock_links,
            lenders,
            lending_flags,
            locks,
            pinned,
            operation_spans: _,
            loop_heads: _,
            measures,
            measured_loops: _,
            measured_calls: _,
        } = body;
        for set in [uncounted_roots, uncounted_links, unpacked, in_place] {
            *set = std::mem::take(set).into_iter().map(|l| self.mapped(l)).collect();
        }
        *loop_sequences = std::mem::take(loop_sequences).into_iter().map(|(l, seq)| (self.mapped(l), seq)).collect();
        for places in [sync_bindings, lock_links] {
            *places = std::mem::take(places)
                .into_iter()
                .map(|(l, mut p)| {
                    (self.place)(&mut p);
                    (self.mapped(l), p)
                })
                .collect();
        }
        *guard_links = std::mem::take(guard_links).into_iter().map(|(l, at)| (self.mapped(l), at)).collect();
        *lenders = std::mem::take(lenders).into_iter().map(|(l, id)| (self.mapped(l), id)).collect();
        lending_flags.iter_mut().for_each(|l| (self.local)(l));
        locks.atomic = std::mem::take(&mut locks.atomic).into_iter().map(|(l, a)| (self.mapped(l), a)).collect();
        locks.erased.values_mut().flatten().for_each(|p| (self.place)(p));
        pinned.iter_mut().for_each(|w| (self.local)(&mut w.pin));
        measures.iter_mut().flat_map(|m| &mut m.temps).for_each(|l| (self.local)(l));
    }

    fn mapped(&mut self, mut l: Local) -> Local {
        (self.local)(&mut l);
        l
    }

    fn block(&mut self, bb: &mut BasicBlock) {
        for st in &mut bb.statements {
            self.statement(&mut st.kind);
        }
        self.terminator(&mut bb.terminator.kind);
    }

    fn operand(&mut self, o: &mut Operand) {
        match o {
            Operand::Copy(p) | Operand::Move(p) => (self.place)(p),
            Operand::Const(_) => {}
        }
    }

    fn lent(&mut self, lent: &mut Lent) {
        match lent {
            Lent::IfLent(flag) => (self.local)(flag),
            Lent::No | Lent::Yes => {}
        }
    }

    fn statement(&mut self, st: &mut StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                (self.place)(dest);
                self.rvalue(rv);
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => (self.local)(l),
            StatementKind::SetNone(p) | StatementKind::Drop(p) | StatementKind::EmptyObligation(p) => (self.place)(p),
            StatementKind::DestroyGroup { places, partial, check: _ } => {
                places.iter_mut().for_each(|p| (self.place)(p));
                for (_, member) in partial {
                    match member {
                        PartialMember::Destructor(fields) => {
                            for field in fields {
                                match field {
                                    FieldAvailability::Flags(flags) => flags.iter_mut().for_each(|l| (self.local)(l)),
                                    FieldAvailability::Available | FieldAvailability::MovedOut => {}
                                }
                            }
                        }
                        PartialMember::Elements(count) => (self.local)(count),
                        PartialMember::Shell | PartialMember::Storage | PartialMember::Block(_) => {}
                    }
                }
            }
            StatementKind::Rt(op) => {
                self.rt(&mut op.kind);
                if let Some(test) = &mut op.test {
                    (self.place)(test);
                }
            }
            StatementKind::ReleaseLocks { targets } => targets.iter_mut().for_each(|(p, _)| (self.place)(p)),
            StatementKind::ReleaseInner { root, .. } => (self.place)(root),
            StatementKind::OverwriteEnd(places) => places.iter_mut().for_each(|p| (self.place)(p)),
            // static obligations are proven and removed before the lifetime analyses run; a condition names its
            // places inside terms, which this rewriting does not enter
            StatementKind::CondObligation(_) => *st = StatementKind::Nop,
            StatementKind::Nop => {}
        }
    }

    fn rvalue(&mut self, rv: &mut Rvalue) {
        match rv {
            Rvalue::Use(o)
            | Rvalue::Unary(_, o)
            | Rvalue::Cast(o, _)
            | Rvalue::Some(o)
            | Rvalue::New(o)
            | Rvalue::Repeat(o, _)
            | Rvalue::Failure(o, _) => self.operand(o),
            Rvalue::Binary(_, a, b) | Rvalue::UncheckedBinary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                self.operand(a);
                self.operand(b);
            }
            Rvalue::Aggregate(_, ops) => ops.iter_mut().for_each(|o| self.operand(o)),
            Rvalue::Link { mutable: _, place }
            | Rvalue::RawAddr { mutable: _, place }
            | Rvalue::Len(place)
            | Rvalue::IsSome(place)
            | Rvalue::Discriminant(place) => (self.place)(place),
            Rvalue::SliceOf { mutable: _, place, lo, hi, checked: _ } => {
                (self.place)(place);
                self.operand(lo);
                if let Some(hi) = hi {
                    self.operand(hi);
                }
            }
            Rvalue::NewBuffer | Rvalue::SizeOf(_) => {}
        }
    }

    fn rt(&mut self, op: &mut RtOpKind) {
        match op {
            RtOpKind::Retain { link } | RtOpKind::Release { link } => (self.place)(link),
            RtOpKind::Replace { new, old } => {
                (self.place)(new);
                (self.place)(old);
            }
            RtOpKind::Expose { link, pointer } => {
                (self.place)(link);
                (self.place)(pointer);
            }
            RtOpKind::CheckUnlinked { place }
            | RtOpKind::CheckIsolated { place }
            | RtOpKind::ExitView { place, mutable: _, holder: _ } => (self.place)(place),
            RtOpKind::EnterView { place, part, mutable: _, holder: _ } => {
                [place].into_iter().chain(part).for_each(|p| (self.place)(p));
            }
            RtOpKind::CheckBufferUnlinked { buffer } => (self.place)(buffer),
            RtOpKind::CheckNotFrozen { place } => (self.place)(place),
            RtOpKind::CheckAccess { place, part, lent, .. } => {
                [place].into_iter().chain(part).for_each(|p| (self.place)(p));
                self.lent(lent);
            }
            RtOpKind::SetParent { owner, parent_place } => {
                (self.place)(owner);
                if let Some(p) = parent_place {
                    (self.place)(p);
                }
            }
            RtOpKind::CheckNotAncestor { owner, destination } => {
                (self.place)(owner);
                (self.place)(destination);
            }
            RtOpKind::CheckBounds { index: a, len: b } | RtOpKind::CheckMeasure { new: a, old: b } => {
                self.operand(a);
                self.operand(b);
            }
            RtOpKind::AcquireLocks { targets } => targets.iter_mut().for_each(|(p, _)| (self.place)(p)),
            RtOpKind::InnerMark { root, place, .. } => {
                (self.place)(root);
                (self.place)(place);
            }
            RtOpKind::InnerLock { root, targets, .. } => {
                (self.place)(root);
                targets.iter_mut().for_each(|t| (self.place)(&mut t.place));
            }
            RtOpKind::CheckLockOrder { targets } => targets.iter_mut().for_each(|p| (self.place)(p)),
            RtOpKind::CheckOpenedRoot { opened, beside } => {
                beside.iter_mut().chain([opened]).for_each(|p| (self.place)(p))
            }
            RtOpKind::CheckOpenedElement { opened, beside, indices } => {
                (self.place)(opened);
                (self.place)(beside);
                if let Some((a, b)) = indices {
                    self.operand(a);
                    self.operand(b);
                }
            }
            RtOpKind::CheckDistinctLocks { pairs } => pairs.iter_mut().for_each(|(a, b)| {
                (self.place)(a);
                (self.place)(b);
            }),
            RtOpKind::FailAssumption { cond, .. } | RtOpKind::FailPrecondition { cond, .. } => (self.local)(cond),
            RtOpKind::CheckNoLocksHeld | RtOpKind::FailUnreachable { .. } => {}
        }
    }

    fn terminator(&mut self, t: &mut TerminatorKind) {
        match t {
            TerminatorKind::If { cond: o, then: _, else_: _ }
            | TerminatorKind::Switch { value: o, targets: _, otherwise: _ }
            | TerminatorKind::PanicError { error: o, text: None, .. } => self.operand(o),
            TerminatorKind::PanicError { error, text: Some(text), .. } => {
                self.operand(error);
                self.operand(text);
            }
            TerminatorKind::Call { callee, args, destination, target: _, lent } => {
                match callee {
                    Callee::Indirect(o) => self.operand(o),
                    Callee::Fn(_) | Callee::Intrinsic { kind: _, site: _ } | Callee::Spawn(_) => {}
                }
                args.iter_mut().for_each(|o| self.operand(o));
                (self.place)(destination);
                lent.iter_mut().for_each(|l| self.lent(l));
            }
            TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Panic(_) | TerminatorKind::Unreachable => {}
        }
    }
}

/// Renumbers the locals of `body` with `map`: in places (bases and index projections) and everywhere else.
pub(super) fn renumber(body: &mut Body, map: &dyn Fn(Local) -> Local) {
    let mut place = |p: &mut Place| {
        if p.global.is_none() {
            p.local = map(p.local);
        }
        for step in &mut p.projection {
            match step {
                Projection::Index(l) => *l = map(*l),
                Projection::Field(_)
                | Projection::ConstIndex(_)
                | Projection::Deref
                | Projection::Payload
                | Projection::ErrorValue
                | Projection::Downcast(_) => {}
            }
        }
    };
    let mut local = |l: &mut Local| *l = map(*l);
    Rewrite { place: &mut place, local: &mut local }.body(body);
}

/// Makes every jump to `from` a jump to `to`.
pub(super) fn retarget(body: &mut Body, from: BlockId, to: BlockId) {
    let jump = |b: &mut BlockId| {
        if *b == from {
            *b = to;
        }
    };
    for bb in &mut body.blocks {
        match &mut bb.terminator.kind {
            TerminatorKind::Goto(b) => jump(b),
            TerminatorKind::If { cond: _, then, else_ } => {
                jump(then);
                jump(else_);
            }
            TerminatorKind::Switch { value: _, targets, otherwise } => {
                targets.iter_mut().for_each(|(_, b)| jump(b));
                jump(otherwise);
            }
            TerminatorKind::Call { callee: _, args: _, destination: _, target, lent: _ } => jump(target),
            TerminatorKind::Return
            | TerminatorKind::Panic(_)
            | TerminatorKind::PanicError { .. }
            | TerminatorKind::Unreachable => {}
        }
    }
    for w in &mut body.pinned {
        jump(&mut w.first);
        jump(&mut w.last);
    }
}
