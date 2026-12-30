//! Access checks (`A`) for held views (book: `hbc/links-views.md`, "Held views"; `concurrency.md`): inserted into
//! the lowered body before every read and write of a place that may lie in a root of a type on which some `lock`
//! block, match arm or context holds a view (the held-type set, [`HeldTypes::all`]). The target of a link may lie
//! inside a root of any type that stores it inline ([`HeldTypes::inline`]). Shared-mutable storage needs no check:
//! every access to it holds its lock ([`HeldTypes`]).
//!
//! A `lock` block on shared-mutable storage holds its lock, which is no view, so an arm that matches the binding of the
//! block is not known to it: an access through the binding is checked while the body holds a view
//! ([`Builder::may_break_arm`]).
//!
//! Views of contexts protect more than the root they are registered on (`docs/language-reference/src/concurrency.md`, "What a
//! context may use"): a context uses the whole subtree its root owns. For roots of the types contexts hold views
//! on ([`HeldTypes::contexts`]),
//!
//! - an access to a place reached from the root through owners and growable arrays (a heap object it owns) is also
//!   checked against the root itself (its *owning root*), and
//! - creating a link to such a place counts as an access (a read for `&`, a write for `&mut`): a link created while
//!   a task holds a view on the subtree could otherwise be used to reach the subtree later without passing the
//!   owning root.
//!
//! Intrinsics that modify the place they are given a link to (`push`, `pop`, `replace`, `swap`) write it. Moving out
//! of a place writes it too, and so does setting it to `none`, which ends every move out of an optional (taking its
//! value in a match, `else`, `?!`, a consuming `for`, an unpacking or a move call): a shared view on the optional
//! conflicts with that like with `o = none`.
//!
//! [`HeldTypes`]: super::HeldTypes
//! [`HeldTypes::all`]: super::HeldTypes::all
//! [`HeldTypes::inline`]: super::HeldTypes::inline
//! [`HeldTypes::contexts`]: super::HeldTypes::contexts

use super::Builder;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BasicBlock, Callee, Lent, Operand, Origin, Place, Projection, RtKind, RtOp, RtOpKind, Rvalue, Statement,
    StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::PTy;
use crate::passes::mir_build::cfg::successors;
use crate::passes::mir_build::open_views::{OpenView, step_views};

/// How a place is accessed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Access {
    Read,
    Write,
    /// a move out of the place, which writes it: it is left moved-out or, for an optional, `none`
    MoveOut,
}

impl Access {
    fn of(write: bool) -> Access {
        if write { Access::Write } else { Access::Read }
    }

    fn writes(self) -> bool {
        match self {
            Access::Read => false,
            Access::Write | Access::MoveOut => true,
        }
    }
}

/// The places an assignment's rvalue accesses, for access checks: an operand that moves out of a place writes it,
/// any other one reads it.
fn operand_accesses(rv: &Rvalue) -> Vec<(Place, Access)> {
    let ops: Vec<&Operand> = match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(o, _) | Rvalue::Some(o) | Rvalue::New(o) | Rvalue::Repeat(o, _) => {
            vec![o]
        }
        Rvalue::Binary(_, a, b) | Rvalue::UncheckedBinary(_, a, b) | Rvalue::Overflows(_, a, b) => vec![a, b],
        Rvalue::Aggregate(_, ops) => ops.iter().collect(),
        Rvalue::Len(p) | Rvalue::IsSome(p) | Rvalue::Discriminant(p) => return vec![(p.clone(), Access::Read)],
        _ => return vec![],
    };
    ops.into_iter().filter_map(operand_access).collect()
}

/// The place an operand accesses, and how. Moving out the payload of an optional (or a result) moves out the whole
/// value: it is left `none` (or used up), so the access is to the whole.
fn operand_access(o: &Operand) -> Option<(Place, Access)> {
    match o {
        Operand::Move(p) => match p.projection.split_last() {
            Some((Projection::Payload, whole)) => {
                Some((Place { projection: whole.to_vec(), ..p.clone() }, Access::MoveOut))
            }
            _ => Some((p.clone(), Access::MoveOut)),
        },
        Operand::Copy(p) => Some((p.clone(), Access::Read)),
        Operand::Const(_) => None,
    }
}

/// Whether a runtime operation only checks and panics: it writes no place of the program, runs no user code, and
/// takes or releases no lock, count, view or claim. An access check may be left out after one of these (see
/// `access_checks`); every other operation, including any added later, ends that.
fn is_pure_check(op: &RtOpKind) -> bool {
    match op {
        RtOpKind::CheckUnlinked { .. }
        | RtOpKind::CheckIsolated { .. }
        | RtOpKind::CheckBufferUnlinked { .. }
        | RtOpKind::CheckAccess { .. }
        | RtOpKind::CheckNotAncestor { .. }
        | RtOpKind::CheckBounds { .. }
        | RtOpKind::CheckNoLocksHeld
        | RtOpKind::CheckLockOrder { .. }
        | RtOpKind::CheckDistinctLocks { .. }
        | RtOpKind::FailAssumption { .. }
        | RtOpKind::FailUnreachable { .. } => true,
        RtOpKind::Retain { .. }
        | RtOpKind::Release { .. }
        | RtOpKind::Replace { .. }
        | RtOpKind::Expose { .. }
        | RtOpKind::EnterView { .. }
        | RtOpKind::ExitView { .. }
        | RtOpKind::SetParent { .. }
        | RtOpKind::AcquireLocks { .. }
        | RtOpKind::InnerMark { .. }
        | RtOpKind::InnerLock { .. } => false,
    }
}

/// The places a call writes through the links (or buffer places) it is given: the targets of `push`, `pop`,
/// `buffer_reserve` (which may move the element storage), `replace` and `swap`.
fn call_writes(callee: &Callee, args: &[Place]) -> Vec<Place> {
    match callee {
        Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, .. } => args.first().cloned().into_iter().collect(),
        Callee::Intrinsic { kind: Intrinsic::Replace, .. } => {
            args.first().map(|a| a.project(Projection::Deref)).into_iter().collect()
        }
        Callee::Intrinsic { kind: Intrinsic::Swap, .. } => args.iter().map(|a| a.project(Projection::Deref)).collect(),
        _ => vec![],
    }
}

/// The base of a place: its local or its global, without projections.
fn base_of(p: &Place) -> Place {
    Place { local: p.local, projection: Vec::new(), global: p.global }
}

/// The views of `lock` blocks and arms the body itself holds at the start of each block. Views follow the scopes of the
/// source, so every path to a block arrives with the same ones.
fn views_held(blocks: &[BasicBlock]) -> Vec<Vec<OpenView>> {
    let mut held = vec![None; blocks.len()];
    let mut work = vec![(0, Vec::new())];
    while let Some((b, views)) = work.pop() {
        if held[b].is_none() {
            let mut open = views.clone();
            held[b] = Some(views);
            blocks[b].statements.iter().for_each(|s| step_views(s, &mut open));
            work.extend(successors(&blocks[b].terminator.kind).map(|t| (t.0 as usize, open.clone())));
        }
    }
    held.into_iter().map(Option::unwrap_or_default).collect()
}

impl Builder<'_, '_> {
    /// The types of the base and of every dereferenced target on the way to `p` (implicit dereferences made
    /// explicit), with the place reached so far.
    fn path_types(&self, p: &Place) -> Vec<(Place, TyId)> {
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        let mut out = vec![(base_of(&p), self.tcx.base_ty(&self.body.locals, &p))];
        let mut cur = base_of(&p);
        for proj in &p.projection {
            cur = cur.project(proj.clone());
            if matches!(proj, Projection::Deref)
                && let PTy::Ty(t) = self.place_ty(&cur)
            {
                out.push((cur.clone(), t));
            }
        }
        out
    }

    /// The types that identify the storage roots of the elements `p` reaches through a growable array or a slice:
    /// at every dereference of one, the buffer's type `[T]` (its elements are a root of their own), or for a slice
    /// the element type `T` (it may point into a buffer or into a fixed array, of any value storing `T` inline).
    fn element_root_types(&self, p: &Place) -> Vec<TyId> {
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        let mut out = Vec::new();
        let mut cur = base_of(&p);
        for proj in &p.projection {
            if matches!(proj, Projection::Deref)
                && let PTy::Ty(base) = self.place_ty(&cur)
            {
                match self.kind(base) {
                    TyKind::Buffer(_) => out.push(base),
                    TyKind::Slice { elem, .. } => out.push(*elem),
                    _ => {}
                }
            }
            cur = cur.project(proj.clone());
        }
        out
    }

    /// Whether `p` is the binding of a `lock` block (or a context's parameter holding its view) or a place in the
    /// root the binding views: it dereferences the binding at most once, first, and crosses nothing after that. An
    /// access to such a place is made under the binding's own view; a place that crosses an owner, a growable
    /// array or another link from there lies in another root, which other views may hold.
    fn in_bound_root(&self, p: &Place) -> bool {
        if p.global.is_some() || !self.lock_bindings.contains(&p.local) {
            return false;
        }
        let own_deref = matches!(self.kind(self.body.local(p.local).ty), TyKind::Link { .. }) as usize;
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        !p.projection.iter().skip(own_deref).any(|q| matches!(q, Projection::Deref))
    }

    /// Whether an access to `p` may conflict with a held view: it may reach a root of a type in the held-type set,
    /// and not in the root viewed by the binding of a `lock` block ([`Self::in_bound_root`]). The base local or
    /// mutable global is such a root if its type is held (a `lock` block or an arm on a global holds a view on the
    /// global, which any function may access directly); the target of a link (or of an owner) may lie inside a root of any type
    /// that stores it inline, so it counts if one of those is held, and so do the elements of a growable array
    /// ([`Self::element_root_types`]) (a link to a field of a struct that a `lock`
    /// block or a running task views may have been taken before the view).
    ///
    /// `viewed`: whether the body itself holds a view here ([`views_held`]).
    fn needs_access_check(&self, p: &Place, viewed: bool) -> bool {
        if self.in_bound_root(p) {
            return viewed && self.may_break_arm(p);
        }
        // a shared-mutable variable is only initialized directly; every other access goes through a lock binding
        let sync = match p.global {
            Some(g) => self.tcx.typed.sync_statics.contains(&g),
            None => self.body.local(p.local).sync,
        };
        if sync && !p.has_deref() {
            return false;
        }
        let path = self.path_types(p);
        // an immutable global is never written, so no view on it can be broken: it is a root without views
        let named = match p.global {
            Some(g) => self.tcx.typed.mut_statics.contains(&g),
            None => self.body.local(p.local).name.is_some(),
        };
        let held = |i: usize, t: TyId| match i {
            0 => named && self.held.all.contains(&t),
            // a target: it may lie inside a root of any type that stores it inline
            _ => {
                self.held.all.contains(&t) || self.held.inline.contains(&t) || matches!(self.kind(t), TyKind::Param { .. })
            }
        };
        path.iter().enumerate().any(|(i, (_, t))| held(i, *t) || ((i > 0 || named) && self.stores_matched(*t)))
            || self.element_root_types(p).into_iter().any(|t| held(1, t))
    }

    /// Whether an access to `p`, in the root of the binding of a `lock` block, may conflict with the view of an arm
    /// inside of the block. A binding that lends its own view ([`Body::lenders`]) excludes that: the arm's view would
    /// have conflicted with it. The bindings of blocks on shared-mutable storage have no view.
    ///
    /// Such an arm is always one of the same body: no other function can hold a view on the storage while this one
    /// runs, since it would hold the lock. And the arm depends on the matched value only, so an access conflicts if
    /// the two overlap: the accessed value stores the matched one, or is a part of it. In `if some(x) = &mut s.a`,
    /// the block may still write `s.b`, unless `s.b` stores a value of a type that is matched too.
    ///
    /// [`Body::lenders`]: crate::datastructures::ir::mir::Body::lenders
    fn may_break_arm(&self, p: &Place) -> bool {
        !self.body.lenders.contains_key(&p.local)
            && (self.stores_matched(self.place_ty_id(p)) || self.lies_in_matched(p))
    }

    /// Whether `p` is a part of a value of a type that an arm with in-place bindings matches.
    fn lies_in_matched(&self, p: &Place) -> bool {
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        (0..p.projection.len()).any(|n| {
            let around = Place { projection: p.projection[..n].to_vec(), ..p.clone() };
            matches!(self.place_ty(&around), PTy::Ty(t) if self.held.matched.contains(&t))
        })
    }

    /// Whether a value of the type stores a value that an arm with in-place bindings may hold a view of (D121):
    /// inline, or in heap storage it owns. A write to the field or element that holds the matched value — or to
    /// anything around it — changes what the bindings of the arm denote (`m.slot = none` under `some(e) = &m.slot`
    /// leaves `e` without a payload); the access check is what finds the view of the arm.
    fn stores_matched(&self, ty: TyId) -> bool {
        let matched = |k: &TyKind| self.held.matched.iter().any(|m| self.tcx.kind(*m) == k);
        !self.held.matched.is_empty() && self.tcx.reaches(ty, true, &matched)
    }

    /// The owning root of `p` if it is another root than `p`'s own and contexts hold views on roots of its type: the
    /// place up to the last dereferenced link (or the local), from which `p` is reached through owners and growable
    /// arrays only.
    fn owning_root(&self, p: &Place) -> Option<Place> {
        if p.global.is_some() || self.held.contexts.is_empty() || self.lock_bindings.contains(&p.local) {
            return None;
        }
        let e = self.tcx.explicit_derefs(&self.body.locals, p);
        let mut owning = Place::local(e.local);
        let mut through_owner = false;
        let mut cur = Place::local(e.local);
        for proj in &e.projection {
            if matches!(proj, Projection::Deref) {
                match self.place_kind(&cur) {
                    Some(TyKind::Owner { .. } | TyKind::Buffer(_)) => through_owner = true,
                    Some(TyKind::Optional(t)) if matches!(self.kind(*t), TyKind::Owner { .. }) => through_owner = true,
                    _ => {
                        owning = cur.project(Projection::Deref);
                        through_owner = false;
                    }
                }
            }
            cur = cur.project(proj.clone());
        }
        let ty = match self.place_ty(&owning) {
            PTy::Ty(t) => t,
            _ => return None,
        };
        (through_owner && self.held.contexts.contains(&ty)).then_some(owning)
    }

    /// The access check of `p` at `origin`, if one is needed.
    fn access_check(&mut self, p: Place, how: Access, viewed: bool, origin: Origin) -> Option<Statement> {
        let write = how.writes();
        if !self.needs_access_check(&p, viewed) {
            return None;
        }
        self.origin = origin;
        let what = match how {
            Access::Read => "read of",
            Access::Write => "write to",
            Access::MoveOut => "move out of",
        };
        let id = self.site_on(RtKind::AccessCheck, &format!("access check: {what} {{}} while a view may be held"), &p);
        let kind = RtOpKind::CheckAccess { place: p, write, moves: how == Access::MoveOut, lent: Lent::No };
        Some(Statement { kind: StatementKind::Rt(RtOp { id, kind, test: None }), origin })
    }

    /// The checks of an access to `p`: of its root and of its owning root (see the module documentation).
    fn access_checks_of(&mut self, p: &Place, how: Access, viewed: bool, origin: Origin, out: &mut Vec<Statement>) {
        if let Some(q) = self.owning_root(p) {
            out.extend(self.access_check(q, how, viewed, origin));
        }
        out.extend(self.access_check(p.clone(), how, viewed, origin));
    }

    /// Whether creating a link to `p` counts as an access: `p` lies in a root (or the subtree of a root) of a type
    /// contexts hold views on. (Links to shared-mutable storage are not accesses: using them needs the lock.)
    fn link_is_access(&self, p: &Place) -> bool {
        if self.held.contexts.is_empty() || self.lock_bindings.contains(&p.local) || p.global.is_some() {
            return false;
        }
        if matches!(self.place_kind(p), Some(TyKind::Sync { .. })) {
            return false;
        }
        self.owning_root(p).is_some() || self.path_types(p).last().is_some_and(|(_, t)| self.held.contexts.contains(t))
    }

    /// Whether destroying a value of the type may run a destructor, which could change what the place it is
    /// destroyed from names or start an access of its own. A type whose destruction this cannot see through (a type
    /// parameter, a function value, a future, an ext or tuple value, an owning raw pointer) counts as running one.
    fn runs_destructor(&self, ty: TyId) -> bool {
        self.tcx.reaches(ty, true, &|k| match k {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.tcx.typed.destructor(*def).is_some(),
            TyKind::Param { .. }
            | TyKind::Fn(_)
            | TyKind::Future(_)
            | TyKind::Ext { .. }
            | TyKind::Tuple(_)
            | TyKind::Raw { own: true, .. }
            | TyKind::IntVar(_)
            | TyKind::FloatVar(_)
            | TyKind::Error => true,
            TyKind::Unit
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::EnumSet(_)
            | TyKind::Result { .. }
            | TyKind::Array { .. }
            | TyKind::Optional(_)
            | TyKind::Owner { .. }
            | TyKind::Buffer(_)
            | TyKind::Link { .. }
            | TyKind::Slice { .. }
            | TyKind::Raw { own: false, .. }
            | TyKind::Sync { .. }
            | TyKind::Never => false,
        })
    }

    /// The places a statement accesses, each with how: for an assignment the operands (reads, or moves out), then the
    /// destination, then the place a link is created to; the place a statement sets to `none` (the second half of
    /// taking an optional's value: every move out of an optional ends so) or destroys.
    fn statement_accesses(&self, kind: &StatementKind) -> Vec<(Place, Access)> {
        match kind {
            StatementKind::Assign(dest, rv) => {
                let mut accesses = operand_accesses(rv);
                accesses.push((dest.clone(), Access::Write));
                if let Rvalue::Link { mutable, place } | Rvalue::SliceOf { mutable, place, .. } = rv
                    && self.link_is_access(place)
                {
                    accesses.push((place.clone(), Access::of(*mutable)));
                }
                accesses
            }
            StatementKind::SetNone(p) | StatementKind::Drop(p) => vec![(p.clone(), Access::Write)],
            // The destruction of variables at the end of their scope (`scopes.rs`) conflicts with no view: views are
            // lexical, so every arm and `lock` block on a variable has ended before its scope ends; a task that
            // could still use it (a future outliving the variable it links to) and moving an owner whose target is
            // locked are compile errors; and heap storage that a callee destroys while a view is held on it fails
            // the callee's lifetime check (`L`).
            StatementKind::DestroyGroup { .. } => Vec::new(),
            // (no place of the program is accessed: storage markers, and statements that later passes insert)
            StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. }
            | StatementKind::ReleaseInner { .. }
            | StatementKind::Nop => Vec::new(),
        }
    }

    /// Inserts the access checks into the lowered body: before assignments (reads, then the write, then the place
    /// a link is created to) and before calls (the arguments, then what the call writes).
    pub(super) fn access_checks(&mut self) {
        let mut blocks = std::mem::take(&mut self.body.blocks);
        let held = views_held(&blocks);
        for (bb, mut open) in blocks.iter_mut().zip(held) {
            let mut stmts = Vec::new();
            // the place the last statement destroyed, if that ran no destructor: an assignment that overwrites it
            // right after needs no check of its own (the destruction was checked, and nothing ran in between but pure
            // checks, such as the ownership check of the new value, [`is_pure_check`]; if one of them panics, the
            // store does not happen)
            let mut freed: Option<Place> = None;
            for s in std::mem::take(&mut bb.statements) {
                for (p, how) in self.statement_accesses(&s.kind) {
                    let overwrite = matches!(&s.kind, StatementKind::Assign(dest, _) if *dest == p);
                    if !(overwrite && freed.as_ref() == Some(&p)) {
                        self.access_checks_of(&p, how, !open.is_empty(), s.origin, &mut stmts);
                    }
                }
                freed = match &s.kind {
                    StatementKind::Drop(p) if !self.runs_destructor(self.place_ty_id(p)) => Some(p.clone()),
                    StatementKind::Rt(op) if is_pure_check(&op.kind) => freed,
                    _ => None,
                };
                step_views(&s, &mut open);
                stmts.push(s);
            }
            if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
                let places: Vec<Place> = args.iter().filter_map(|a| a.place()).cloned().collect();
                let origin = bb.terminator.origin;
                for (p, how) in args.iter().filter_map(operand_access) {
                    self.access_checks_of(&p, how, !open.is_empty(), origin, &mut stmts);
                }
                for p in call_writes(callee, &places) {
                    self.access_checks_of(&p, Access::Write, !open.is_empty(), origin, &mut stmts);
                }
            }
            bb.statements = stmts;
        }
        self.body.blocks = blocks;
    }
}
