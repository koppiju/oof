//! Access checks (`A`) for held views (book: `hbc/links-views.md`, "Held views"; `concurrency.md`): inserted into
//! the lowered body before every read and write of a place that may lie in a root of a type on which some `lock`
//! block holds a view, or that is shared-mutable storage (the held-type set, [`HeldTypes::all`]).
//!
//! Intrinsics that modify the place they are given a link to (`push`, `pop`, `replace`, `swap`) write it.
//!
//! [`HeldTypes::all`]: super::HeldTypes::all

use super::Builder;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Callee, Origin, Place, Projection, RtKind, RtOp, RtOpKind, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::TyId;
use crate::passes::mir_build::PTy;

/// The places an assignment's rvalue reads, for access checks.
fn reads(rv: &Rvalue) -> Vec<Place> {
    match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(o, _) | Rvalue::Some(o) | Rvalue::New(o) | Rvalue::Repeat(o, _) => {
            o.place().into_iter().cloned().collect()
        }
        Rvalue::Binary(_, a, b) => a.place().into_iter().chain(b.place()).cloned().collect(),
        Rvalue::Aggregate(_, ops) => ops.iter().filter_map(|o| o.place()).cloned().collect(),
        Rvalue::Len(p) | Rvalue::IsSome(p) | Rvalue::Discriminant(p) => vec![p.clone()],
        _ => vec![],
    }
}

/// The places a call writes through the links (or buffer places) it is given: the targets of `push`, `pop`,
/// `replace` and `swap`.
fn call_writes(callee: &Callee, args: &[Place]) -> Vec<Place> {
    match callee {
        Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. } => args.first().cloned().into_iter().collect(),
        Callee::Intrinsic { kind: Intrinsic::Replace, .. } => {
            args.first().map(|a| a.project(Projection::Deref)).into_iter().collect()
        }
        Callee::Intrinsic { kind: Intrinsic::Swap, .. } => args.iter().map(|a| a.project(Projection::Deref)).collect(),
        _ => vec![],
    }
}

impl Builder<'_, '_> {
    /// The types of the base and of every dereferenced target on the way to `p` (implicit dereferences made
    /// explicit), with the place reached so far.
    fn path_types(&self, p: &Place) -> Vec<(Place, TyId)> {
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        let mut out = vec![(Place::local(p.local), self.body.local(p.local).ty)];
        let mut cur = Place::local(p.local);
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

    /// Whether an access to `p` may conflict with a held view: it may reach a root of a type in the held-type set,
    /// and not through the binding of a `lock` block.
    fn needs_access_check(&self, p: &Place) -> bool {
        if p.global.is_some() || self.lock_bindings.contains(&p.local) {
            return false;
        }
        // a shared-mutable variable is only initialized directly; every other access goes through a lock binding
        if self.body.local(p.local).smu && !p.has_deref() {
            return false;
        }
        let path = self.path_types(p);
        let named = self.body.local(p.local).name.is_some();
        path.iter().enumerate().any(|(i, (_, t))| (i > 0 || named) && self.held.all.contains(t))
    }

    /// The access check of `p` at `origin`, if one is needed.
    fn access_check(&mut self, p: Place, write: bool, origin: Origin) -> Option<Statement> {
        if !self.needs_access_check(&p) {
            return None;
        }
        self.origin = origin;
        let what = if write { "write to" } else { "read of" };
        let desc = format!("access check: {what} `{}` while a view may be held", self.desc(&p));
        let id = self.site(RtKind::AccessCheck, desc);
        Some(Statement { kind: StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckAccess { place: p, write } }), origin })
    }

    /// Inserts the access checks into the lowered body: before assignments (reads, then the write) and before calls
    /// (the arguments, then what the call writes).
    pub(super) fn access_checks(&mut self) {
        let mut blocks = std::mem::take(&mut self.body.blocks);
        for bb in &mut blocks {
            let mut stmts = Vec::new();
            for s in std::mem::take(&mut bb.statements) {
                if let StatementKind::Assign(dest, rv) = &s.kind {
                    let mut accesses: Vec<(Place, bool)> = reads(rv).into_iter().map(|p| (p, false)).collect();
                    accesses.push((dest.clone(), true));
                    for (p, write) in accesses {
                        stmts.extend(self.access_check(p, write, s.origin));
                    }
                }
                stmts.push(s);
            }
            if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
                let places: Vec<Place> = args.iter().filter_map(|a| a.place()).cloned().collect();
                let origin = bb.terminator.origin;
                for p in &places {
                    stmts.extend(self.access_check(p.clone(), false, origin));
                }
                for p in call_writes(callee, &places) {
                    stmts.extend(self.access_check(p, true, origin));
                }
            }
            bb.statements = stmts;
        }
        self.body.blocks = blocks;
    }
}
