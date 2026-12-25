//! The storage rules for concurrency, checked on the HIR after context lifting
//! (`docs/language-reference/src/concurrency.md`):
//!
//! - **Shared-mutable storage** holds no links to storage that is not shared-mutable (isolation of `sync` storage,
//!   `concurrency-design.md` §4 (b)): any thread may read such a link under the lock and would reach storage that no
//!   view protects.
//! - **Futures are held along the spawn tree**: shared-mutable storage and global variables hold no futures. A
//!   future taken out of shared storage could be joined by any thread, so two contexts could each wait for the
//!   other (a join cycle, which no lock-based deadlock check sees). Without such storage a future is only ever held
//!   by the code that started its context or by code it was moved to along calls, returns and captures.

use std::collections::HashSet;

use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

const WHY_FUTURE_HOLDING: &str = "a future taken from shared storage could be joined by any thread, so tasks \
                                   could wait for each other";
const HINT_FUTURE_HOLDING: &str = "keep futures in local variables, owned objects, parameters and results";

/// The storage rules: shared-mutable storage holds no links to other storage and no futures, for every `sync`
/// variable and global and every `&sync T` / `*sync T` in the program; global variables hold no futures.
pub(super) fn sync_storage_rule(tcx: &TyCx) -> Vec<Diag> {
    let mut checked: HashSet<TyId> = HashSet::new();
    let mut out = Vec::new();
    let mut check = |ty: TyId, module: ModuleId, span: Span, out: &mut Vec<Diag>| {
        if !checked.insert(ty) {
            return;
        }
        let ts = tcx.ty_str(ty);
        if tcx.stores_plain_links(ty) {
            let msg = format!("shared-mutable storage of type `{ts}` cannot hold links");
            out.push(
                Diag::error(module, span, msg)
                    .note("any thread could follow a link stored in shared-mutable storage")
                    .hint("store owners or values, or links to other shared storage (`&sync T`, `&mut sync T`)"),
            );
        }
        if tcx.stores_futures(ty) {
            let msg = format!("shared-mutable storage of type `{ts}` cannot hold futures");
            out.push(future_holding(module, span, msg));
        }
    };
    let mut defs: Vec<_> = tcx.typed.bodies.keys().copied().collect();
    defs.sort();
    for d in defs {
        let body = &tcx.typed.bodies[&d];
        let module = def_module(tcx.program, d);
        for l in body.locals.iter().filter(|l| l.sync) {
            check(l.ty, module, l.span, &mut out);
        }
        for e in &body.exprs {
            if let Some(inner) = sync_target(tcx, e.ty) {
                check(inner, module, e.span, &mut out);
            }
        }
    }
    let mut statics: Vec<_> = tcx.typed.statics.keys().copied().collect();
    statics.sort();
    for d in statics {
        let (ty, module, span) = (tcx.static_ty(d), def_module(tcx.program, d), tcx.program.def(d).span);
        if tcx.typed.sync_statics.contains(&d) {
            check(ty, module, span, &mut out);
        } else if tcx.stores_futures(ty) {
            let msg = format!("a global variable of type `{}` cannot hold futures", tcx.ty_str(ty));
            out.push(future_holding(module, span, msg));
        }
    }
    out
}

/// The error for storage at `span` that cannot hold futures.
fn future_holding(module: ModuleId, span: Span, msg: String) -> Diag {
    Diag::error(module, span, msg).note(WHY_FUTURE_HOLDING).hint(HINT_FUTURE_HOLDING)
}

/// `T` for a link or owner type `&sync T` / `*sync T`.
fn sync_target(tcx: &TyCx, ty: TyId) -> Option<TyId> {
    match tcx.kind(ty) {
        TyKind::Link { target, .. } | TyKind::Owner { target, .. } => match tcx.kind(*target) {
            TyKind::Sync { inner, .. } => Some(*inner),
            _ => None,
        },
        _ => None,
    }
}
