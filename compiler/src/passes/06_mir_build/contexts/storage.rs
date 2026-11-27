//! The storage rules for concurrency, checked on the HIR after context lifting
//! (`docs/language-reference/src/concurrency.md`):
//!
//! - **Shared-mutable storage** holds no links to storage that is not shared-mutable (isolation of `smu` storage,
//!   `concurrency-design.md` §4 (b)): any thread may read such a link under the lock and would reach storage that no
//!   view protects.
//! - **Promises are held along the spawn tree**: shared-mutable storage and global variables hold no promises. A
//!   promise taken out of shared storage could be joined by any thread, so two contexts could each wait for the
//!   other (a join cycle, which no lock-based deadlock check sees). Without such storage a promise is only ever held
//!   by the code that started its context or by code it was moved to along calls, returns and captures.

use std::collections::HashSet;

use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

const WHY_PROMISE_HOLDING: &str = "a promise taken from shared storage could be joined by any thread, so contexts \
                                   could wait for each other";
const HINT_PROMISE_HOLDING: &str = "keep promises in local variables, owned objects, parameters and results";

/// The storage rules: shared-mutable storage holds no links to other storage and no promises, for every `smu`
/// variable and global and every `&smu T` / `*smu T` in the program; global variables hold no promises.
pub(super) fn smu_storage_rule(tcx: &TyCx) -> Vec<Diag> {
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
                    .hint("store owners or values, or links to other shared-mutable storage (`&smu T`)"),
            );
        }
        if tcx.stores_promises(ty) {
            let msg = format!("shared-mutable storage of type `{ts}` cannot hold promises");
            out.push(promise_holding(module, span, msg));
        }
    };
    let mut defs: Vec<_> = tcx.typed.bodies.keys().copied().collect();
    defs.sort();
    for d in defs {
        let body = &tcx.typed.bodies[&d];
        let module = def_module(tcx.program, d);
        for l in body.locals.iter().filter(|l| l.smu) {
            check(l.ty, module, l.span, &mut out);
        }
        for e in &body.exprs {
            if let Some(inner) = smu_target(tcx, e.ty) {
                check(inner, module, e.span, &mut out);
            }
        }
    }
    let mut statics: Vec<_> = tcx.typed.statics.keys().copied().collect();
    statics.sort();
    for d in statics {
        let (ty, module, span) = (tcx.static_ty(d), def_module(tcx.program, d), tcx.program.def(d).span);
        if tcx.typed.smu_statics.contains(&d) {
            check(ty, module, span, &mut out);
        } else if tcx.stores_promises(ty) {
            let msg = format!("a global variable of type `{}` cannot hold promises", tcx.ty_str(ty));
            out.push(promise_holding(module, span, msg));
        }
    }
    out
}

/// The error for storage at `span` that cannot hold promises.
fn promise_holding(module: ModuleId, span: Span, msg: String) -> Diag {
    Diag::error(module, span, msg).note(WHY_PROMISE_HOLDING).hint(HINT_PROMISE_HOLDING)
}

/// `T` for a link or owner type `&smu T` / `*smu T`.
fn smu_target(tcx: &TyCx, ty: TyId) -> Option<TyId> {
    match tcx.kind(ty) {
        TyKind::Link { target, .. } | TyKind::Owner { target, .. } => match tcx.kind(*target) {
            TyKind::Smu(inner) => Some(*inner),
            _ => None,
        },
        _ => None,
    }
}
