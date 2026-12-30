//! Drop elaboration (phase 3 of MIR construction): definite-initialization analysis, its diagnostics, and the
//! elaboration of the unelaborated drops emitted by lowering.
//!
//! **Input:** a lowered body with unelaborated `DestroyGroup { check: None }`s (scope exits) and `Drop` markers
//! (overwrites). **Output:** the body with every drop elaborated, and the diagnostics.
//!
//! **Steps** (see [`elaborate`]):
//! 1. move paths ([`move_paths`]): the statically tracked places of the body;
//! 2. the definite-initialization analysis ([`dataflow`]): maybe-initialized, maybe-uninitialized and
//!    maybe-moved per move path, at the entry of every block;
//! 3. one pass over the reachable code: diagnostics for uses of uninitialized or moved places and second
//!    assignments to immutable variables ([`diagnostics`]), a drop plan for every drop site ([`plan`]), and errors
//!    for the implicit destruction of values of linear types at drop sites, or emptiness obligations for growable
//!    arrays of linear elements ([`linearity`]); drop plans:
//!    members that are definitely initialized are destroyed together, partially moved values field by field (after
//!    their user destructor, told which fields are available; as a whole if that destructor may unpack them), owners
//!    whose target has been (partially) moved out as shells (only the target's storage is freed), maybe-initialized
//!    members under a drop flag (a `u1` local that mirrors the path's state at run time);
//! 4. rewriting ([`rewrite`]): plans become statements and conditional blocks, flags are kept up to date and
//!    initialized on entry (set for the paths of parameters), scope-exit groups and overwrites get their lifetime
//!    check `L` (book: `hbc/destruction.md`, "The protocol"); the frame storage of every local with a header is
//!    checked when its scope ends, whatever parts of its value remain.

mod dataflow;
mod diagnostics;
mod leak;
mod linearity;
mod move_checks;
mod move_paths;
mod plan;
mod rewrite;

use std::collections::BTreeSet;

use self::dataflow::Analysis;
use self::leak::Flow;
use self::diagnostics::UseChecker;
use self::linearity::LinearityChecker;
pub(super) use self::linearity::linear_part;
use self::move_paths::Paths;
use self::plan::{Copies, Plan};
use self::rewrite::Rewriter;
use super::{Sites, TyCx, reachable};
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::mir::{
    BasicBlock, Body, Const, ErrorRelease, Local, LocalDecl, Operand, Origin, PartialMember, Place, RETURN_PLACE, Rvalue,
    Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

/// Whether the statement makes the function fail: it assigns a failure to the return place, and the scope exits
/// that follow leave the function with the error.
fn assigns_failure(st: &StatementKind) -> bool {
    matches!(st, StatementKind::Assign(p, Rvalue::Failure(..)) if p.whole_local() == Some(RETURN_PLACE))
}

/// What drop elaboration found in a body besides the elaborated drops.
pub(crate) struct Elaborated {
    /// the diagnostics of the definite-initialization analysis
    pub diags: Vec<Diag>,
    /// the errors of the linearity check
    pub linearity: Vec<Diag>,
    /// the values given up by error-path destructors at error exits
    pub releases: Vec<ErrorRelease>,
}

/// Elaborates the drops of a lowered body. `unpacked`: the structs whose implicit destructor may take its receiver
/// apart.
pub(crate) fn elaborate(
    tcx: &TyCx,
    unpacked: &BTreeSet<DefId>,
    body: &mut Body,
    sites: &mut Sites,
    module: ModuleId,
) -> Elaborated {
    let (paths, frame_links) = Paths::of_body(tcx, body);
    let explicit_destructor_of = linearity::explicit_destructor_of(tcx, body.owner);
    let cx = Analysis { tcx, paths, frame_links, arg_count: body.arg_count, explicit_destructor_of, unpacked };
    let ins = cx.fixpoint(body);
    let live = reachable(body);

    // diagnostics and drop plans
    let mut checker = UseChecker::new(&cx, body, module);
    let mut linearity = LinearityChecker::new(tcx, body, module);
    let flow = Flow { cx: &cx, body, ins: &ins };
    let mut plans: FxHashMap<(usize, usize), Plan> = FxHashMap::default();
    let mut completions: FxHashMap<(usize, usize), Vec<usize>> = FxHashMap::default();
    let mut flagged: Vec<usize> = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        if !live[b] {
            continue;
        }
        let Some(mut s) = ins[b].clone() else { continue };
        let mut failing = false;
        for (k, st) in bb.statements.iter().enumerate() {
            checker.statement(&s, (b, k));
            failing |= assigns_failure(&st.kind);
            if let Some(mut plan) = cx.plan_site(&body.locals, &st.kind, &s) {
                linearity.site(&flow, b, &mut plan, st.origin, failing);
                for f in plan.actions.iter().flat_map(|a| a.flags()) {
                    if !flagged.contains(&f) {
                        flagged.push(f);
                    }
                }
                plans.insert((b, k), plan);
            } else if let StatementKind::DestroyGroup { places, partial, .. } = &st.kind
                && partial.iter().all(|(_, part)| matches!(part, PartialMember::Elements(_)))
            {
                linearity.destroyed_in_place(body, places, st.origin);
            }
            let completed = cx.statement_effect(&body.locals, &mut s, &st.kind);
            if !completed.is_empty() {
                completions.insert((b, k), completed);
            }
        }
        checker.terminator(&s, b);
        if let TerminatorKind::Return = bb.terminator.kind {
            linearity.destructor_end(&cx, &s, bb.terminator.origin);
        }
        let completed = cx.terminator_effect(&body.locals, &mut s, &bb.terminator.kind);
        if !completed.is_empty() {
            completions.insert((b, bb.statements.len()), completed);
        }
    }
    let (diags, linearity_diags) = (checker.diags, linearity.diags);
    let releases = linearity.releases;

    // drop flags
    let bool_ty = tcx.typed.common.bool;
    let mut flag_of: FxHashMap<usize, Local> = FxHashMap::default();
    for f in &flagged {
        body.locals.push(LocalDecl::temporary(bool_ty, body.span));
        flag_of.insert(*f, Local(body.locals.len() as u32 - 1));
    }

    // rewriting
    let blocks = std::mem::take(&mut body.blocks);
    let mut rw = Rewriter {
        cx: &cx,
        sites,
        owner: body.owner,
        flag_of: &flag_of,
        completions: &completions,
        locals: std::mem::take(&mut body.locals),
        out: (0..blocks.len()).map(|_| None).collect(),
        prefix: FxHashMap::default(),
        snapshot: FxHashMap::default(),
        copies: Copies::of_function(),
    };
    for (b, bb) in blocks.into_iter().enumerate() {
        rw.block(b, bb, &plans);
    }
    let mut out: Vec<BasicBlock> = rw.out.into_iter().map(|b| b.expect("block")).collect();
    for (b, stmts) in rw.prefix {
        out[b].statements.splice(0..0, stmts);
    }
    // flag initialization on entry: the paths of parameters are initialized, all others are not
    let entry_origin = out.first().map(|b| b.terminator.origin).unwrap_or(Origin::new(body.span, NodeId(0)));
    let mut flags: Vec<(Local, bool)> =
        flag_of.iter().map(|(p, l)| (*l, cx.is_arg(cx.paths.paths[*p].local))).collect();
    flags.sort();
    let init = flags.into_iter().map(|(l, init)| Statement {
        kind: StatementKind::Assign(Place::local(l), Rvalue::Use(Operand::Const(Const::Bool(init)))),
        origin: entry_origin,
    });
    out[0].statements.splice(0..0, init);
    body.blocks = out;
    body.locals = rw.locals;
    Elaborated { diags, linearity: linearity_diags, releases }
}
