//! Context lifting (phase 0 of MIR construction, HIR → HIR): every `thread::spawn { .. }` block becomes a function of its
//! own whose parameters are the locals of the enclosing body the block uses (`docs/language-reference/src/concurrency.md`,
//! "Context blocks"; design notes `concurrency-design.md` §3, "contexts as calls"). The block itself is replaced by
//! [`ExprKind::Spawn`], which MIR construction lowers to the start of a thread running the lifted function.
//!
//! - **Captures** ([`captures`]): each used local is passed as a copy, moved, or by link (`&x` for reads, `&mut x`
//!   for writes, `&sync x` for shared-mutable variables). In the lifted body, the uses of a local captured by link
//!   are uses of the target of its parameter (`x` becomes `*x`).
//! - **Structured contexts** ([`structured`]): a future whose context uses locals by link must be joined in the
//!   scope of those locals (directly, or by a function it is passed to), so that the context never outlives what it
//!   links to.
//! - **Storage rules** ([`storage`]): `sync` storage must not contain links to other storage (a link stored there
//!   could be used by any thread without a view of its target), and neither `sync` storage nor globals hold futures.
//!
//! The lifted functions are named `<function>::task#<n>` (in the report and in runtime failures) and recorded
//! in [`Typed::contexts`] with the mode of each parameter.
//!
//! **Order:** outermost contexts first; a nested context is lifted out of the function its enclosing context
//! became. Runs after monomorphization (bodies are concrete).

mod captures;
mod storage;
mod structured;

use std::collections::VecDeque;

use crate::datastructures::ir::hir::{self, Capture, CaptureMode, ExprId, ExprKind, LocalKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{ParamSig, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

/// Lifts every `context` block of the program into a function of its own (see the module documentation). Returns
/// the errors (uses a context cannot make, futures that may outlive the locals their context links to, links in
/// shared-mutable storage).
pub(super) fn lift(program: &mut Program, typed: &mut Typed) -> Vec<Diag> {
    let mut diags = storage::sync_storage_rule(&TyCx::new(program, typed));
    let mut defs: Vec<DefId> = typed.bodies.keys().copied().collect();
    defs.sort();
    let mut queue: VecDeque<DefId> = defs.into();
    while let Some(def) = queue.pop_front() {
        // The blocks are lifted in source order. A lifted block leaves its expressions behind in the body, unused,
        // until the body is compacted ([`hir::Body::extract`]): once at the end, and before a block that cannot be
        // lifted is dropped (as if the body were compacted after each block).
        let mut contexts: Vec<ExprId> = typed.bodies[&def].outermost(is_context).collect();
        let mut compacted = true;
        let mut next = 0;
        while let Some(&ctx) = contexts.get(next) {
            next += 1;
            match lift_one(program, typed, def, ctx, next) {
                Ok(lifted) => {
                    queue.push_back(lifted);
                    compacted = false;
                }
                Err(d) => {
                    diags.push(d);
                    let body = typed.bodies.get_mut(&def).expect("body");
                    let mut ctx = ctx;
                    if !compacted {
                        *body = body.extract(body.value);
                        compacted = true;
                        // (the blocks before this one are lifted or dropped: this one is the first left)
                        contexts.splice(next - 1.., body.outermost(is_context));
                        ctx = contexts[next - 1];
                    }
                    // drop the block so that the remaining contexts of the body are still checked
                    body.exprs[ctx.0 as usize].kind = ExprKind::Error;
                }
            }
        }
        if !compacted {
            let body = typed.bodies.get_mut(&def).expect("body");
            *body = body.extract(body.value);
        }
    }
    // the structured-context rule needs the joins of all bodies, the lifted ones included
    typed.joined_params = structured::joined_params(typed);
    let mut defs: Vec<DefId> = typed.bodies.keys().copied().collect();
    defs.sort();
    for def in defs {
        diags.extend(structured::check(&TyCx::new(program, typed), &typed.bodies[&def], &typed.joined_params));
    }
    for (def, (_, body)) in &typed.statics {
        if let Some(c) = body.find_outermost(is_context) {
            let span = body.expr(c).span;
            let msg = "a thread cannot be spawned in the initializer of a global variable";
            let decl = program.def(*def);
            diags.push(
                Diag::error(def_module(program, *def), span, msg)
                    .label(decl.module, decl.span, format!("the global variable `{}` is declared here", decl.name))
                    .note("global variables are initialized before `main` runs, where no thread can be spawned")
                    .hint("spawn the thread in a function, e.g. in `main`, and store its result in the global"),
            );
        }
    }
    diags
}

fn is_context(kind: &ExprKind) -> bool {
    matches!(kind, ExprKind::Context { .. })
}

/// Lifts the context block `ctx` (the `n`-th of its body) out of the body of `def`; returns the lifted function.
fn lift_one(program: &mut Program, typed: &mut Typed, def: DefId, ctx: ExprId, n: usize) -> Result<DefId, Diag> {
    let module = def_module(program, def);
    let body = &typed.bodies[&def];
    let ExprKind::Context { body: inner, executor } = body.expr(ctx).kind else { unreachable!("not a context block") };
    let captured = captures::classify(&TyCx::new(program, typed), body, inner)
        .map_err(|b| {
            Diag::error(module, b.span, b.msg)
                .local_label(b.decl.0, b.decl.1)
                .note(b.why)
                .hint(b.hint)
        })?;

    // the lifted body: the block, with the captured locals as parameters
    let span = body.expr(ctx).span;
    // (the lifted body names only the locals of the block: it keeps only those, renumbered)
    let mut lifted_body = body.extract_function(inner, captured.iter().map(|c| c.local).collect());
    let params: Vec<ParamSig> = (lifted_body.params.clone().into_iter().zip(&captured))
        .map(|(local, c)| make_parameter(&mut lifted_body, local, c.mode, typed))
        .collect();
    let ret = lifted_body.expr(lifted_body.value).ty;
    let ret = if ret == typed.common.never { typed.common.unit } else { ret };
    let lifted = super::add_lifted_fn(program, typed, def, format!("task#{n}"), span, params, ret);
    lifted_body.owner = lifted;
    typed.contexts.insert(lifted, captured.iter().map(|c| c.mode).collect());
    typed.bodies.insert(lifted, lifted_body);

    // the enclosing body starts the lifted function instead (the block's expressions stay until the caller
    // compacts the body)
    let body = typed.bodies.get_mut(&def).expect("body");
    let captures = captured.iter().map(|c| Capture { local: c.local, mode: c.mode }).collect();
    body.exprs[ctx.0 as usize].kind = ExprKind::Spawn { func: lifted, captures, executor };
    Ok(lifted)
}

/// Turns the parameter `local` of the lifted body, captured with `mode`, into a parameter of the type it is passed
/// with (a link for captures by link, whose uses then go through the link); returns its signature.
fn make_parameter(body: &mut hir::Body, local: hir::LocalId, mode: CaptureMode, typed: &mut Typed) -> ParamSig {
    let decl = &body.locals[local.0 as usize];
    let ty = match mode {
        CaptureMode::Copy | CaptureMode::Move => decl.ty,
        CaptureMode::Read | CaptureMode::Write => typed.types.link(mode == CaptureMode::Write, decl.ty),
        CaptureMode::Sync => {
            let sync = typed.types.intern(TyKind::Sync { writable: decl.mutable, inner: decl.ty });
            typed.types.link(false, sync)
        }
    };
    // a moved value is owned by the context (and as mutable as declared); a link parameter is not reassigned
    let mutable = decl.mutable && mode == CaptureMode::Move;
    if mode.by_link() {
        deref_uses(body, local, ty, typed);
    }
    let decl = &mut body.locals[local.0 as usize];
    decl.ty = ty;
    decl.mutable = mutable;
    decl.kind = LocalKind::Param;
    decl.sync = false;
    ParamSig { name: decl.name.clone(), ty, mutable, cond: None }
}

/// In the lifted body, every use of the local `l`, now a parameter of the link type `link_ty`, becomes a use of the
/// link's target: `Local(l)` is replaced by `Deref(Local(l))`.
fn deref_uses(body: &mut hir::Body, l: hir::LocalId, link_ty: TyId, typed: &Typed) {
    let target = match typed.types.kind(link_ty) {
        TyKind::Link { target, .. } => *target,
        _ => return,
    };
    let uses: Vec<usize> =
        (0..body.exprs.len()).filter(|i| matches!(body.exprs[*i].kind, ExprKind::Local(x) if x == l)).collect();
    for i in uses {
        let mut link = body.exprs[i].clone();
        link.ty = link_ty;
        let id = ExprId(body.exprs.len() as u32);
        body.exprs.push(link);
        body.exprs[i].kind = ExprKind::Deref(id);
        body.exprs[i].ty = target;
    }
}
