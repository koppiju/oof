//! Context lifting (phase 0 of MIR construction, HIR → HIR): every `context { .. }` block becomes a function of its
//! own whose parameters are the locals of the enclosing body the block uses (`docs/book/src/concurrency.md`,
//! "Context blocks"; design notes `concurrency-design.md` §3, "contexts as calls"). The block itself is replaced by
//! [`ExprKind::Spawn`], which MIR construction lowers to the start of a thread running the lifted function.
//!
//! - **Captures** ([`captures`]): each used local is passed as a copy, moved, or by link (`&x` for reads, `&mut x`
//!   for writes, `&smu x` for shared-mutable variables). In the lifted body, the uses of a local captured by link
//!   are uses of the target of its parameter (`x` becomes `*x`).
//! - **Structured contexts** ([`structured`]): a promise whose context uses locals by link must be consumed in the
//!   scope of those locals, so that the context never outlives what it links to.
//! - **Shared-mutable storage** ([`structured::smu_storage_rule`]): `smu` storage must not contain links to other
//!   storage (a link stored there could be used by any thread without a view of its target).
//!
//! The lifted functions are named `<function>::context#<n>` (in the report and in runtime failures) and recorded
//! in [`Typed::contexts`] with the mode of each parameter.
//!
//! **Order:** outermost contexts first; a nested context is lifted out of the function its enclosing context
//! became. Runs after monomorphization (bodies are concrete).

mod captures;
mod structured;

use std::collections::VecDeque;

use crate::datastructures::ir::hir::{self, Capture, CaptureMode, ExprId, ExprKind, LocalKind};
use crate::datastructures::types::def::{Def, DefId};
use crate::datastructures::types::sigs::{FnSig, ParamSig, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

/// Lifts every `context` block of the program into a function of its own (see the module documentation). Returns
/// the errors (uses a context cannot make, promises that may outlive the locals their context links to, links in
/// shared-mutable storage).
pub fn lift(program: &mut Program, typed: &mut Typed) -> Vec<Diag> {
    let mut diags = structured::smu_storage_rule(&TyCx { program, typed });
    let mut defs: Vec<DefId> = typed.bodies.keys().copied().collect();
    defs.sort();
    let mut queue: VecDeque<DefId> = defs.into();
    while let Some(def) = queue.pop_front() {
        let mut count = 0;
        while let Some(ctx) = outermost_context(&typed.bodies[&def]) {
            count += 1;
            match lift_one(program, typed, def, ctx, count) {
                Ok(lifted) => queue.push_back(lifted),
                Err(d) => {
                    diags.push(d);
                    // drop the block so that the remaining contexts of the body are still checked
                    let body = typed.bodies.get_mut(&def).expect("body");
                    body.exprs[ctx.0 as usize].kind = ExprKind::Error;
                }
            }
        }
        diags.extend(structured::check(&TyCx { program, typed }, &typed.bodies[&def]));
    }
    for (def, (_, body)) in &typed.statics {
        if let Some(c) = outermost_context(body) {
            let span = body.expr(c).span;
            diags.push(Diag::error(def_module(program, *def), span, "a `context` block cannot run in the initializer \
                                                                        of a global variable"));
        }
    }
    diags
}

/// The first `context` block of the body that is not nested in another one.
fn outermost_context(body: &hir::Body) -> Option<ExprId> {
    let mut stack = vec![body.value];
    while let Some(e) = stack.pop() {
        let kind = &body.expr(e).kind;
        if let ExprKind::Context(_) = kind {
            return Some(e);
        }
        let (mut es, _) = kind.children();
        es.reverse();
        stack.extend(es);
    }
    None
}

/// Lifts the context block `ctx` (the `n`-th of its body) out of the body of `def`; returns the lifted function.
fn lift_one(program: &mut Program, typed: &mut Typed, def: DefId, ctx: ExprId, n: usize) -> Result<DefId, Diag> {
    let module = def_module(program, def);
    let body = typed.bodies[&def].clone();
    let ExprKind::Context(inner) = body.expr(ctx).kind else { unreachable!("not a context block") };
    let captured = captures::classify(&TyCx { program, typed }, &body, inner)
        .map_err(|b| Diag::error(module, b.span, b.msg).note(b.note))?;

    let parent = program.def(def).clone();
    let lifted = program.defs.add(Def {
        kind: parent.kind,
        name: format!("context#{n}"),
        module: parent.module,
        parent: Some(def),
        is_pub: false,
        span: body.expr(ctx).span,
    });

    // the lifted body: the block, with the captured locals as parameters
    let mut lifted_body = body.extract(inner);
    lifted_body.owner = lifted;
    lifted_body.params = captured.iter().map(|c| c.local).collect();
    let params: Vec<ParamSig> = captured.iter().map(|c| make_parameter(&mut lifted_body, c, typed)).collect();
    let ret = lifted_body.expr(lifted_body.value).ty;
    let ret = if ret == typed.common.never { typed.common.unit } else { ret };
    // a lifted context is part of its enclosing function, so it inherits its static mode
    let static_mode = typed.fns.get(&def).map(|s| s.static_mode).unwrap_or_default();
    typed.fns.insert(
        lifted,
        FnSig {
            params,
            ret,
            receiver: None,
            self_ty: None,
            errset: None,
            result: ret,
            is_unsafe: false,
            is_extern: false,
            static_mode,
        },
    );
    typed.contexts.insert(lifted, captured.iter().map(|c| c.mode).collect());
    typed.bodies.insert(lifted, lifted_body);

    // the enclosing body starts the lifted function instead
    let body = typed.bodies.get_mut(&def).expect("body");
    let captures = captured.iter().map(|c| Capture { local: c.local, mode: c.mode }).collect();
    body.exprs[ctx.0 as usize].kind = ExprKind::Spawn { func: lifted, captures };
    *body = body.extract(body.value);
    Ok(lifted)
}

/// Turns the captured local of the lifted body into a parameter of the type it is passed with (a link for captures
/// by link, whose uses then go through the link); returns its signature.
fn make_parameter(body: &mut hir::Body, c: &captures::Captured, typed: &mut Typed) -> ParamSig {
    let decl = &body.locals[c.local.0 as usize];
    let ty = match c.mode {
        CaptureMode::Copy | CaptureMode::Move => decl.ty,
        CaptureMode::Read | CaptureMode::Write => typed.types.link(c.mode == CaptureMode::Write, decl.ty),
        CaptureMode::Smu => {
            let smu = typed.types.intern(TyKind::Smu(decl.ty));
            typed.types.link(false, smu)
        }
    };
    // a moved value is owned by the context (and as mutable as declared); a link parameter is not reassigned
    let mutable = decl.mutable && c.mode == CaptureMode::Move;
    if c.mode.by_link() {
        deref_uses(body, c.local, ty, typed);
    }
    let decl = &mut body.locals[c.local.0 as usize];
    decl.ty = ty;
    decl.mutable = mutable;
    decl.kind = LocalKind::Param;
    decl.smu = false;
    ParamSig { name: decl.name.clone(), ty, mutable }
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
