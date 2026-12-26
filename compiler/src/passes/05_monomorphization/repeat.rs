//! Repetitions of a move type: `[x; n]` where `x` has a type implementing `Clone` but not `Copy`
//! (`docs/language-reference/src/types/arrays.md`). The later passes repeat copy values only (`Rvalue::Repeat`), so
//! each such repetition becomes, once the types of an instance are concrete,
//!
//! ```text
//! { <repeated> := x; [Clone::clone(&<repeated>), .., <repeated>] }
//! ```
//!
//! `x` is evaluated once, cloned `n - 1` times, and moved into the last element (for `n == 0` it is destroyed at the
//! end of the block). In `new [x; n]` the block encloses the `new`, so that the list stays its operand.

use std::collections::HashMap;

use super::Mono;
use super::value_sets::push_expr;
use crate::datastructures::ir::hir::{Block, Body, ExprId, ExprKind, LocalDecl, LocalId, LocalKind, Stmt};
use crate::datastructures::types::ty::TyId;

impl Mono<'_> {
    /// The types as written, for the type arguments `args`, of the values that `body` repeats: they select the impls of
    /// `Clone` ([`super::value_types`]).
    pub(super) fn repeated_types(&mut self, body: &Body, args: &[TyId]) -> HashMap<ExprId, TyId> {
        let mut types = HashMap::new();
        for e in &body.exprs {
            if let ExprKind::Repeat { elem, .. } = e.kind {
                types.insert(elem, self.concrete_keeping_exts(body.expr(elem).ty, args));
            }
        }
        types
    }

    /// Expands every repetition of a move type in `body` (whose types are concrete); `written` are the types of the
    /// repeated values ([`Self::repeated_types`]).
    pub(super) fn expand_clone_repeats(&mut self, body: &mut Body, written: &HashMap<ExprId, TyId>) {
        let ids = (0..body.exprs.len() as u32).map(ExprId);
        // `new [x; n]`: the block wraps the `new`, whose operand stays a list
        let hosted: Vec<(ExprId, ExprId)> = ids
            .clone()
            .filter_map(|e| match body.exprs[e.0 as usize].kind {
                ExprKind::New(inner) if self.is_clone_repeat(body, inner) => Some((e, inner)),
                _ => None,
            })
            .collect();
        let free: Vec<(ExprId, ExprId)> = ids
            .filter(|e| self.is_clone_repeat(body, *e) && !hosted.iter().any(|(_, r)| r == e))
            .map(|e| (e, e))
            .collect();
        for (host, repeat) in hosted.into_iter().chain(free) {
            self.expand_clone_repeat(body, host, repeat, written);
        }
    }

    /// Whether `e` is a repetition `[x; n]` of a known length whose element type is not a copy type.
    fn is_clone_repeat(&self, body: &Body, e: ExprId) -> bool {
        let ExprKind::Repeat { elem, count } = body.exprs[e.0 as usize].kind else { return false };
        count.known().is_some() && !self.typed.is_copy(body.exprs[elem.0 as usize].ty)
    }

    /// Replaces the repetition `repeat` by the list of the clones and the value, and wraps `host` (the repetition or
    /// the `new` of it) into the block that binds the value.
    fn expand_clone_repeat(&mut self, body: &mut Body, host: ExprId, repeat: ExprId, written: &HashMap<ExprId, TyId>) {
        let (Some(clone), Some(clone_fn)) = (self.generic.lang.clone, self.generic.lang.clone_fn) else { return };
        let r = &body.exprs[repeat.0 as usize];
        let (span, origin) = (r.span, r.origin);
        let ExprKind::Repeat { elem, count } = r.kind else { return };
        let ety = body.exprs[elem.0 as usize].ty;
        let value = LocalId(body.locals.len() as u32);
        body.locals.push(LocalDecl {
            name: "<repeated>".into(),
            ty: ety,
            mutable: false,
            kind: LocalKind::Var,
            sync: false,
            cond: None,
            span,
        });
        let callee = self.resolve_member(clone, clone_fn, written[&elem]);
        let link_ty = self.typed.types.link(false, ety);
        let n = count.value();
        let mut elems = Vec::with_capacity(n as usize);
        for _ in 1..n {
            let place = push_expr(body, ExprKind::Local(value), ety, span, origin);
            let link = push_expr(body, ExprKind::Link { mutable: false, place }, link_ty, span, origin);
            let call = ExprKind::Call { callee, ty_args: vec![], args: vec![link] };
            elems.push(push_expr(body, call, ety, span, origin));
        }
        if n > 0 {
            elems.push(push_expr(body, ExprKind::Local(value), ety, span, origin));
        }
        body.exprs[repeat.0 as usize].kind = ExprKind::List(elems);
        let h = &body.exprs[host.0 as usize];
        let (kind, ty, host_span, host_origin) = (h.kind.clone(), h.ty, h.span, h.origin);
        let inner = push_expr(body, kind, ty, host_span, host_origin);
        let stmts = vec![Stmt::Local { local: value, init: Some(elem) }];
        body.exprs[host.0 as usize].kind = ExprKind::Block(Block { stmts, tail: Some(inner) });
    }
}
