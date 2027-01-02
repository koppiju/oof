//! Optional chains `e?.m`, `e?->m(..)` (D222, `docs/language-reference/src/expr/operators.md#optional-chaining`):
//! they continue with the payload of the optional `e` or are `none`.
//!
//! A chain is checked as the pattern condition it abbreviates, so the later passes see only constructs they know:
//! `a?.b.c()` is `if some(x) = a { x.b.c() } else { none }` (with `some(..)` around the value unless it is optional
//! already). The binding is a hidden local named like the
//! source writes the payload (`a?`): no identifier, which keeps it out of the lints and the symbol table.
//!
//! A call that can fail is handled like `call catch { none }` before a `?.` or `?->`, with a value that is made
//! optional: `f()?.m()` is `none` if `f` fails.
//!
//! A chain binds the payload as the written pattern would that leaves the optional intact: through a link to the
//! optional if it is a place (`if some(x) = &a`, mutable only if the chain calls a mutating method on the payload,
//! so that a reading chain holds no exclusive link), by value if it is a temporary, a link to an optional, or a copy
//! payload that is only read, and by value out of the place for `?->`, which consumes the payload like `a->m()`.

use super::Expect;
use super::errors::FallibleCall;
use super::methods::MethodLookup;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Block, Cond, ExprId, ExprKind, Handler, LocalId, PatKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::ChainPayload;
use crate::utils::diag::Fix;

/// What ends an optional chain: its value, or an assignment to the place it reaches (`a?.f = v`).
#[derive(Clone, Copy)]
enum ChainEnd<'a> {
    /// the value, checked with this expectation
    Value(Expect),
    /// `chain op= value`
    Assign { op: Option<ast::BinOp>, value: &'a ast::Expr },
}

/// The binds of the `spine` of an optional chain (indices into it) from the innermost (the first `?.` of the source)
/// outwards.
fn chain_binds(spine: &[&ast::Expr]) -> Vec<usize> {
    (0..spine.len()).rev().filter(|&i| matches!(spine[i].kind, ast::ExprKind::OptBind(_))).collect()
}

/// The operator of a bind followed by the postfix operators `ops`: `?.` or `?->`.
fn chain_operator(ops: &[&ast::Expr]) -> &'static str {
    match ops.first().map(|op| &op.kind) {
        Some(ast::ExprKind::MethodCall { op, .. }) if op.moves => "?->",
        _ => "?.",
    }
}

/// The `?` of the `?.` or `?->` whose operand is the node `bind`.
fn question_mark(bind: &ast::Expr) -> Span {
    Span::new(bind.span.hi.saturating_sub(1), bind.span.hi)
}

/// The postfix spine of `e`, e.g. of an optional chain: `e` and its left operands down to the first operand that is no
/// postfix operator a chain covers (the root of the chain), in that order.
pub(super) fn chain_spine(e: &ast::Expr) -> Vec<&ast::Expr> {
    use ast::ExprKind as K;
    let mut spine = vec![e];
    let mut cur = e;
    loop {
        cur = match &cur.kind {
            K::Field { base, .. } | K::Index { base, .. } => base,
            K::OptBind(base) | K::Forward(base) | K::Abort(base) => base,
            K::MethodCall { receiver, .. } => receiver,
            K::Call { callee, .. } => callee,
            K::Catch { expr, .. } => expr,
            _ => return spine,
        };
        spine.push(cur);
    }
}

impl Checker<'_> {
    /// The pattern condition `some(x) = s` binding the payload of the optional `s` (checked already, written at
    /// `span`) to a new hidden local `x`, declared in the innermost scope, `mut` if `is_mut`, and shown as `s?` in
    /// messages. The binding follows the rules of written patterns: it moves the payload out of a place of a move
    /// type, binds a link if `s` is a link to an optional.
    fn bind_payload(&mut self, s: ExprId, span: Span, is_mut: bool, origin: ast::NodeId) -> (Cond, LocalId) {
        let (s, cx, ty) = self.scrutinee_of(s, span);
        // names are never shadowed (D152): every hidden binding gets a name of its own
        let name = ast::Ident { name: format!("<payload {}>", self.b.locals.len()), span };
        let binding = ast::Pat { id: origin, kind: ast::PatKind::Binding { is_mut, name }, span };
        let pat = ast::Pat { id: origin, kind: ast::PatKind::Some(Box::new(binding)), span };
        let p = self.check_pat(&pat, ty, &cx, &mut Vec::new());
        let PatKind::Some(inner) = self.b.pat(p).kind else { unreachable!("a `some` pattern on an optional") };
        let PatKind::Binding { local, .. } = self.b.pat(inner).kind else { unreachable!("a binding pattern") };
        // the reports name the payload as the source writes it: `b?.items[2]`
        let text = self.program.module(self.module).source.get(span.lo..span.hi).unwrap_or_default();
        let shown = match text.is_empty() || text.len() > 40 || text.contains('\n') {
            true => "<payload>".to_string(),
            false => format!("{text}?"),
        };
        self.b.locals[local.0 as usize].name = shown;
        (Cond::Pattern { pat: p, expr: self.linked_scrutinee(s, &[p]) }, local)
    }

    /// The optional chain `inner` (`a?.b.c()`, D222): `none` if the operand of one of its `?.` / `?->` is `none`
    /// (the rest of the chain is then skipped), otherwise the value of the chain on the payloads, which is made
    /// optional unless it is optional already (`?U` fields and methods give `?U`, never `??U`). A chain whose value
    /// has type `u0` has type `u0`.
    pub(super) fn check_opt_chain(&mut self, inner: &ast::Expr, ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        let spine = chain_spine(inner);
        let value_ex = match ex.ty().map(|t| self.kind_of(t)) {
            Some(TyKind::Optional(payload)) => Expect::Hint(payload),
            _ => Expect::None,
        };
        self.chain_from(&spine, &chain_binds(&spine), ChainEnd::Value(value_ex), span, origin).0
    }

    /// `a?.f = v` (also `a?.f += v`, ...) with the optional chain `inner` as the place: the assignment, and the
    /// evaluation of `v`, happen only if the chain reaches the place. Of type `u0`.
    pub(super) fn check_chain_assign(
        &mut self,
        op: Option<ast::BinOp>,
        inner: &ast::Expr,
        value: &ast::Expr,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let spine = chain_spine(inner);
        self.chain_from(&spine, &chain_binds(&spine), ChainEnd::Assign { op, value }, span, origin).0
    }

    /// The chain on `spine` from the bind `spine[binds[0]]` on (the binds inside its operand are bound already),
    /// with its optional type: the test of the bind's operand around the rest of the chain.
    fn chain_from(
        &mut self,
        spine: &[&ast::Expr],
        binds: &[usize],
        end: ChainEnd,
        span: Span,
        origin: ast::NodeId,
    ) -> (ExprId, TyId) {
        let Some((&k, outer)) = binds.split_first() else {
            // all binds are bound: the value of the chain, or the assignment
            let value_ex = match end {
                ChainEnd::Value(ex) => ex,
                ChainEnd::Assign { op, value } => {
                    let assignment = self.check_assign(op, spine[0], value, span, origin);
                    return (self.block_of(assignment), self.common.unit);
                }
            };
            let value = self.check_expr(spine[0], value_ex);
            // a block, like the branch of the written `if`: the temporaries of the value end with it
            let value = self.block_of(value);
            let t = self.ety_default(value);
            let t = self.resolve(t);
            if matches!(self.kind_of(t), TyKind::Optional(_) | TyKind::Error) {
                return (value, t);
            }
            // a chain without a value (`a?.clear()`) is a statement, like an `if` without `else`
            if self.is_unit_like(t) {
                return (value, self.common.unit);
            }
            let ty = self.types.optional(t);
            return (self.add_derived_expr(ExprKind::Some(value), ty, value), ty);
        };
        let bind = spine[k];
        let ast::ExprKind::OptBind(operand) = &bind.kind else { unreachable!("the spine has a bind at {k}") };
        // the postfix operators applied to the payload, the first one first
        let ops: Vec<&ast::Expr> = spine[..k].iter().rev().copied().collect();
        let (mut s, links_optional) = self.check_chain_operand(operand, bind, chain_operator(&ops));
        self.b.push_scope();
        // the tests around the rest of the chain, the outermost one first
        let mut conds = Vec::new();
        if links_optional {
            let (cond, link) = self.bind_payload(s, operand.span, false, bind.id);
            conds.push(cond);
            s = self.local_expr(link, operand.span, bind.id);
        }
        let assigns = matches!(end, ChainEnd::Assign { .. });
        conds.extend(self.bind_chain_payload(s, bind, &ops, assigns));
        let (mut chain, ty) = self.chain_from(spine, outer, end, span, origin);
        let mut in_block = outer.is_empty();
        self.b.pop_scope();
        for cond in conds.into_iter().rev() {
            let then = if in_block { chain } else { self.block_of(chain) };
            let else_ = match ty == self.common.unit {
                true => None,
                false => Some(self.add_expr(ExprKind::None, ty, span, origin)),
            };
            chain = self.add_expr(ExprKind::If { cond, then, else_ }, ty, span, origin);
            in_block = false;
        }
        (chain, ty)
    }

    /// The operand `e` of the `?.` or `?->` (`operator`) of the node `bind`. For a call that can fail, this is an
    /// optional: `none` if the call fails (its error is destroyed) or its value is `none`, otherwise the value. True if
    /// the value of such a call is a link to an optional: the operand is then an optional link, and the chain goes on
    /// only if the optional behind it has a value, too.
    fn check_chain_operand(&mut self, e: &ast::Expr, bind: &ast::Expr, operator: &str) -> (ExprId, bool) {
        let Some(call) = self.check_call_expr(e, Expect::None) else {
            return (self.check_expr(e, Expect::None), false);
        };
        if self.is_optional(self.ety(call)) {
            return (call, false);
        }
        let Some(FallibleCall { call, value, error_ty }) = self.outcome_of(call, e) else { return (call, false) };
        let (span, origin) = (e.span, bind.id);
        if !self.is_affine(error_ty) {
            let hint = format!("bind and consume it, then go on: `{} catch e {{ .. }}`", self.source_text(span));
            let d = self
                .dropped_linear_error(error_ty, operator, span)
                .local_label(question_mark(bind), format!("`{operator}` turns the error into `none`"))
                .hint(hint);
            return (self.reject(d, origin), false);
        }
        let value = self.resolve(value);
        let mut ok = self.add_expr(ExprKind::CallValue, value, span, origin);
        let mut ty = value;
        if !self.is_optional(value) {
            ty = self.types.optional(value);
            ok = self.add_derived_expr(ExprKind::Some(ok), ty, ok);
        }
        let handler = Handler::Catch { binding: None, block: self.add_expr(ExprKind::None, ty, span, origin) };
        let links_optional = matches!(self.kind_of(value), TyKind::Link { target, .. } if self.is_optional(target));
        (self.add_expr(ExprKind::Handle { call, ok, handler }, ty, span, origin), links_optional)
    }

    /// The block `{ e }`.
    fn block_of(&mut self, e: ExprId) -> ExprId {
        let ty = self.ety(e);
        self.add_derived_expr(ExprKind::Block(Block { stmts: Vec::new(), tail: Some(e) }), ty, e)
    }

    /// The payload the `OptBind` node `id` stands for (see [`Self::bind_chain_payload`]).
    pub(super) fn chain_payload(&mut self, id: ast::NodeId, span: Span, origin: ast::NodeId) -> ExprId {
        match self.b.chain_payloads.get(&id).copied() {
            Some(ChainPayload::Bound(l)) => self.local_expr(l, span, origin),
            Some(ChainPayload::Operand(e)) => e,
            None => unreachable!("an `OptBind` outside of its optional chain"),
        }
    }

    /// The condition binding the payload of the checked operand `s` of the `?.` / `?->` node `bind`, followed by
    /// the postfix operators `ops` (and an assignment to the place they reach if `assigns`), which the bind then
    /// stands for. `None` (reported) if `s` is not an optional: the chain then goes on with `s` itself.
    fn bind_chain_payload(&mut self, s: ExprId, bind: &ast::Expr, ops: &[&ast::Expr], assigns: bool) -> Option<Cond> {
        let ast::ExprKind::OptBind(operand) = &bind.kind else { unreachable!("a bind") };
        let (operand_span, origin) = (operand.span, bind.id);
        let t = self.ety_default(s);
        let t = self.resolve(t);
        let (payload, through_link) = match self.kind_of(t) {
            TyKind::Optional(payload) => (payload, false),
            TyKind::Link { target, .. } if let TyKind::Optional(payload) = self.kind_of(target) => (payload, true),
            kind => {
                let value = if kind == TyKind::Error {
                    s
                } else if self.is_result_value(t) {
                    self.report_chain_on_stored_result(t, bind, ops);
                    self.error_expr(operand_span, origin)
                } else {
                    self.report_chain_on_plain_value(t, bind, ops);
                    s
                };
                self.b.chain_payloads.insert(origin, ChainPayload::Operand(value));
                return None;
            }
        };
        let consumes = matches!(ops.first().map(|op| &op.kind), Some(ast::ExprKind::MethodCall { op, .. }) if op.moves);
        let mutator = if consumes { None } else { self.chain_mutator(payload, ops, assigns) };
        if let (Some(change), TyKind::Link { mutable: false, .. }) = (&mutator, self.kind_of(t)) {
            self.report_mutation_through_shared_link(change, t, operand);
            let error = self.error_expr(operand_span, origin);
            self.b.chain_payloads.insert(origin, ChainPayload::Operand(error));
            return None;
        }
        let copy = self.is_copy(payload);
        // a place is tested through a link, which leaves it intact; a copy payload that is only read is copied
        let by_link = !through_link && !consumes && self.place_mut(s).is_some() && (mutator.is_some() || !copy);
        let s = match by_link {
            true => {
                if let Some(change) = &mutator {
                    let what = format!("cannot {change} through `?.` on this place");
                    self.require_mutable_place(s, self.ex(s).span, &what);
                }
                self.link_to(s, t, mutator.is_some())
            }
            false => s,
        };
        // a copy payload bound in place through a mutable link, or a mutable binding of a value (D187)
        let is_mut = mutator.is_some() && (copy || !by_link);
        let (cond, local) = self.bind_payload(s, operand_span, is_mut, origin);
        self.b.chain_payloads.insert(origin, ChainPayload::Bound(local));
        Some(cond)
    }

    /// How the operators `ops` change the payload of type `payload` or a part of it reached by fields, indexing and
    /// further `?.`, if they do: "call the mutating method `push`" (`a?.items.push(1)`, `a?.next?.bump()`), or "assign
    /// to it" if `assigns` and the operators end at the assigned place. The change needs the payload as a mutable
    /// place, also when it reaches the part through owners and links (which a shared link would freeze).
    fn chain_mutator(&mut self, payload: TyId, ops: &[&ast::Expr], assigns: bool) -> Option<String> {
        let mut ty = payload;
        for op in ops {
            match &op.kind {
                ast::ExprKind::Field { name, .. } => ty = self.field_ty_through_pointers(ty, &name.name)?,
                ast::ExprKind::Index { .. } => ty = self.elem_ty_through_pointers(ty)?,
                // a further `?.` goes on with the payload, in place
                ast::ExprKind::OptBind(_) => ty = self.payload_ty_through_links(ty)?,
                ast::ExprKind::MethodCall { op, name, .. } if !op.moves => {
                    let mutates = self.method_mutates(ty, name);
                    return mutates.then(|| format!("call the mutating method `{}`", name.name));
                }
                _ => return None,
            }
        }
        assigns.then(|| "assign to it".to_string())
    }

    /// The type of the field `name` of a value of type `ty`, reached through owners and links as `.` does.
    fn field_ty_through_pointers(&mut self, ty: TyId, name: &str) -> Option<TyId> {
        match self.kind_of(ty) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => self.field_ty_through_pointers(target, name),
            TyKind::Struct { def, args } => {
                let field = self.structs.get(&def)?.fields.iter().find(|f| f.name == name)?.ty;
                Some(self.types.subst(field, &args))
            }
            TyKind::Tuple(tuple) => Some(tuple[tuple.index_of(name)?]),
            _ => None,
        }
    }

    /// The element type of an array, growable array or slice of type `ty`, reached through owners and links.
    fn elem_ty_through_pointers(&mut self, ty: TyId) -> Option<TyId> {
        match self.kind_of(ty) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => self.elem_ty_through_pointers(target),
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { elem, .. } => Some(elem),
            _ => None,
        }
    }

    /// The payload type of an optional of type `ty`, reached through links (the operand of a further `?.`).
    fn payload_ty_through_links(&mut self, ty: TyId) -> Option<TyId> {
        match self.kind_of(ty) {
            TyKind::Link { target, .. } => self.payload_ty_through_links(target),
            TyKind::Optional(payload) => Some(payload),
            _ => None,
        }
    }

    /// Whether the method `name` of a receiver of type `ty` (found by the automatic dereferencing of method calls)
    /// takes its receiver as `mut.`: then the call changes the receiver.
    fn method_mutates(&mut self, mut ty: TyId, name: &ast::Ident) -> bool {
        loop {
            if matches!(self.kind_of(ty), TyKind::Buffer(_)) && matches!(name.name.as_str(), "push" | "pop" | "swap_remove") {
                return true;
            }
            let receiver_mut = |c: &Self, f| c.fns.get(f).is_some_and(|s| s.receiver == Some(true));
            match self.lookup_method(ty, name) {
                MethodLookup::Inherent(methods) => {
                    return methods.iter().any(|f| receiver_mut(self, f) && self.impl_args_for(*f, ty).is_some());
                }
                MethodLookup::Trait(member) => return receiver_mut(self, &member),
                MethodLookup::Ambiguous(_) | MethodLookup::AssocOnly => return false,
                MethodLookup::None => {}
            }
            match self.receiver_step(ty, name) {
                Some(step) => ty = step.ty(),
                None => return false,
            }
        }
    }

    /// Reports the `change` (see [`Self::chain_mutator`]) in an optional chain on the `operand` of type `t`, a
    /// read-only link to an optional.
    fn report_mutation_through_shared_link(&mut self, change: &str, t: TyId, operand: &ast::Expr) {
        let ts = self.ty_str(t);
        let d = self
            .err(operand.span, format!("cannot {change} through `?.` on a read-only link"))
            .local_label(operand.span, format!("this has the type `{ts}`: the payload can only be read through it"))
            .note("the chain changes the payload of the optional")
            .hint(format!("pass a mutable link `&mut {}` instead", ts.trim_start_matches('&')));
        self.emit(d);
    }

    /// Reports a `?.` / `?->` (the node `bind`, followed by `ops`) after an operand of the type `t`, which is not
    /// optional: the fix writes `.` / `->`.
    fn report_chain_on_plain_value(&mut self, t: TyId, bind: &ast::Expr, ops: &[&ast::Expr]) {
        let ast::ExprKind::OptBind(operand) = &bind.kind else { return };
        let (question, op) = (question_mark(bind), chain_operator(ops));
        let ts = self.ty_str(t);
        let d = self
            .err(question, format!("`{op}` can only follow an optional, found `{ts}`"))
            .local_label(operand.span, format!("this has type `{ts}`"))
            .note(format!("`e{op}m` is `none` if the optional `e` is `none`, otherwise it goes on with the payload"))
            .fix(Fix::replace(format!("remove `?`: `{ts}` is never `none`"), question, ""));
        self.emit(d);
    }

    /// Reports a `?.` / `?->` (the node `bind`, followed by `ops`) after a stored result of the type `t`: only a call
    /// may leave its error to the operator.
    fn report_chain_on_stored_result(&mut self, t: TyId, bind: &ast::Expr, ops: &[&ast::Expr]) {
        let ast::ExprKind::OptBind(operand) = &bind.kind else { return };
        let (ts, op) = (self.ty_str(t), chain_operator(ops));
        let msg = format!("`{op}` can only follow an optional or a call that can fail, found `{ts}`");
        let d = self
            .err(question_mark(bind), msg)
            .local_label(operand.span, format!("this is a stored result of type `{ts}`"))
            .note(format!("`{op}` turns an error into `none` only directly after the call that fails with it"))
            .hint(format!("write `{op}` directly after the call, or handle the error first with `catch`, `!` or `!!`"));
        self.emit(d);
    }
}
