//! Blocks, statements and variable declarations (`docs/language-reference/src/expr/blocks.md`,
//! `docs/language-reference/src/expr/index.md#statements`).

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, Intrinsic, LocalId, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::VarCond;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::OutcomeUse;
use crate::utils::diag::{Diag, Fix};

/// A local variable declaration as written (`[modifier] [T] name [: cond] [= init]`).
struct LocalDecl<'a> {
    modifier: ast::DeclModifier,
    ty: Option<&'a ast::Type>,
    name: &'a ast::Ident,
    cond: Option<&'a ast::Expr>,
    init: Option<&'a ast::Expr>,
}

impl<'p> Checker<'p> {
    pub(super) fn check_block(&mut self, b: &ast::Block, ex: Expect) -> ExprId {
        self.check_block_with(b, ex, false)
    }

    /// Checks the block `b`; `store_tail`: the outcome of a fallible call that is its last expression is stored as a
    /// `Result` (the value of a spawned block, D232) instead of having to be handled.
    pub(super) fn check_block_with(&mut self, b: &ast::Block, ex: Expect, store_tail: bool) -> ExprId {
        self.b.push_scope();
        let mut stmts = Vec::new();
        let mut diverges = false;
        for s in &b.stmts {
            stmts.extend(self.check_stmt(s, &mut diverges));
        }
        let (tail, ty) = match &b.tail {
            Some(t) => {
                self.b.outcome_use = if store_tail { OutcomeUse::Store } else { OutcomeUse::Handle };
                let id = self.check_expr(t, ex);
                (Some(id), self.ety(id))
            }
            None => (None, if diverges { self.common.never } else { self.common.unit }),
        };
        self.b.pop_scope();
        self.add_expr(ExprKind::Block(hir::Block { stmts, tail }), ty, b.span, b.id)
    }

    /// The body of a function: its value is returned. A missing value is reported at the end of the body.
    pub(in crate::passes::type_checker) fn check_fn_block(
        &mut self,
        b: &ast::Block,
        ret: TyId,
        sig: &ast::FnSig,
    ) -> ExprId {
        let unit = self.common.unit;
        // a final `if` without `else` (or a loop) without a value has type `u0`: report the missing value instead of
        // a mismatch; with a value (D65: `?T`, a collection) it is converted like any other final expression
        let tail_is_unit_form = b.tail.as_ref().is_some_and(|t| {
            matches!(
                &unparen(t).kind,
                ast::ExprKind::If { else_: None, .. } | ast::ExprKind::While { .. } | ast::ExprKind::For { .. }
            )
        });
        let ex = if tail_is_unit_form && ret != unit { Expect::Hint(ret) } else { Expect::Coerce(ret) };
        let tail = b.tail.as_ref().map_or(b.span, |t| t.span);
        let because = self.return_type_label();
        let mut id = self.with_source(tail, because, |c| c.check_block(b, ex));
        let mut t = self.resolve(self.ety(id));
        if tail_is_unit_form && !self.is_unit_like(t) {
            id = self.coerce(id, ret);
            t = self.resolve(self.ety(id));
        }
        if ret != unit && t == unit {
            let r = self.ty_str(ret);
            let end = Span::new(b.span.hi.saturating_sub(1), b.span.hi);
            let note = if tail_is_unit_form {
                "the final expression has type `u0` (an `if` without `else` or a loop); every path must end with a value or `return`"
            } else {
                "end the body with an expression without `;`, or use `return`"
            };
            let msg = format!("missing return value: `{}` must return a value of type `{}`", sig.name.name, r);
            let d = Diag::error(self.module, end, msg)
                .label(self.module, sig.ret.span, "return type declared here")
                .note(note);
            self.diags.push(d);
        }
        id
    }

    /// Checks a statement; `diverges` is set if it never completes.
    fn check_stmt(&mut self, s: &ast::Stmt, diverges: &mut bool) -> Vec<hir::Stmt> {
        match &s.kind {
            ast::StmtKind::Local { modifier, ty, name, cond, init } => {
                let decl = LocalDecl { modifier: *modifier, ty: ty.as_ref(), name, cond: cond.as_deref(), init: init.as_ref() };
                vec![self.check_local_decl(decl, s.span, diverges)]
            }
            ast::StmtKind::Unpack { targets, value } => self.check_unpack(targets, value, s.span),
            ast::StmtKind::JointAssign { places, values } => self.check_joint_assign(places, values, s.span),
            ast::StmtKind::Expr { expr, semi } => {
                let id = self.check_expr(expr, Expect::Unused);
                let t = self.ety_default(id);
                if t == self.common.never {
                    *diverges = true;
                }
                if *semi && self.is_result_value(t) {
                    self.report_lost_result(t, expr.span);
                    return vec![hir::Stmt::Expr(id)];
                }
                self.check_unused_value(id, t, expr.span, *semi);
                vec![hir::Stmt::Expr(id)]
            }
        }
    }

    /// `T x = e`, `x := e`, `mut T x`, `T x: cond = e`, ...: the type is declared or inferred from the initializer.
    fn check_local_decl(&mut self, decl: LocalDecl, span: Span, diverges: &mut bool) -> hir::Stmt {
        let LocalDecl { modifier, ty, name, cond, init } = decl;
        let (declared, init_id) = self.check_declared_init(ty, init, name);
        let ty = match (declared, init_id) {
            (Some(t), _) => t,
            (None, Some(id)) => self.inferred_local_ty(id, name),
            (None, None) => {
                self.error_because(
                    name.span,
                    format!("`{}` needs a type or an initializer", name.name),
                    "the type of a variable is declared or taken from its initial value",
                    format!("write `T {} = ..`, `T {}` or `{} := ..`", name.name, name.name, name.name),
                );
                self.common.error
            }
        };
        let valueless_loop = declared.is_none()
            && self.is_unit_like(ty)
            && init_id.is_some_and(|id| self.report_valueless_loop(id, &name.name));
        if !valueless_loop {
            self.check_value_ty(ty, span, "a variable");
        }
        if let Some(id) = init_id
            && self.resolve(self.ety(id)) == self.common.never
        {
            *diverges = true;
        }
        let assign = self.assign_instead(name, declared.is_none(), init, ty);
        let l = self.add_var_local(name, ty, modifier);
        let cond = cond.and_then(|c| self.variable_condition(c, name, ty));
        let module = self.module;
        self.b.local_mut(l).cond =
            cond.map(|cond| Box::new(VarCond { name: name.name.clone(), cond, module, derefs: 0 }));
        self.b.info_mut(l).declared_uninit = init.is_none();
        self.declare_local_or_fix(&name.name, l, name.span, assign);
        hir::Stmt::Local { local: l, init: init_id }
    }

    /// The declared type of a variable (if any) and its checked initializer (if any). A generic type written without
    /// type arguments takes them from the initializer (`collections.rs`).
    fn check_declared_init(
        &mut self,
        ty: Option<&ast::Type>,
        init: Option<&ast::Expr>,
        name: &ast::Ident,
    ) -> (Option<TyId>, Option<ExprId>) {
        if let (Some(t), Some(e)) = (ty, init)
            && let Some(def) = self.generic_without_args(t)
        {
            let (id, ty) = self.check_init_inferring_args(def, t, e);
            return (Some(ty), Some(id));
        }
        let declared = ty.map(|t| self.lower_ty(t));
        let init_id = match (declared, init) {
            (Some(t), Some(e)) => {
                let ts = self.ty_str(t);
                let declared = format!("`{}` is declared with type `{ts}` here", name.name);
                let because = ty.map(|a| self.here(a.span, declared));
                Some(self.check_coerce_because(e, t, because))
            }
            (None, Some(e)) => {
                // `r := f()` stores the outcome of a call as a result (D228)
                self.b.outcome_use = OutcomeUse::Store;
                let id = self.check_expr(e, Expect::None);
                self.b.outcome_use = OutcomeUse::Handle;
                Some(id)
            }
            (_, None) => None,
        };
        (declared, init_id)
    }

    /// The fix that turns `x := e` into `x = e` if `x` names a visible variable of the type `ty` that may be
    /// assigned (D152: `:=` always declares a new variable, which may not reuse the name).
    fn assign_instead(&mut self, name: &ast::Ident, shorthand: bool, init: Option<&ast::Expr>, ty: TyId) -> Option<Fix> {
        let (true, Some(e)) = (shorthand, init) else { return None };
        let old = self.visible_local(&name.name, name.span)?;
        let assignable = self.b.local(old).mutable || self.b.info(old).declared_uninit;
        let fits = self.resolve(self.b.local(old).ty) == self.resolve(ty);
        let title = format!("assign the existing `{}` instead", name.name);
        (assignable && fits).then(|| Fix::replace(title, Span::new(name.span.hi, e.span.lo), " = "))
    }

    /// The type of a variable declared without a type: the (defaulted) type of its initializer, which must not
    /// contain `never` (as the type of `none` or `[]` does).
    fn inferred_local_ty(&mut self, init: ExprId, name: &ast::Ident) -> TyId {
        let t = self.ety_default(init);
        if t == self.common.never {
            self.common.error
        } else if self.is_untyped_empty_list(init) {
            self.error_because(
                name.span,
                format!("cannot infer the type of `{}`", name.name),
                "the empty list `[]` has no element to take the element type from",
                format!(
                    "give the element type: `[u8] {0} = []` for a growable array, or `[]u8 {0} = []` for an empty slice",
                    name.name
                ),
            );
            self.common.error
        } else if self.contains_never(t) {
            self.error_because(
                name.span,
                format!("cannot infer the type of `{}`", name.name),
                "a part of the initializer never has a value (e.g. an empty list or `none`)",
                format!("declare the type explicitly: `T {} = ..`", name.name),
            );
            self.common.error
        } else {
            t
        }
    }

    /// Adds a variable declared with `modifier` (not yet in scope).
    pub(super) fn add_var_local(&mut self, name: &ast::Ident, ty: TyId, modifier: ast::DeclModifier) -> LocalId {
        let mutable = matches!(modifier, ast::DeclModifier::Mut | ast::DeclModifier::Sync);
        let l = self.b.add_local(&name.name, ty, mutable, LocalKind::Var, name.span);
        if modifier == ast::DeclModifier::Sync {
            self.b.local_mut(l).sync = true;
        }
        l
    }

    // --------------------------------------------------------------------------------------------
    // unused values (`docs/language-reference/src/expr/blocks.md#statement-termination`)
    // --------------------------------------------------------------------------------------------

    /// Whether the value of an expression with the expectation `ex` is not needed.
    pub(super) fn expects_no_value(&mut self, ex: Expect) -> bool {
        match ex {
            Expect::Unused => true,
            Expect::Coerce(t) => self.resolve(t) == self.common.unit,
            Expect::None | Expect::Hint(_) | Expect::Names(_) => false,
        }
    }

    /// The expression `id`, whose value is not needed: a call of a `@implicit_discardable` function (or `pop`) as an
    /// expression of type `u0` that destroys its result, any other expression as it is.
    pub(super) fn ignoring_result(&mut self, id: ExprId) -> ExprId {
        let t = self.resolve(self.ety(id));
        if self.is_unit_like(t) || !self.is_implicitly_discardable_call(id) {
            return id;
        }
        self.without_value(id)
    }

    /// `{ id; }`: evaluates `id` and destroys its value.
    pub(super) fn without_value(&mut self, id: ExprId) -> ExprId {
        let block = ExprKind::Block(hir::Block { stmts: vec![hir::Stmt::Expr(id)], tail: None });
        self.add_derived_expr(block, self.common.unit, id)
    }

    /// Values must be used: only the last expression of a block is its value, and the result of a statement
    /// `e;` must be `u0`. `discard e` drops a value; the result of a `@implicit_discardable` function (or `pop`) is
    /// dropped without it ([`Self::ignoring_result`]).
    fn check_unused_value(&mut self, id: ExprId, t: TyId, span: Span, semi: bool) {
        if self.is_unit_like(t) {
            return;
        }
        let ts = self.ty_str(t);
        if let Some(note) = self.unused_block_value_note(id) {
            let d = self
                .err(span, format!("unused value of type `{}`", ts))
                .note(note)
                .hint("end the block with a statement, or use `discard e` to evaluate and drop the value");
            self.emit(d);
        } else if !semi {
            self.error_because(
                span,
                format!("unused value of type `{}`", ts),
                "only the last expression of a block is its value",
                "use `discard e` to evaluate and drop a value",
            );
        } else {
            let what = if self.is_call(id) { "result" } else { "value" };
            self.error_because(
                span,
                format!("unused {} of type `{}`", what, ts),
                "a value that is computed but never used is likely a mistake",
                "use `discard e` to evaluate and drop a value",
            );
        }
    }

    /// The note for an unused value of a `for` loop or an `if` without `else` whose block has a value (D65).
    fn unused_block_value_note(&self, id: ExprId) -> Option<&'static str> {
        match &self.ex(id).kind {
            ExprKind::For { collect: Some(_), .. } => {
                Some("a `for` loop whose body has a value collects the values; use the collection or `discard` it")
            }
            _ if self.ends_with_optional_if(id) => {
                Some("an `if` without `else` whose block has a value yields an optional; use it or `discard` it")
            }
            _ => None,
        }
    }

    /// The function called by `id`, looking through `unsafe`, the handling of its error (`!`, `!!`, `catch`) and the
    /// argument temporaries of named arguments.
    fn call_callee(&self, id: ExprId) -> Option<DefId> {
        match &self.ex(id).kind {
            ExprKind::Call { callee, .. } => Some(*callee),
            ExprKind::Block(b) if b.stmts.iter().all(|s| matches!(s, hir::Stmt::Local { .. })) => {
                b.tail.and_then(|t| self.call_callee(t))
            }
            ExprKind::Unsafe(e) => self.call_callee(*e),
            ExprKind::Handle { call, .. } => self.call_callee(*call),
            _ => None,
        }
    }

    fn is_call(&self, id: ExprId) -> bool {
        self.call_callee(id).is_some()
            || matches!(self.ex(id).kind, ExprKind::CallIndirect { .. } | ExprKind::Intrinsic { .. })
    }

    pub(super) fn is_implicitly_discardable_call(&self, id: ExprId) -> bool {
        match self.call_callee(id) {
            Some(d) => self.fn_items.get(&d).is_some_and(|i| Self::has_attr(&i.item.attrs, "implicit_discardable")),
            None => matches!(self.ex(id).kind, ExprKind::Intrinsic { kind: Intrinsic::Pop, .. }),
        }
    }
}
