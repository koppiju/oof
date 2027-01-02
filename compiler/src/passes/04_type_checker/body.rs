//! State of the body being checked (locals, scopes, loops) and its finalization into a `hir::Body`.

use std::borrow::Cow;

use super::Checker;
use super::infer::InferTable;
use super::open_literals::OpenChecks;
use crate::datastructures::capabilities::Caps;
use crate::datastructures::expansions::Origin;
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::hir::{self, ExprId, LocalId, PatId};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::TakenOut;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Fix, Label};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// Facts about a local that only the type checker needs.
#[derive(Debug, Default)]
pub(super) struct LocalInfo {
    /// declared without initializer (an immutable variable may then be assigned once)
    pub declared_uninit: bool,
    /// a `lock` binding: its uses denote the locked place (`*v`), see D42
    pub lock_alias: bool,
    /// the written type of a parameter (for fixes that change it)
    pub declared_ty: Option<Span>,
}

/// An enclosing loop, the target of `break` and `continue`.
#[derive(Debug)]
pub(super) struct LoopCx {
    /// a `loop` (which may be left with a value), not `while`/`for`
    pub is_loop: bool,
    /// the type of the `break` operands seen so far, with the operand that decided it
    pub break_ty: Option<(TyId, Span)>,
    /// the type the loop's value must have (from the context)
    pub coerce_to: Option<TyId>,
    pub has_break: bool,
    /// the loop is the target of a `continue` (a collecting `for` then may skip elements, D65)
    pub has_continue: bool,
    /// where the loop may be left before its end: the `break`s leaving it, the `return`s, error forwards (`!`) and
    /// throws (`oof`) inside it (a consuming `for` loop then destroys the remaining elements, D94)
    pub early_exits: Vec<Span>,
}

impl LoopCx {
    pub(super) fn new(is_loop: bool, coerce_to: Option<TyId>) -> LoopCx {
        LoopCx { is_loop, break_ty: None, coerce_to, has_break: false, has_continue: false, early_exits: Vec::new() }
    }
}

/// The innermost lambda around the code being checked (`expr/lambdas.rs`).
#[derive(Debug, Clone, Copy)]
pub(super) struct LambdaCx {
    /// the first local of the lambda: the locals before it belong to the enclosing code, whose uses are captures
    /// (D169)
    pub first_local: usize,
    /// the return type: the one of the expected function type, or else the type of the first `return` operand
    /// (`None`: not known yet)
    pub ret: Option<TyId>,
    /// the capabilities of the expected function type (D170): the lambda declares them
    pub caps: Caps,
    /// the lambda's error type is inferred from what it forwards and raises (D228): without an expected function
    /// type. The error types are collected in `BodyCx::lambda_errors`
    pub infers_errors: bool,
}

/// The mark in front of the names in [`BodyCx::scopes`] that parts of the user's declaration in generated code declare,
/// with the offset of the part if it is an expression ([`Origin`]): names of different origins are different names even
/// if they are spelled alike (hygiene, `docs/language-reference/src/items/annotations.md#templates`).
pub(super) const SPLICED: char = '\x01';

/// The state of the body (function or global initializer) being checked.
#[derive(Debug, Default)]
pub(super) struct BodyCx {
    pub owner: Option<DefId>,
    pub ret: Option<TyId>,
    /// the error type of the function being checked (`None`: it cannot fail)
    pub error_ty: Option<TyId>,
    pub locals: Vec<hir::LocalDecl>,
    pub local_info: Vec<LocalInfo>,
    pub exprs: Vec<hir::Expr>,
    pub pats: Vec<hir::Pat>,
    /// see [`hir::Body::unresolved_names`]
    pub unresolved_names: Vec<(Span, TyId)>,
    /// see [`hir::Body::folded_constants`]
    pub folded_constants: Vec<(ExprId, DefId)>,
    /// see [`hir::Body::pattern_constants`]
    pub pattern_constants: Vec<hir::PatternConstant>,
    /// the patterns written with constants whose values are choices of the program (`expr/exhaustiveness.rs`)
    pub constant_keys: FxHashMap<PatId, super::expr::ConstantKey>,
    /// the pattern of the arm being checked, if the arm has no guard: a comparison can become its guard
    /// (`expr/constant_patterns.rs`)
    pub unguarded_pattern: Option<Span>,
    /// whether the pattern being checked names a constant that a later stage of compile-time evaluation computes
    pub unknown_pattern: bool,
    /// whether the reachability of an arm is examined for all values that its constants could have
    pub constants_open: bool,
    pub params: Vec<LocalId>,
    /// the locals in scope by name, those declared by a part of the user in generated code after a mark ([`SPLICED`])
    pub scopes: Vec<FxHashMap<String, LocalId>>,
    pub loops: Vec<LoopCx>,
    /// the `unsafe` expressions around the code being checked, innermost last
    pub unsafe_blocks: Vec<Span>,
    pub this_local: Option<LocalId>,
    /// nesting depth of `context` blocks
    pub context_depth: u32,
    /// the error types that the lambda being checked forwards and raises, if it infers its error type (D228)
    pub lambda_errors: Vec<TyId>,
    /// the expressions by which a lambda with an inferred error type fails (`oof e`, `f()!`), with the types of their
    /// errors: they are converted to the union of all errors once it is known (`Checker::widen_failures`)
    pub lambda_failures: Vec<(ExprId, TyId)>,
    /// the body is probed for the errors of the function's inferred error set (D249, `inferred_errors.rs`): it has no
    /// error type, its errors are collected in `Checker::probed_errors`
    pub infers_errors: bool,
    /// what the outermost expression being checked does with a call's outcome: stored as a result in the initializer
    /// of a variable without a declared type (`r := f()`, D228) and in a scrutinee matched by `Result` patterns
    /// (`Ok(v) = f()`). Only the outermost expression sees it
    pub outcome_use: OutcomeUse,
    /// the operand of the `&` or the place of the `lock` target being checked, which alone may be `sync` storage
    pub sync_operand: Option<super::expr::sync_access::SyncOperand>,
    /// the `lock` blocks around the code being checked, innermost last (inner locks, D142)
    pub held_locks: Vec<super::expr::inner_locks::HeldBlock>,
    /// the uses of `lock` bindings that name the places of inner locks (D142)
    pub navigations: FxHashSet<ExprId>,
    /// the errors of the order of inner locks found so far, by the binding of their root lock
    pub inner_order_errors: Vec<super::expr::inner_order::OrderError>,
    /// the innermost enclosing lambda
    pub lambda: Option<LambdaCx>,
    /// the sources of the expected types of the expressions at these spans (see `sources.rs`)
    pub expected_because: Vec<(Span, Label)>,
    /// the string patterns of the pattern being checked, which its arm tests in its guard (D167, `string_patterns.rs`)
    pub string_patterns: Vec<StringPattern>,
    /// the variables that the patterns of the guards around the code being checked bind by value: until the arm is taken
    /// they denote the matched parts themselves, which the guard may change (`expr/for_loops.rs`)
    pub guard_bindings: Vec<LocalId>,
    /// the bindings that hold a value a pattern took out of a place (D173)
    pub taken_out_bindings: Vec<TakenOut>,
    /// the bindings that hold a mutable link copied out of a shared global, which only reads (`shared_globals.rs`)
    pub shared_global_links: Vec<(LocalId, DefId)>,
    /// what the `OptBind` nodes of the optional chains being checked stand for (`expr/optionals.rs`)
    pub chain_payloads: FxHashMap<NodeId, ChainPayload>,
    /// the bindings of `catch e { .. }`: their errors have error traces whatever their type (D227)
    pub caught_errors: FxHashSet<LocalId>,
    /// the operand of the `catch` being checked if it is an operation whose last operand may be the call meant
    /// (`*s.get(7) catch ..`, `a + f() catch ..`): its unhandled calls explain that the `catch` applies to the whole
    /// operand (D241)
    pub catch_operand: Option<CatchOperand>,
    /// the left operand of the innermost `else` operator being checked, for the errors of calls in it that `else` was
    /// meant to handle (`expr/else_errors.rs`)
    pub else_operand: Option<ElseOperand>,
    /// the calls of `Index::index` that stand for `x[k]` on a user type: a change of the element turns them into
    /// calls of `IndexMut::index_mut` (`expr/user_index.rs`)
    pub index_calls: FxHashSet<ExprId>,
    /// the checks of types with an open literal, which are repeated for the type it takes (`open_literals.rs`)
    pub open_checks: OpenChecks,
}

/// What the outermost expression being checked does with the outcome of a fallible call (D228).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum OutcomeUse {
    /// it must be handled (`catch`, `!`, `!!`)
    #[default]
    Handle,
    /// it is stored as a `Result[T, E]` value (`r := f()`, `Ok(v) = f()`)
    Store,
    /// it must be handled, and it is the scrutinee of a pattern (written at the span) that is no `Result` pattern:
    /// the error suggests matching `Ok(..)` instead
    NonResultPattern(Span),
}

/// What the operand of a `?.` / `?->` in an optional chain stands for while the rest of the chain is checked.
#[derive(Debug, Clone, Copy)]
pub(super) enum ChainPayload {
    /// the hidden binding of the payload
    Bound(LocalId),
    /// the operand itself, checked already: it was not an optional (reported), so the chain goes on with its value
    Operand(ExprId),
}

/// The operand of a `catch` that is a prefix or binary operation (`*s.get(7)` in `*s.get(7) catch ..`, D241).
#[derive(Debug, Clone, Copy)]
pub(super) struct CatchOperand {
    /// the whole operand
    pub operand: Span,
    /// its last operand, which the `catch` was probably meant for (`s.get(7)`, `f()` in `a + f()`)
    pub inner: Span,
    /// whether an unhandled call in it was reported with the explanation, which makes further errors redundant
    pub explained: bool,
}

/// The left operand of an `else` operator (`a` in `a else b`, D222).
#[derive(Debug, Clone, Copy)]
pub(super) struct ElseOperand {
    /// the operand, without parentheses around it
    pub operand: Span,
    /// the keyword `else`
    pub keyword: Span,
    /// whether the operand is an optional chain
    pub chain: bool,
}

/// A string literal pattern (or `|` of them): the hidden binding of the matched `[]char` part and the texts it may
/// equal.
#[derive(Debug, Clone)]
pub(super) struct StringPattern {
    pub local: LocalId,
    pub texts: Vec<Vec<u8>>,
    pub span: Span,
    pub origin: NodeId,
}

impl BodyCx {
    pub(super) fn new(owner: DefId, ret: TyId) -> BodyCx {
        BodyCx { owner: Some(owner), ret: Some(ret), ..Default::default() }
    }

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(FxHashMap::default());
    }

    pub(super) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    /// Adds a local (not yet in scope, see `declare`).
    pub(super) fn add_local(
        &mut self,
        name: &str,
        ty: TyId,
        mutable: bool,
        kind: hir::LocalKind,
        span: Span,
    ) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(hir::LocalDecl { name: name.to_string(), ty, mutable, kind, sync: false, cond: None, span });
        self.local_info.push(LocalInfo::default());
        id
    }

    /// Binds `name` in the innermost scope (no checks).
    pub(super) fn declare(&mut self, name: &str, local: LocalId) {
        if let Some(s) = self.scopes.last_mut() {
            s.insert(name.to_string(), local);
        }
    }

    pub(super) fn local(&self, l: LocalId) -> &hir::LocalDecl {
        &self.locals[l.0 as usize]
    }

    pub(super) fn local_mut(&mut self, l: LocalId) -> &mut hir::LocalDecl {
        &mut self.locals[l.0 as usize]
    }

    pub(super) fn info(&self, l: LocalId) -> &LocalInfo {
        &self.local_info[l.0 as usize]
    }

    pub(super) fn info_mut(&mut self, l: LocalId) -> &mut LocalInfo {
        &mut self.local_info[l.0 as usize]
    }

    pub(super) fn pat(&self, p: PatId) -> &hir::Pat {
        &self.pats[p.0 as usize]
    }

    /// The innermost local named `name` in scope.
    pub(super) fn lookup(&self, name: &str) -> Option<LocalId> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }

    /// Whether `l` is a local of the code around the innermost enclosing lambda: a use of it is a capture.
    pub(super) fn is_capture(&self, l: LocalId) -> bool {
        self.lambda.is_some_and(|cx| (l.0 as usize) < cx.first_local)
    }
}

impl<'p> Checker<'p> {
    pub(super) fn add_expr(&mut self, kind: hir::ExprKind, ty: TyId, span: Span, origin: NodeId) -> ExprId {
        let id = ExprId(self.b.exprs.len() as u32);
        self.b.exprs.push(hir::Expr { kind, ty, span, origin });
        id
    }

    pub(super) fn add_pat(&mut self, kind: hir::PatKind, ty: TyId, span: Span, origin: NodeId) -> PatId {
        let id = PatId(self.b.pats.len() as u32);
        self.b.pats.push(hir::Pat { kind, ty, span, origin });
        id
    }

    /// The type of an expression (possibly containing inference variables).
    pub(super) fn ety(&self, id: ExprId) -> TyId {
        self.b.exprs[id.0 as usize].ty
    }

    /// The type of an expression with its inference variables resolved, binding unbound ones to their defaults.
    pub(super) fn ety_default(&mut self, id: ExprId) -> TyId {
        let t = self.ety(id);
        self.resolve_default(t)
    }

    pub(super) fn ex(&self, id: ExprId) -> &hir::Expr {
        &self.b.exprs[id.0 as usize]
    }

    /// Adds an expression derived from `of` (a dereference, link or conversion inserted by the checker), with
    /// the span and origin of `of`.
    pub(super) fn add_derived_expr(&mut self, kind: hir::ExprKind, ty: TyId, of: ExprId) -> ExprId {
        let (span, origin) = (self.ex(of).span, self.ex(of).origin);
        self.add_expr(kind, ty, span, origin)
    }

    /// The dereference `*e` of a link, owner or raw pointer `e` with target type `target`.
    pub(super) fn deref_expr(&mut self, e: ExprId, target: TyId) -> ExprId {
        self.add_derived_expr(hir::ExprKind::Deref(e), target, e)
    }

    /// An `ExprKind::Error` node, after the error has been reported.
    pub(super) fn error_expr(&mut self, span: Span, origin: NodeId) -> ExprId {
        let e = self.common.error;
        self.add_expr(hir::ExprKind::Error, e, span, origin)
    }

    /// Reports `d` and returns an error expression at its location.
    pub(super) fn reject(&mut self, d: Diag, origin: NodeId) -> ExprId {
        let span = d.span;
        self.emit(d);
        self.error_expr(span, origin)
    }

    /// Reports `what` (e.g. "methods as values are") as not supported yet and returns an error expression.
    pub(super) fn unsupported_expr(&mut self, span: Span, origin: NodeId, what: &str) -> ExprId {
        self.unsupported(span, what);
        self.error_expr(span, origin)
    }

    /// Declares a new local in the innermost scope. Names are never shadowed (D152): a local must not have the
    /// name of a parameter or of a local visible at this point, nor of an item visible in the module.
    pub(super) fn declare_local(&mut self, name: &str, local: LocalId, span: Span) {
        self.declare_local_or_fix(name, local, span, None);
    }

    /// [`Self::declare_local`], offering `assign` (rewriting the declaration into an assignment of the visible
    /// variable) if the name is taken by one.
    pub(super) fn declare_local_or_fix(&mut self, name: &str, local: LocalId, span: Span, assign: Option<Fix>) {
        if name == "_" {
            return;
        }
        if let Some(first) = self.visible_local(name, span) {
            let decl = self.b.local(first);
            let (first_span, is_param) = (decl.span, decl.kind == hir::LocalKind::Param);
            let same_scope = self.b.scopes.last().is_some_and(|s| s.contains_key(&*self.scope_name(name, span)));
            let msg = match (same_scope, is_param) {
                (true, _) => format!("`{name}` is already declared in this scope"),
                (false, true) => format!("`{name}` is a parameter of this function"),
                (false, false) => format!("`{name}` is already declared in an enclosing block"),
            };
            let what = if is_param { "the parameter" } else { "the variable" };
            let mut d = self
                .err(span, msg)
                .local_label(first_span, format!("{what} `{name}` is declared here"))
                .local_label(span, format!("this declares a second variable named `{name}`"))
                .note("names are not shadowed in oof: a name denotes one variable in the whole function from its declaration on")
                .hint(format!("rename it, or assign the existing variable with `{name} = ..`"));
            if let Some(fix) = assign {
                d = d.fix(fix);
            }
            self.emit(d);
        } else {
            self.check_not_an_item(name, span);
        }
        self.declare_name(name, local, span);
    }

    /// Binds the name `name`, written at `span`, in the innermost scope (no checks).
    pub(super) fn declare_name(&mut self, name: &str, local: LocalId, span: Span) {
        let name = self.scope_name(name, span).into_owned();
        self.b.declare(&name, local);
    }

    /// The innermost local in scope that `name`, written at `span`, denotes.
    pub(super) fn local_at(&self, name: &str, span: Span) -> Option<LocalId> {
        self.b.lookup(&self.scope_name(name, span))
    }

    /// `name`, written at `span`, as [`BodyCx::scopes`] stores it.
    fn scope_name<'n>(&self, name: &'n str, span: Span) -> Cow<'n, str> {
        match self.program.expansions.origin_at(self.module, span) {
            Origin::Own => Cow::Borrowed(name),
            Origin::User => Cow::Owned(format!("{SPLICED}{name}")),
            Origin::UserExpr(at) => Cow::Owned(format!("{SPLICED}{at}{SPLICED}{name}")),
        }
    }

    /// The local or parameter named `name` (at `span`) that is visible here and belongs to the innermost lambda or function (a
    /// local of the code around a lambda may be shadowed in the lambda).
    pub(super) fn visible_local(&self, name: &str, span: Span) -> Option<LocalId> {
        self.local_at(name, span).filter(|l| !self.b.is_capture(*l) && self.b.local(*l).kind != hir::LocalKind::This)
    }

    /// Reports a local or parameter `name` declared at `span` that has the name of an item visible in the module. Generated
    /// code may give its variables the names of the fields, whatever items there are: only conditions of the fields can
    /// see them, where the name is the field anyway.
    pub(super) fn check_not_an_item(&mut self, name: &str, span: Span) {
        if self.program.expansions.origin_at(self.module, span) == Origin::User {
            return;
        }
        let Some(binding) = self.program.lookup_at(self.module, name, span) else { return };
        let (what, at) = match binding {
            Binding::Def(d) => {
                let def = self.program.def(d);
                (format!("{} `{name}`", def.kind.described()), Some((def.module, def.span)))
            }
            Binding::Fns(fs) => {
                let def = self.program.def(fs[0]);
                (format!("the function `{name}`"), Some((def.module, def.span)))
            }
            Binding::Module(_) => (format!("the module `{name}`"), None),
        };
        let mut d = self.err(span, format!("`{name}` is already the name of {what}")).local_label(
            span,
            format!("this variable would hide {what}"),
        );
        if let Some((module, at)) = at {
            d = d.label(module, at, format!("{what} is declared here"));
        }
        let d = d
            .note("names are not shadowed in oof: a variable cannot take the name of a visible item")
            .hint("rename the variable");
        self.emit(d);
    }

    /// Resolves inference variables in a type, deeply. Unbound variables stay variables.
    pub(super) fn resolve(&mut self, ty: TyId) -> TyId {
        self.resolve_inner(ty, false)
    }

    /// Resolves inference variables in a type, binding unbound variables to their default types.
    pub(super) fn resolve_default(&mut self, ty: TyId) -> TyId {
        self.resolve_inner(ty, true)
    }

    /// Resolves every part of `ty`, whatever kind of type it is a part of: a variable that is missed here never gets its type.
    fn resolve_inner(&mut self, ty: TyId, default: bool) -> TyId {
        let infer = &mut self.infer;
        self.types.map_ty(ty, &mut |types, t| {
            let v = InferTable::var_of(types, t)?;
            let found = infer.shallow(types, t);
            let open = InferTable::var_of(types, found).is_some();
            Some(if open && default { infer.bind_default(types, v) } else { found })
        })
    }

    /// Finalizes the current body: resolves all inference variables (defaulting the remaining ones) and types the
    /// literals accordingly.
    pub(super) fn finish_body(&mut self, value: ExprId) -> hir::Body {
        for i in 0..self.b.exprs.len() {
            let ty = self.resolve_default(self.b.exprs[i].ty);
            self.b.exprs[i].ty = ty;
            let mut kind = std::mem::replace(&mut self.b.exprs[i].kind, hir::ExprKind::Error);
            kind.visit_types_mut(&mut |t| *t = self.resolve_default(*t));
            self.b.exprs[i].kind = kind;
            // an integer literal that became a float (`f64 x = 1`); negative values are stored as two's complement
            if let hir::ExprKind::Lit(hir::Lit::Int(v)) = self.b.exprs[i].kind
                && matches!(self.types.kind(ty), TyKind::Float(_))
            {
                let f = if v >> 127 == 1 { v as i128 as f64 } else { v as f64 };
                self.b.exprs[i].kind = hir::ExprKind::Lit(hir::Lit::Float(f));
            }
        }
        for i in 0..self.b.locals.len() {
            let ty = self.resolve_default(self.b.locals[i].ty);
            self.b.locals[i].ty = ty;
            if let Some(mut c) = self.b.locals[i].cond.take() {
                c.cond.expr.map_types(&mut |t| self.resolve_default(t));
                self.b.locals[i].cond = Some(c);
            }
        }
        for i in 0..self.b.pats.len() {
            let ty = self.resolve_default(self.b.pats[i].ty);
            self.b.pats[i].ty = ty;
            if let hir::PatKind::Member { member, pat } = self.b.pats[i].kind {
                self.b.pats[i].kind = hir::PatKind::Member { member: self.resolve_default(member), pat };
            }
        }
        self.check_open_types();
        let b = std::mem::take(&mut self.b);
        if let Some(owner) = b.owner
            && !b.taken_out_bindings.is_empty()
        {
            self.taken_out.insert(owner, b.taken_out_bindings.clone());
        }
        hir::Body {
            owner: b.owner.expect("body without owner"),
            params: b.params,
            locals: b.locals,
            exprs: b.exprs,
            pats: b.pats,
            value,
            unresolved_names: b.unresolved_names.into_iter().map(|(s, t)| (s, self.resolve_default(t))).collect(),
            folded_constants: b.folded_constants,
            pattern_constants: b.pattern_constants,
            post_check: None,
        }
    }
}
