//! Error handling (`docs/language-reference/src/errors.md`): every call of a fallible function is handled at the call site, by
//! `catch` (with or without binding the error), by forwarding with postfix `!` or by panicking with postfix `!!`;
//! `oof` throws a variant (or panics with it, `oof::E!!`).
//!
//! A call of a fallible function `T f(..) !E` has the type `Result { ok: T, err: E }` and is only accepted
//! as the operand of a handler, which produces a `Handle` node of type `T` (`catch`: the join of `T` and the
//! handler's type). Forwarding and throwing require the error to be in the error type of the current function.

use super::methods::MemberCall;
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ErrorText, ExprId, ExprKind, Handler, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, is_finish_try_print, written_callee};
use crate::passes::type_checker::body::CatchOperand;
use crate::passes::type_checker::coerce::Allocating;
use crate::passes::type_checker::{Checker, path_str};
use crate::utils::diag::{Diag, Edit, Fix};

/// A checked call of a fallible function.
pub(super) struct FallibleCall {
    pub call: ExprId,
    /// the type of the success value
    pub value: TyId,
    /// the error type of the callee
    pub error_ty: TyId,
}

/// Why the function being checked cannot fail with some errors ([`Checker::cannot_fail_with`]).
struct CannotFail {
    /// the error, without hints
    error: Diag,
    /// the ways out: the errors are handled, or the function may fail with them
    hint: String,
    /// the hint without the part about handling the errors, if anything is left
    allow: Option<String>,
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // fallible calls
    // --------------------------------------------------------------------------------------------

    /// Checks a call expression (of a function, method or function pointer) without requiring it to be handled;
    /// `None` if `e` is no call.
    /// `ex` is the expectation of the call's (success) value.
    pub(super) fn check_call_expr(&mut self, e: &ast::Expr, ex: Expect) -> Option<ExprId> {
        let e = unparen(e);
        let (span, origin) = (e.span, e.id);
        match &e.kind {
            ast::ExprKind::Call { callee, args } => Some(self.check_call(callee, args, ex, span, origin)),
            ast::ExprKind::MethodCall { receiver, op, name, type_args, args } => {
                let call = MemberCall { receiver, op: *op, name, type_args, args };
                Some(self.check_method_call(call, ex, span, origin))
            }
            _ => None,
        }
    }

    /// The fallible call `call` is not handled: reports it and returns an error expression. Other expressions are
    /// returned unchanged. `pattern`: the pattern (no `Result` pattern) that the call is the scrutinee of.
    pub(super) fn require_handled(&mut self, call: ExprId, pattern: Option<Span>) -> ExprId {
        let TyKind::Result { ok: value, err: error_ty } = self.kind_of(self.ety(call)) else { return call };
        let (span, origin) = (self.ex(call).span, self.ex(call).origin);
        let msg = format!("unhandled errors of `{}` from {}", self.ty_str(error_ty), self.callee_desc(call));
        let d = self
            .err(span, msg)
            .note("a call of a function with an error clause either returns its value or fails with an error");
        let d = match self.b.catch_operand.filter(|c| c.inner.lo <= span.lo && span.hi <= c.inner.hi) {
            Some(c) => {
                self.b.catch_operand = Some(CatchOperand { explained: true, ..c });
                let (written, inner) = (self.source_text(c.operand), self.source_text(c.inner));
                let before = self.source_text(Span::new(c.operand.lo, c.inner.lo));
                // `new(..)` would read as a call: a word operator keeps its space
                let space = if before.ends_with(char::is_alphanumeric) { " " } else { "" };
                let parenthesized = format!("{before}{space}({inner} catch ..)");
                d.local_label(c.operand, format!("the `catch` after it handles `{written}`, not the call"))
                    .note("`catch` binds as loosely as `else`: it handles the whole expression to its left")
                    .hint(format!("put the operand and the handler in parentheses: `{parenthesized}`"))
            }
            None => match pattern {
                Some(pat) => {
                    let (call_text, pat_text) = (self.source_text(span), self.source_text(pat));
                    d.local_label(pat, format!("`{pat_text}` matches the value of the call, which may not exist"))
                        .note("only `Ok(..)` and `Err(..)` patterns match the outcome of a call, as a `Result` value")
                        .hint(format!(
                            "match the outcome with `Ok(x)` / `Err(e)` patterns (`if Ok(x) = {call_text} {{ .. }}`), \
                             or handle the errors first: `{call_text} catch {{ .. }}`, `{call_text}!` or `{call_text}!!`"
                        ))
                }
                None => {
                    let optional = self.is_optional(value);
                    match self.call_before_else(span, span.hi, optional) {
                        Some(e) => {
                            let when = match e.optional {
                                true => "if only `none` should reach the `else`",
                                false => "without an `else`",
                            };
                            e.explain(d.hint(format!("forward the errors with `!`, or panic with `!!`, {when}")))
                        }
                        None => d.hint("handle the errors with `catch { .. }`, forward them with `!`, or panic with `!!`"),
                    }
                }
            },
        };
        self.reject(d, origin)
    }

    /// "call to `f`" or "call through a function pointer", for diagnostics.
    fn callee_desc(&self, call: ExprId) -> String {
        match hir::called_fn(&self.b.exprs, call) {
            Some(f) if is_finish_try_print(self.program, f) => {
                format!("call to `{}`", written_callee(&self.source_text(self.ex(call).span)))
            }
            Some(f) => match self.ctor_desc(f) {
                Some(ctor) => format!("call to {}", ctor),
                None => format!("call to `{}`", self.program.def(f).name),
            },
            None => "call through a function pointer".into(),
        }
    }

    /// Checks the operand of `catch`, `!` or `!!` (named `what`, an operator written at `operator`): it must be a
    /// call of a fallible function. `None` after an error.
    fn check_fallible_call(&mut self, e: &ast::Expr, what: &str, operator: Option<Span>) -> Option<FallibleCall> {
        let call = match self.check_call_expr(e, Expect::None) {
            Some(c) => c,
            None => self.check_expr(e, Expect::None),
        };
        let outcome = self.outcome_of(call, e);
        if outcome.is_some() {
            return outcome;
        }
        let ty = self.ety(call);
        match self.kind_of(ty) {
            TyKind::Error => None,
            // the operand of `catch` is a prefix operation whose call was explained already
            _ if self.b.catch_operand.is_some_and(|c| c.explained) => None,
            kind => {
                let ts = self.ty_str(ty);
                // `opt!!` was the unwrap of optionals before 0.0.2
                let unwrap = matches!(kind, TyKind::Optional(_)) && what == "`!!`";
                let hint = if unwrap { "; unwrap an optional with `?!`" } else { "" };
                let msg = format!(
                    "{} can only be applied to a call of a fallible function, found a value of type `{}`{}",
                    what, ts, hint
                );
                let d = self.err(e.span, msg).note("only a call of a function with an error clause (`!E`) can fail");
                let d = match self.try_form_hint(d, call, e) {
                    Ok(explained) => {
                        self.emit(explained);
                        return None;
                    }
                    Err(d) => d,
                };
                let remove = format!("remove {what}: the value cannot fail");
                let d = match operator {
                    Some(span) if unwrap => d.fix(Fix::replace("replace `!!` by `?!`", span, "?!")),
                    Some(span) => d.fix(Fix::replace(remove, span, "")),
                    None => d.hint(remove),
                };
                self.emit(d);
                None
            }
        }
    }

    /// The outcome that the value of the expression `e`, checked as `call`, is or holds: of the call of a fallible
    /// function, a stored result, or another `Fallible` value (D228). `None` for other values.
    pub(super) fn outcome_of(&mut self, call: ExprId, e: &ast::Expr) -> Option<FallibleCall> {
        let ty = self.ety_default(call);
        if let Some((value, error_ty)) = self.result_parts(ty) {
            return Some(FallibleCall { call, value, error_ty });
        }
        match self.kind_of(ty) {
            TyKind::Result { ok: value, err: error_ty } => return Some(FallibleCall { call, value, error_ty }),
            TyKind::Error => return None,
            _ => {}
        }
        // any other `Fallible` value is handled through its outcome, `X::into_result(x)`
        let (tr, member) = (self.lang.fallible?, self.lang.into_result?);
        if !self.implements(ty, tr) {
            return None;
        }
        let outcome = self.trait_call(member, (ty, tr), vec![call], e.span, e.id);
        match self.kind_of(self.ety(outcome)) {
            TyKind::Result { ok: value, err: error_ty } => Some(FallibleCall { call: outcome, value, error_ty }),
            _ => None,
        }
    }

    /// The error that `operator` destroys an error of the linear type `error_ty` of the call at `span`.
    pub(super) fn dropped_linear_error(&mut self, error_ty: TyId, operator: &str, span: Span) -> Diag {
        let ts = self.ty_str(error_ty);
        self.err(span, format!("the error of type `{ts}` must be consumed, but `{operator}` drops it"))
            .note(format!("`{ts}` is linear: its values must be consumed explicitly"))
    }

    /// Whether `ty` is an optional type.
    pub(super) fn is_optional(&mut self, ty: TyId) -> bool {
        matches!(self.kind_of(ty), TyKind::Optional(_))
    }

    /// `d`, the error that the handled expression `e` (checked as `call`) cannot fail, explained for a call of a
    /// function `f` that panics on a rare failure while its sibling `try_f` returns the error (D218: `f->close()`
    /// and `f->try_close()`): the note says so, and the fix calls `try_f`, keeping the handler. `d` unchanged as
    /// the error for other expressions.
    fn try_form_hint(&mut self, d: Diag, call: ExprId, e: &ast::Expr) -> Result<Diag, Diag> {
        let Some(f) = hir::called_fn(&self.b.exprs, call) else { return Err(d) };
        let name = self.program.def(f).name.clone();
        let try_name = format!("try_{name}");
        let Some(sibling) = self.try_sibling(f, &try_name) else { return Err(d) };
        let Some(name_span) = callee_name_span(e) else { return Err(d) };
        let label = format!("`{try_name}` is declared here: it returns the error instead");
        Ok(
            d.with_label(self.def_label(sibling, label))
                .note(format!(
                    "`{name}` has no error clause: its failure is rare, so it panics with the error instead of returning \
                     it, and `{try_name}` returns it"
                ))
                .fix(Fix::replace(format!("call `{try_name}` to handle the error"), name_span, try_name)),
        )
    }

    /// The error for the optional pattern `pat` tested against `e` (checked as `s`, of the non-optional type `ty`)
    /// when `e` calls a function `f` whose sibling `try_f` returns an optional (`io::readln()` returns empty text at
    /// the end of the input, `io::try_readln()` returns `none`): it names the sibling, and the fix calls
    /// `try_f(..)!!`. `None` for other patterns and expressions.
    pub(super) fn optional_pattern_on_plain_form(
        &mut self,
        pat: &ast::Pat,
        e: &ast::Expr,
        s: ExprId,
        ty: TyId,
    ) -> Option<Diag> {
        if !matches!(pat.kind, ast::PatKind::Some(_) | ast::PatKind::None)
            || matches!(self.kind_of(ty), TyKind::Optional(_) | TyKind::Error)
        {
            return None;
        }
        let f = hir::called_fn(&self.b.exprs, s)?;
        let name = self.program.def(f).name.clone();
        let try_name = format!("try_{name}");
        let sibling = self.try_sibling(f, &try_name)?;
        let ret = self.fns.get(&sibling)?.ret;
        if !matches!(self.kind_of(ret), TyKind::Optional(_)) {
            return None;
        }
        let name_span = callee_name_span(e)?;
        let (ts, rs) = (self.ty_str(ty), self.ty_str(ret));
        let edits = vec![
            Edit { span: name_span, text: try_name.clone() },
            Edit { span: Span::new(e.span.hi, e.span.hi), text: "!!".into() },
        ];
        let title = format!("call `{try_name}` with `!!` and test its optional result");
        Some(
            self.err(pat.span, format!("mismatched types: expected `{ts}`, found an optional pattern"))
                .with_label(self.def_label(sibling, format!("`{try_name}` is declared here: it returns `{rs}`")))
                .note(format!(
                    "`{name}` returns `{ts}`, not an optional: it cannot tell the caller that there is no value, \
                     while `{try_name}` returns `none` then (and an error instead of panicking)"
                ))
                .fix(Fix { title, edits }),
        )
    }

    /// The fallible function `try_name` next to `f`: a member of the same type for an associated function or
    /// method, else a function of the same module. Among overloads, the one with as many parameters as `f` is
    /// preferred (`try_readln(prompt)` for `readln(prompt)`).
    fn try_sibling(&mut self, f: DefId, try_name: &str) -> Option<DefId> {
        let self_ty = self.fns.get(&f).and_then(|sig| sig.self_ty);
        let candidates = if let Some(ty) = self_ty {
            let owner = match self.kind_of(ty) {
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } => def,
                _ => return None,
            };
            self.program.assoc_fns(owner, try_name)
        } else {
            let module = self.program.def(f).module;
            match self.program.module(module).names.get(try_name) {
                Some(Binding::Def(d)) => vec![*d],
                Some(Binding::Fns(fs)) => fs.clone(),
                _ => return None,
            }
        };
        let arity = |d: &DefId| self.fns.get(d).map(|sig| sig.params.len());
        let fallible: Vec<DefId> =
            candidates.into_iter().filter(|d| self.fns.get(d).is_some_and(|sig| sig.error_ty.is_some())).collect();
        fallible.iter().copied().find(|d| arity(d) == arity(&f)).or_else(|| fallible.first().copied())
    }

    /// The function being checked may fail with the errors of the error type `error_ty`, which `oof` throws at `span`
    /// (see [`Self::cannot_fail_with`]).
    fn check_may_throw(&mut self, error_ty: TyId, span: Span) {
        if let Some(CannotFail { error, hint, .. }) = self.cannot_fail_with(error_ty, "throw", span) {
            self.emit(error.hint(hint));
        }
    }

    /// Why the function being checked cannot fail with the errors of the error type `error_ty` (`verb`: "forward" with
    /// `!`, "throw" with `oof`), if it cannot: it must have an error clause that includes `error_ty`, and the code must
    /// not be inside a `context` block.
    fn cannot_fail_with(&mut self, error_ty: TyId, verb: &str, span: Span) -> Option<CannotFail> {
        let set = self.ty_str(error_ty);
        let action = format!("cannot {} errors of `{}`", verb, set);
        if self.b.context_depth > 0 {
            let error = self
                .err(span, format!("{} out of a spawned block", action))
                .note("a spawned block runs on another thread; its errors cannot reach the function that spawned it");
            let hint = "handle the errors in the block with `catch { .. }`, or end the block with the failing call: its \
                        result becomes the value of the future";
            return Some(CannotFail { error, hint: hint.into(), allow: None });
        }
        let own = self.b.error_ty;
        match own {
            // a lambda without an expected function type fails with what it forwards and raises (D228)
            None if self.record_inferred_error(error_ty) => None,
            None if self.b.lambda.is_some() => {
                let error = self
                    .err(span, format!("{}: a lambda cannot fail where its function type has no error type", action))
                    .note("the lambda is used as a function of the expected type, which cannot fail");
                let allow = "expect a type that can fail: `fn T (..) !E`";
                let hint = format!("handle the errors in the lambda with `catch {{ .. }}`, or {allow}");
                Some(CannotFail { error, hint, allow: Some(allow.into()) })
            }
            None if self.in_default_value() => {
                let error = self.err(span, format!("{action} out of a default value")).note(
                    "a default value is an argument, computed by the caller: it can neither fail in place of the \
                     function nor of the caller",
                );
                let hint = "handle the errors in the default value: `catch ..`, or `!!` to panic";
                Some(CannotFail { error, hint: hint.into(), allow: None })
            }
            None => {
                let ret = self.return_type_label();
                let error = self
                    .err(span, format!("{}: this function has no error clause", action))
                    .with_label_opt(ret)
                    .note("only a function declared with an error clause (`!E`) can fail");
                let hint = format!("declare the errors of the function: `T f(..) !{}`", set);
                Some(CannotFail { error, allow: Some(hint.clone()), hint })
            }
            Some(own) if !self.error_fits(error_ty, own) => {
                let joined = self.error_union_of(&[own, error_ty]).map(|u| self.ty_str(u)).unwrap_or_default();
                let own = self.ty_str(own);
                let msg = format!("{}: `{}` is not a subset of `{}`, the error type of this function", action, set, own);
                let clause = self.error_clause_label();
                let error = self
                    .err(span, msg)
                    .with_label_opt(clause)
                    .note(format!("the function may only fail with the errors of `{own}`"));
                let allow = format!("add the errors of `{set}` to the clause (`!{joined}`)");
                Some(CannotFail { error, hint: format!("{allow}, or handle them with `catch`"), allow: Some(allow) })
            }
            Some(_) => None,
        }
    }

    // --------------------------------------------------------------------------------------------
    // handlers
    // --------------------------------------------------------------------------------------------

    /// `call catch [e] { .. }` and `call catch v` (D241): the type is determined as for `if c { v } else { handler }`
    /// with the call's success value `v` (`docs/language-reference/src/errors.md#catch`), so a value of the payload
    /// type is converted as a branch is (`Result[?u32, E] catch 0` gives `?u32`).
    pub(super) fn check_catch(
        &mut self,
        expr: &ast::Expr,
        handler: &ast::CatchHandler,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let operand = last_operand(expr).map(|inner| CatchOperand { operand: expr.span, inner, explained: false });
        let outer = std::mem::replace(&mut self.b.catch_operand, operand);
        let fc = self.check_fallible_call(expr, "`catch`", None);
        self.b.catch_operand = outer;
        self.b.push_scope();
        let error_ty = fc.as_ref().map(|c| c.error_ty).unwrap_or(self.common.error);
        let (binding, handled) = match handler {
            ast::CatchHandler::Block { binding, block } => (binding.as_ref(), Ok(block)),
            ast::CatchHandler::Value(value) => (None, Err(&**value)),
        };
        if binding.is_none() && !self.is_affine(error_ty) {
            // a linear error cannot be destroyed implicitly (D228)
            let d = self.dropped_linear_error(error_ty, "catch", expr.span);
            self.emit(d.hint("bind and consume it: `catch e { .. }`"));
        }
        let binding = binding.map(|b| {
            let l = self.b.add_local(&b.name, error_ty, false, LocalKind::Binding, b.span);
            self.declare_local(&b.name, l, b.span);
            self.b.caught_errors.insert(l);
            l
        });
        let (block, handler_span, what) = match handled {
            Ok(block) => (self.check_block(block, ex), block.span, "the `catch` block"),
            Err(value) => (self.check_expr(value, ex), value.span, "the value after `catch`"),
        };
        self.b.pop_scope();
        let Some(fc) = fc else { return self.error_expr(span, origin) };
        let mut ok = self.add_expr(ExprKind::CallValue, fc.value, span, origin);
        if self.expects_no_value(ex) && self.is_implicitly_discardable_call(fc.call) {
            ok = self.without_value(ok);
        }
        if let Expect::Coerce(t) = ex {
            ok = self.coerce(ok, t);
        }
        let mut branches = [ok, block];
        let ty = match self.branches_type(ex, &mut branches) {
            Some(t) => t,
            None => {
                let (a, b) = (self.ty_str(fc.value), self.ety(block));
                let b = self.ty_str(b);
                let msg = format!("the call and {what} have incompatible types: `{a}` and `{b}`");
                let d = self
                    .err(span, msg)
                    .local_label(expr.span, format!("the call returns `{a}`"))
                    .local_label(handler_span, format!("{what} has type `{b}`"))
                    .note("the value of `call catch ..` is the call's value, or the handler's if the call fails")
                    .hint(format!("give {what} a value of type `{a}`, or leave it with `return`"));
                self.emit(d);
                self.common.error
            }
        };
        let [ok, block] = branches;
        let handler = Handler::Catch { binding, block };
        self.add_expr(ExprKind::Handle { call: fc.call, ok, handler }, ty, span, origin)
    }

    /// `call!`: forwards the error to the caller (`docs/language-reference/src/errors.md#forwarding-errors`).
    pub(super) fn check_forward(&mut self, expr: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let operator = Span::new(span.hi.saturating_sub(1), span.hi);
        let Some(fc) = self.check_fallible_call(expr, "`!`", Some(operator)) else { return self.error_expr(span, origin) };
        let returned = self.return_from_error(fc.error_ty, span, origin);
        if let Some(handler) = returned.or_else(|| self.forward_conversion(fc.error_ty, span, origin)) {
            self.leave_all_loops(span);
            return self.handled(fc, handler, span, origin);
        }
        if let Some(CannotFail { error, hint, allow }) = self.cannot_fail_with(fc.error_ty, "forward", span) {
            // in front of an `else`, the error was probably meant for it
            let optional = self.is_optional(fc.value);
            if let Some(e) = self.call_before_else(expr.span, span.hi, optional) {
                return self.reject(e.explain(allow.into_iter().fold(error, Diag::hint)), origin);
            }
            self.emit(error.hint(hint));
        }
        self.leave_all_loops(span);
        let error_ty = fc.error_ty;
        let handled = self.handled(fc, Handler::Forward, span, origin);
        self.note_inferred_failure(handled, error_ty);
        handled
    }

    /// `call!!`: panics if the fallible call fails (`docs/language-reference/src/errors.md#aborting-on-errors`). Optionals are
    /// unwrapped with `?!` instead (D76).
    pub(super) fn check_abort(&mut self, e: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let operator = Span::new(span.hi.saturating_sub(2), span.hi);
        let Some(fc) = self.check_fallible_call(e, "`!!`", Some(operator)) else { return self.error_expr(span, origin) };
        let handler = self.abort_text(fc.error_ty, span, origin).map_or(Handler::Abort, Handler::AbortWithText);
        self.handled(fc, handler, span, origin)
    }

    /// The handler of `call!` whose error of type `error_ty` converts to the function's error type by one visible
    /// `@implicit` constructor (D224, D228: `FsErr` → `AppError` by `AppError::init(FsErr e)`); `None` if the types
    /// fit without one, or none converts (then `cannot_fail_with` tells why).
    pub(super) fn forward_conversion(&mut self, error_ty: TyId, span: Span, origin: ast::NodeId) -> Option<Handler> {
        let own = self.b.error_ty?;
        if self.b.context_depth > 0 {
            return None;
        }
        self.forward_into(own, error_ty, span, origin)
    }

    /// The handler of a call whose error of type `error_ty` is forwarded as one of `own`, the error type of the code
    /// around it (see [`Self::forward_conversion`]); `None` if the types fit or `error_ty` does not convert.
    pub(in crate::passes::type_checker) fn forward_into(
        &mut self,
        own: TyId,
        error_ty: TyId,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<Handler> {
        if self.error_fits(error_ty, own) {
            return None;
        }
        self.b.push_scope();
        let binding = self.b.add_local("<error>", error_ty, false, LocalKind::Binding, span);
        let value = self.local_expr(binding, span, origin);
        let builtin = self.builtin_coercion(value, own, false, Allocating::Allowed).is_some();
        let converts = builtin || !self.fitting_implicit_inits(value, own).is_empty();
        let error = converts.then(|| self.coerce(value, own));
        self.b.pop_scope();
        Some(Handler::ForwardConverted { binding, error: error? })
    }

    /// The handler of `call!` in a function that cannot fail but returns a type `R` implementing `FromError[E]`
    /// (D228): it returns `R::from_error(e)`, with the error converted to `E` (as an error is when forwarded). `R`
    /// may implement `FromError` for several error types: [`Self::chosen_from_error_impl`] chooses the impl. `None`
    /// in other functions, or if `R` does not implement `FromError` for an error type the error converts to.
    fn return_from_error(&mut self, error_ty: TyId, span: Span, origin: ast::NodeId) -> Option<Handler> {
        let (tr, member, ret) = (self.lang.from_error?, self.lang.from_error_fn?, self.b.ret?);
        let fallible = self.b.error_ty.is_some() || self.b.infers_errors;
        if fallible || self.b.context_depth > 0 || self.b.lambda.is_some() || !self.implements(ret, tr) {
            return None;
        }
        self.b.push_scope();
        let binding = self.b.add_local("<error>", error_ty, false, LocalKind::Binding, span);
        let error = self.local_expr(binding, span, origin);
        let target = self.chosen_from_error_impl(ret, error, span);
        let value = target.map(|target| {
            let error = self.coerce(error, target);
            self.trait_call_with(member, ret, vec![target], vec![error], span, origin)
        });
        self.b.pop_scope();
        Some(Handler::ReturnFromError { binding, value: value? })
    }

    /// The argument `E` of the impl `FromError[E]` of `ret` that `x!` uses for the error `error` (at `span`): the
    /// impl for the error's own type; else the one impl for a type it widens into without a conversion function
    /// (an enum into a set containing it, a set into a larger one); else the one impl for a type an `@implicit`
    /// constructor converts it to. Several impls on the first of these levels that has any are ambiguous: an error
    /// lists them (and the first is used to go on). `None` if no impl takes the error.
    fn chosen_from_error_impl(&mut self, ret: TyId, error: ExprId, span: Span) -> Option<TyId> {
        let tr = self.lang.from_error?;
        let error_ty = self.ety(error);
        let targets: Vec<(DefId, TyId)> =
            self.covering_impls(ret, tr).into_iter().filter_map(|(d, a)| Some((d, *a.first()?))).collect();
        let own: Vec<(DefId, TyId)> =
            targets.iter().copied().filter(|(_, t)| self.resolve(*t) == self.resolve(error_ty)).collect();
        let widened: Vec<(DefId, TyId)> = targets
            .iter()
            .copied()
            .filter(|(_, t)| {
                self.error_fits(error_ty, *t) || self.builtin_coercion(error, *t, false, Allocating::Allowed).is_some()
            })
            .collect();
        let converted: Vec<(DefId, TyId)> =
            targets.iter().copied().filter(|(_, t)| !self.fitting_implicit_inits(error, *t).is_empty()).collect();
        let level = [own, widened, converted].into_iter().find(|l| !l.is_empty())?;
        if level.len() > 1 {
            let (es, rs) = (self.ty_str(error_ty), self.ty_str(ret));
            let mut d = self
                .err(span, format!("`!` cannot choose how `{rs}` takes the error of type `{es}`"))
                .note(format!("`{rs}` implements `FromError` for several types the error converts to equally well"))
                .note(
                    "`!` uses the impl for the error's own type, else the one for a type it widens into, else the one \
                     for a type it is converted to; on the first of these levels that has an impl, there must be one",
                )
                .hint(format!("implement `FromError[{es}]` for `{rs}`, or handle the error with `catch e {{ .. }}`"));
            for (def, t) in &level {
                let ts = self.ty_str(*t);
                let label = self.def_label(*def, format!("`{rs}` implements `FromError[{ts}]` here"));
                d = d.with_label(label);
            }
            self.emit(d);
        }
        level.first().map(|(_, t)| *t)
    }

    /// The text a panic (`call!!`, `oof e!!`) prints for an error held as a value whose type implements `Fmt` (D228):
    /// `error.to_str()` of a hidden binding. `None` for other errors (named by their id or type).
    fn abort_text(&mut self, error_ty: TyId, span: Span, origin: ast::NodeId) -> Option<ErrorText> {
        let fmt = self.lang.fmt?;
        if self.is_set_like(error_ty) || !self.implements(error_ty, fmt) {
            return None;
        }
        const NAME: &str = "<error>";
        self.b.push_scope();
        let binding = self.b.add_local(NAME, error_ty, false, LocalKind::Binding, span);
        self.declare_local(NAME, binding, span);
        let ident = |name: &str| ast::Ident { name: name.to_string(), span };
        let receiver = ast::Expr {
            id: origin,
            kind: ast::ExprKind::Path { path: ast::Path { segments: vec![ident(NAME)], span }, type_args: vec![] },
            span,
        };
        let call = ast::ExprKind::MethodCall {
            receiver: Box::new(receiver),
            op: ast::CallOp { moves: false, span },
            name: ident("to_str"),
            type_args: vec![],
            args: vec![],
        };
        let text = self.check_expr(&ast::Expr { id: origin, kind: call, span }, Expect::None);
        self.b.pop_scope();
        Some(ErrorText { binding, text })
    }

    /// A handled call whose value on success is the call's value.
    fn handled(&mut self, fc: FallibleCall, handler: Handler, span: Span, origin: ast::NodeId) -> ExprId {
        let ok = self.add_expr(ExprKind::CallValue, fc.value, span, origin);
        self.add_expr(ExprKind::Handle { call: fc.call, ok, handler }, fc.value, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // `oof`
    // --------------------------------------------------------------------------------------------

    /// `oof::E` / `oof e` (throw) and `oof::E!!` / `oof e!!` (panic) (`docs/language-reference/src/errors.md#throwing-errors`);
    /// `oof::NAME!!` may name an id of no error type (D144).
    pub(super) fn check_oof(
        &mut self,
        target: &ast::OofTarget,
        abort: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let never = self.common.never;
        if let (ast::OofTarget::Id(path), true) = (target, abort)
            && let [name] = path.segments.as_slice()
            && self.b.error_ty.is_none_or(|own| self.variants_named(own, &name.name).is_empty())
        {
            // D144: a panic may name an id that no error type declares; it only documents why the program stops
            return self.add_expr(ExprKind::PanicNamed(name.name.clone()), never, span, origin);
        }
        let error = match target {
            ast::OofTarget::Id(path) if !abort && self.b.error_ty.is_some_and(|own| self.holds_error_values(own)) => {
                self.oof_variant(path, None, abort, span, origin)
            }
            ast::OofTarget::Id(path) => self.oof_id(path, abort, span, origin),
            ast::OofTarget::Construct { path, args } => self.oof_variant(path, Some(args), abort, span, origin),
            ast::OofTarget::Value(e) => self.oof_value(e, abort),
        };
        let Some(error) = error else { return self.add_expr(ExprKind::Error, never, span, origin) };
        if !abort {
            self.leave_all_loops(span);
        }
        let error_ty = self.ety(error);
        if abort {
            let text = self.abort_text(error_ty, span, origin);
            return self.add_expr(ExprKind::PanicWithError { error, text }, never, span, origin);
        }
        let throw = self.add_expr(ExprKind::Throw(error), never, span, origin);
        self.note_inferred_failure(throw, error_ty);
        throw
    }

    /// The variant of `oof::E`: an unqualified name is looked up in the error type of the function. A throw needs
    /// an id of that set; a panic (`abort`) accepts any id.
    fn oof_id(&mut self, path: &ast::Path, abort: bool, span: Span, origin: ast::NodeId) -> Option<ExprId> {
        let id = if let [name] = path.segments.as_slice() {
            self.oof_unqualified(&name.name, span)?
        } else {
            match self.variant_by_path(path, "oof::", path.span) {
                Ok(Some((id, _))) => id,
                Ok(None) if let Some(v) = self.numbered_variant(path, self.b.error_ty) => v,
                Ok(None) => {
                    self.error_hint(
                        path.span,
                        format!("`{}` is not a variant of an enum", path_str(path)),
                        "name a variant of the error type through its enum: `oof::Enum::Variant`",
                    );
                    return None;
                }
                Err(()) => return None,
            }
        };
        let ty = self.variant_ty(id);
        if !abort {
            let own = self.b.error_ty;
            match own {
                // the id is in the set iff its enumeration is a subset; name the id rather than its set
                Some(own) if self.b.context_depth == 0 && !self.set_subset(ty, own) => {
                    self.report_id_not_in_set(id, own, ", the error type of this function", path.span);
                }
                _ => self.check_may_throw(ty, span),
            }
        }
        Some(self.add_expr(ExprKind::Const(id), ty, path.span, origin))
    }

    /// The variant named `name` in the error type of the function (a throw; a panic with another name panics with
    /// that name, D144).
    fn oof_unqualified(&mut self, name: &str, span: Span) -> Option<DefId> {
        let Some(own) = self.b.error_ty else {
            let note = format!("declare the errors of the function (`T f(..) !E`), or panic with `oof::{name}!!`");
            self.error_because(
                span,
                format!("cannot find the variant `{}`: this function has no error clause", name),
                "an unqualified variant is looked up in the error type of the function",
                note,
            );
            return None;
        };
        match self.variants_named(own, name).as_slice() {
            [id] => Some(*id),
            [] => {
                let set = self.ty_str(own);
                let msg = format!("`{}` is not a variant of `{}`, the error type of this function", name, set);
                let clause = self.error_clause_label();
                let hint = match self.b.owner.is_some_and(|f| self.inferred_fns.contains_key(&f)) {
                    // the set is inferred from qualified throws: an unqualified name finds no enum (D249)
                    true => format!("the error set of this function is inferred: name the variant through its enum, \
                                     `oof::Enum::{name}`"),
                    false => format!(
                        "add `{name}` to an enum of the clause, qualify it (`oof::Enum::{name}`), or panic with \
                         `oof::{name}!!`"
                    ),
                };
                let d = self.err(span, msg).with_label_opt(clause).hint(hint);
                self.emit(d);
                None
            }
            ids => {
                let ids = ids.to_vec();
                self.report_ambiguous_variant(&format!("oof::{name}"), name, &ids, "oof::", span);
                None
            }
        }
    }

    /// The operand of `oof e`: a value of an error type (a subset of the function's set for a throw).
    fn oof_value(&mut self, e: &ast::Expr, abort: bool) -> Option<ExprId> {
        // an error held as a value (D228): `oof e` converts `e` to the function's error type
        if let Some(own) = self.b.error_ty.filter(|own| !abort && self.holds_error_values(*own))
            && self.b.context_depth == 0
        {
            let because = self.error_clause_label();
            return Some(self.check_coerce_because(e, own, because));
        }
        // a panic with a message, `oof "message"!!`, holds it as text, which it prints
        let v = match &unparen(e).kind {
            ast::ExprKind::Lit(ast::Lit::Str(_)) if abort => {
                let text = self.types.intern(TyKind::Slice { mutable: false, elem: self.common.char });
                self.check_coerce(e, text)
            }
            // where the error type is inferred, a message is raised as owned text (D249)
            ast::ExprKind::Lit(ast::Lit::Str(_)) if self.infers_error_type() => {
                let text = self.types.intern(TyKind::Buffer(self.common.char));
                self.check_coerce(e, text)
            }
            _ => self.check_expr(e, Expect::None),
        };
        let ty = self.ety_default(v);
        match self.kind_of(ty) {
            _ if self.is_set_like(ty) => {
                if !abort {
                    self.check_may_throw(ty, e.span);
                }
                Some(v)
            }
            TyKind::Error => None,
            // a panic names the value by its type
            _ if abort => Some(v),
            _ if self.b.error_ty.is_none() && self.record_inferred_error(ty) => Some(v),
            _ => {
                match self.b.error_ty {
                    // the function fails with variants, not with values
                    Some(own) if self.b.context_depth == 0 => {
                        let (ts, own) = (self.ty_str(ty), self.ty_str(own));
                        let clause = self.error_clause_label();
                        let d = self
                            .err(e.span, format!("`oof` needs a variant of `{own}`, found a value of type `{ts}`"))
                            .with_label_opt(clause)
                            .note(format!("the function fails with the variants of `{own}`"))
                            .hint(format!("raise one of them (`oof::V`), or let the function fail with `{ts}`"));
                        self.emit(d);
                    }
                    // reports why the function cannot fail at all
                    _ => self.check_may_throw(ty, e.span),
                }
                None
            }
        }
    }

    /// `oof::V` and `oof::V(args)` (D228): a variant of the function's error type, an enum with payloads (or, with
    /// `args`, any enum), constructed like `E::V(args)`. An unqualified `V` is looked up among the variants of the
    /// error type, `oof::E::V` names the variant through its enum.
    fn oof_variant(
        &mut self,
        path: &ast::Path,
        args: Option<&[ast::Arg]>,
        abort: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let own = self.b.error_ty.filter(|_| !abort);
        // the enums whose variants the function fails with: its error type, or the enums of its set
        let own_enums: Vec<DefId> = match own.map(|t| self.kind_of(t)) {
            Some(TyKind::Enum { def, .. }) => vec![def],
            Some(TyKind::EnumSet(_)) => own.map(|t| self.set_atoms(t)).unwrap_or_default(),
            _ => Vec::new(),
        };
        let own_enum = own_enums.first().copied();
        let variant = match path.segments.as_slice() {
            [name] => {
                let named = |c: &Self, e: &DefId| c.program.children(*e).iter().copied().find(|v| c.program.def(*v).name == name.name);
                let found: Vec<DefId> = own_enums.iter().filter_map(|e| named(self, e)).collect();
                match found.as_slice() {
                    [v] => Some(*v),
                    [] => None,
                    _ => {
                        let written = format!("oof::{}", name.name);
                        self.report_ambiguous_variant(&written, &name.name, &found, "oof::", span);
                        return None;
                    }
                }
            }
            _ => match self.lookup_expected_path(path, own) {
                Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Variant => Some(d),
                _ => None,
            },
        };
        let Some(variant) = variant else {
            self.report_no_error_variant(path, own, own_enum, span);
            return None;
        };
        let name = self.program.def(variant).name.clone();
        let expected = own.map_or(Expect::None, Expect::Coerce);
        let value = match args {
            Some(args) => self.call_variant(variant, &name, vec![], args, expected, span, origin),
            None => {
                let parent = self.program.def(variant).parent?;
                let has_payload = self.variant_sig(variant).is_some_and(|(_, v)| !v.fields.is_empty());
                if has_payload {
                    let d = self
                        .err(span, format!("the variant `{name}` has a payload"))
                        .with_label(self.def_label(variant, format!("`{name}` is declared here")))
                        .hint(format!("construct it with its payload: `oof::{name}(..)`"));
                    self.emit(d);
                    return None;
                }
                let ty = self.types.intern(TyKind::Enum { def: parent, args: vec![] });
                self.add_expr(ExprKind::Const(variant), ty, path.span, origin)
            }
        };
        // the variant of a member of a union enum is a value of the member: converted into the union enum
        Some(match own {
            Some(own) => self.coerce(value, own),
            None if !abort => {
                let ty = self.ety(value);
                self.check_may_throw(ty, span);
                value
            }
            None => value,
        })
    }

    /// Reports that `oof::path` names no variant the function can fail with: its error type is no enum, or has no
    /// variant of that name.
    fn report_no_error_variant(&mut self, path: &ast::Path, own: Option<TyId>, own_enum: Option<DefId>, span: Span) {
        let own_str = own.map(|t| self.ty_str(t)).unwrap_or_default();
        let clause = self.error_clause_label();
        let d = match own_enum {
            None => self
                .err(span, format!("`oof::{}` needs an enum as error type, this function fails with `{own_str}`", path_str(path)))
                .with_label_opt(clause)
                .note("`oof::V` raises a variant of the function's error type")
                .hint(format!("raise a value of the error type: `oof e` with an `e` of type `{own_str}`")),
            Some(_) => self
                .err(span, format!("`{}` is no variant of `{own_str}`, the error type of this function", path_str(path)))
                .with_label_opt(clause)
                .hint(format!("name a variant of `{own_str}`, or raise another value with `oof e`")),
        };
        self.emit(d);
    }
}

/// The span of the function or method name that the call `e` names, if it is a call.
fn callee_name_span(e: &ast::Expr) -> Option<Span> {
    match &unparen(e).kind {
        ast::ExprKind::MethodCall { name, .. } => Some(name.span),
        ast::ExprKind::Call { callee, .. } => match &callee.kind {
            ast::ExprKind::Path { path, .. } => path.segments.last().map(|s| s.span),
            _ => None,
        },
        _ => None,
    }
}

/// The span of the last operand of the prefix and binary operators that `e` consists of (`s.get(7)` in `*s.get(7)`,
/// `f()` in `a + -f()`), which a `catch` after `e` was probably meant for; `None` if `e` is no such operation.
fn last_operand(e: &ast::Expr) -> Option<Span> {
    use ast::ExprKind as K;
    let mut inner = e;
    while let K::Unary { operand, .. } | K::Link { operand, .. } | K::New(operand) | K::Binary { rhs: operand, .. } =
        &inner.kind
    {
        inner = operand;
    }
    (inner.span != e.span).then_some(inner.span)
}
