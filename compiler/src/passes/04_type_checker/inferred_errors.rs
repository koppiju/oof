//! Inferred error sets (D249, `docs/language-reference/src/errors.md#inferred-error-sets`): a function declared with a
//! bare `!` (`T f(..) ! { .. }`) fails with the [error union](super::error_unions) of everything its body forwards
//! (`call!`), throws (`oof ..`) or returns as the error of a stored result.
//!
//! The sets are inferred before the bodies are checked, as a least fixpoint: every inferring function starts with the
//! empty set; its body is *probed* (checked with its errors collected instead of checked against a clause, the
//! diagnostics and the body discarded) and its set becomes the union of the collected errors, which uses the current
//! sets of the functions it calls. Rounds repeat until no set changes, so mutually recursive functions get the least
//! sets that are closed under their calls. The bodies are then checked as usual against the inferred sets.
//!
//! A bare `!` is not allowed where no body tells the errors: in function types, in trait members (declarations and
//! implementations, whose sets must agree with each other before the bodies are known) and `extern` functions. A set
//! that stays empty gets a warning (nothing can fail), and so does a `pub` function of a library (lint
//! `inferred_error_set`): its callers would depend on a set that changes with its body.

use std::collections::BTreeSet;

use super::Checker;
use super::lints::{Lint, allowed_at};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, Handler};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::utils::diag::{Diag, Edit, Fix, Severity};

/// The number of rounds after which the inference gives up: sets that still grow (through generic types that nest
/// deeper in every round) are reported.
const MAX_ROUNDS: usize = 32;

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // the clause
    // --------------------------------------------------------------------------------------------

    /// The initial error type of the function `def` with the signature `sig` if its error clause is a bare `!`: the
    /// empty set, with the function recorded as inferring its set. `None` for other clauses, and after reporting a
    /// bare `!` where it is not allowed: a function without a body (`has_body`), a trait member (`in_trait`), or a
    /// function returning `Result[T, E]`.
    pub(super) fn inferred_clause(
        &mut self,
        def: DefId,
        sig: &ast::FnSig,
        has_body: bool,
        in_trait: bool,
    ) -> Option<TyId> {
        let clause = sig.error_ty.as_ref().filter(|t| matches!(t.kind, ast::TypeKind::InferredErrors))?;
        let place = match (in_trait, has_body) {
            (true, _) => Some("in a trait member"),
            (false, false) => Some("in a function without a body"),
            _ => None,
        };
        if let Some(place) = place {
            self.report_inferred_errors_here(clause.span, place);
            return None;
        }
        if let ast::TypeKind::Path { path, .. } = &sig.ret.kind
            && path.segments.last().is_some_and(|s| s.name == "Result")
        {
            let d = self
                .err(clause.span, "a function returning `Result[T, E]` cannot infer its error set as well")
                .local_label(sig.ret.span, "the error type is given here")
                .note("`Result[T, E] f()` is the same as `T f() !E`")
                .hint("remove the `!`, or return `T` and let `!` infer the errors");
            self.emit(d);
            return None;
        }
        self.inferred_fns.insert(def, clause.span);
        Some(self.empty_error_set())
    }

    /// Reports a bare `!` at `span` (`place`: where it is written) where no body tells the errors (D249).
    pub(super) fn report_inferred_errors_here(&mut self, span: Span, place: &str) {
        let d = self
            .err(span, format!("an error set cannot be inferred {place}"))
            .note("a bare `!` takes the errors from the function's body; here the type must be known without one")
            .hint("write the error type after `!`, e.g. `!ParseErr | [char]`");
        self.emit(d);
    }

    /// The empty error set: a function with it is fallible but has no errors yet.
    fn empty_error_set(&mut self) -> TyId {
        self.types.intern(TyKind::EnumSet(EnumSetTy::of(Vec::new())))
    }

    // --------------------------------------------------------------------------------------------
    // collecting the errors
    // --------------------------------------------------------------------------------------------

    /// Whether the errors raised here make the error type of the code being checked: a lambda without an expected
    /// function type (D228), or the body of a function that infers its error set being probed (D249), outside of
    /// spawned blocks.
    pub(super) fn infers_error_type(&self) -> bool {
        let lambda = self.b.lambda.is_some_and(|cx| cx.infers_errors);
        let function = self.b.infers_errors && self.b.lambda.is_none();
        (lambda || function) && self.b.context_depth == 0
    }

    /// Records that the code being checked fails with errors of type `error` if it infers its error type; whether
    /// it does.
    pub(super) fn record_inferred_error(&mut self, error: TyId) -> bool {
        if !self.infers_error_type() {
            return false;
        }
        match self.b.lambda.is_some() {
            true => self.b.lambda_errors.push(error),
            false => self.probed_errors.push(error),
        }
        true
    }

    /// Notes that the expression `at` leaves the code being checked with an error of type `error`, if that is a
    /// lambda that infers its error type ([`Self::widen_failures`]). A function that infers its errors is checked
    /// again with the inferred type instead.
    pub(super) fn note_inferred_failure(&mut self, at: ExprId, error: TyId) {
        if self.b.lambda.is_some() && self.infers_error_type() {
            self.b.lambda_failures.push((at, error));
        }
    }

    /// Converts the errors with which a lambda fails (`failures`) to its error type `own`, the union of them: if the
    /// union holds values, it stores an error in another form than the type of a single failure does.
    pub(super) fn widen_failures(&mut self, failures: Vec<(ExprId, TyId)>, own: TyId) {
        for (at, error_ty) in failures {
            if self.error_fits(error_ty, own) {
                continue;
            }
            let (span, origin) = (self.ex(at).span, self.ex(at).origin);
            let widened = match self.ex(at).kind.clone() {
                ExprKind::Throw(error) => ExprKind::Throw(self.coerce(error, own)),
                ExprKind::Handle { call, ok, handler: Handler::Forward } => {
                    let handler = self.forward_into(own, error_ty, span, origin);
                    ExprKind::Handle { call, ok, handler: handler.expect("an error converts to a union with its type") }
                }
                _ => unreachable!("a lambda fails by `oof` or by `!`"),
            };
            self.b.exprs[at.0 as usize].kind = widened;
        }
    }

    // --------------------------------------------------------------------------------------------
    // the fixpoint
    // --------------------------------------------------------------------------------------------

    /// Infers the error sets of the functions declared with a bare `!` (see the module documentation) and reports
    /// the sets that need a warning.
    pub(super) fn infer_error_sets(&mut self) {
        let fns: Vec<DefId> = self.inferred_fns.keys().copied().collect();
        if fns.is_empty() {
            return;
        }
        let mut converged = false;
        // the functions whose bodies had errors in the last round
        let mut failed = BTreeSet::new();
        for _ in 0..MAX_ROUNDS {
            let mut changed = false;
            failed.clear();
            for &f in &fns {
                let (errors, ok) = self.probe_errors(f);
                if !ok {
                    failed.insert(f);
                }
                let set = self.error_union_of(&errors).unwrap_or_else(|| self.empty_error_set());
                changed |= self.set_inferred_errors(f, set);
            }
            if !changed {
                converged = true;
                break;
            }
        }
        for f in fns {
            match converged {
                true => self.report_inferred_set(f, failed.contains(&f)),
                false => self.report_growing_set(f),
            }
        }
    }

    /// The errors the body of `f` forwards, throws and returns, and whether the body is free of errors: the body is
    /// checked with its errors collected instead of checked against its clause; its diagnostics and the body itself
    /// are discarded.
    fn probe_errors(&mut self, f: DefId) -> (Vec<TyId>, bool) {
        let (diags, pure_uses) = (self.diags.list.len(), self.pure_uses.len());
        self.probing_errors = true;
        self.check_fn_body(f);
        self.probing_errors = false;
        self.bodies.remove(&f);
        self.moved_out.remove(&f);
        let ok = self.diags.list[diags..].iter().all(|d| d.severity != Severity::Error);
        self.diags.list.truncate(diags);
        self.pure_uses.truncate(pure_uses);
        (std::mem::take(&mut self.probed_errors), ok)
    }

    /// Gives the function `f` the error type `set`; whether that changed it.
    fn set_inferred_errors(&mut self, f: DefId, set: TyId) -> bool {
        let sig = &self.fns[&f];
        if sig.error_ty == Some(set) {
            return false;
        }
        let ret = sig.ret;
        let result = self.fallible_ty(ret, Some(set));
        let sig = self.fns.get_mut(&f).expect("an inferring function has a signature");
        sig.error_ty = Some(set);
        sig.result = result;
        true
    }

    // --------------------------------------------------------------------------------------------
    // warnings
    // --------------------------------------------------------------------------------------------

    /// Warns about the inferred set of `f` if it is empty (nothing can fail; not after errors in the body, which
    /// may hide its throws) or if `f` is a `pub` function of a library (lint `inferred_error_set`).
    fn report_inferred_set(&mut self, f: DefId, body_failed: bool) {
        let set = self.fns[&f].error_ty.expect("an inferring function is fallible");
        let empty = matches!(self.kind_of(set), TyKind::EnumSet(EnumSetTy { atoms, values, .. })
            if atoms.is_empty() && values.is_empty());
        match empty {
            true if !body_failed => self.warn_empty_set(f),
            true => {}
            false => self.lint_public_set(f, set),
        }
    }

    /// Warns that the inferred set of `f` is empty: the `!` can go.
    fn warn_empty_set(&mut self, f: DefId) {
        let (span, def) = (self.inferred_fns[&f], self.program.def(f).clone());
        let edit = Edit::removal(&self.program.module(def.module).source, span);
        let fix = Fix { title: "remove the `!`".into(), edits: vec![edit] };
        let msg = format!("`{}` cannot fail: its inferred error set is empty", def.name);
        let d = Diag::warning(def.module, span, msg)
            .note("nothing in its body forwards (`call!`) or throws (`oof ..`) an error")
            .fix(fix);
        self.emit(d);
    }

    /// Warns that `f`, a `pub` function of a library, infers its error set `set` (unless allowed).
    fn lint_public_set(&mut self, f: DefId, set: TyId) {
        let (span, def) = (self.inferred_fns[&f], self.program.def(f).clone());
        let in_library = self.is_library_module(def.module);
        if !def.is_pub || !in_library || allowed_at(self.program, def.module, span, Lint::InferredErrorSet) {
            return;
        }
        let shown = self.ty_str(set);
        let d = Diag::warning(def.module, span, format!("the public function `{}` infers its error set", def.name))
            .note(format!("its errors are `{shown}`; callers outside the library would depend on a set that changes \
                           with the body"))
            .note(Lint::InferredErrorSet.allow_note())
            .fix(Fix::replace(format!("write the set: `!{shown}`"), span, format!("!{shown}")));
        self.emit(d);
    }

    /// Reports the set of `f`, which still grew after the last round.
    fn report_growing_set(&mut self, f: DefId) {
        let span = self.inferred_fns[&f];
        let name = self.program.def(f).name.clone();
        let msg = format!("cannot infer the error set of `{name}`: it keeps growing");
        let d = Diag::error(self.program.def(f).module, span, msg)
            .note(format!("the sets of the functions that call each other did not settle in {MAX_ROUNDS} rounds, e.g. \
                           because the error types nest deeper in each round"))
            .hint("write the error type after `!`");
        self.emit(d);
    }

    /// Whether the module `m` belongs to a library: liboof, a dependency (`dep.*`) or a program whose root module is
    /// `lib.oof`.
    fn is_library_module(&self, m: crate::datastructures::types::def::ModuleId) -> bool {
        let module = self.program.module(m);
        let root = self.program.module(self.program.root);
        let program_is_library = root.file.file_name().is_some_and(|n| n == "lib.oof");
        module.is_library() || module.name.starts_with("dep.") || program_is_library
    }
}
