//! Move calls `x->f(args)` (D101, `docs/language-reference/src/expr/calls.md#move-calls`): `f` is an associated
//! function of the type of `x` whose first parameter is `Self` by value, among the functions of its inherent impls
//! and then of the traits in scope that it implements; `x` is passed as that first argument, moved (or copied, for
//! a value of a copy type) like any argument: `x->f(a)` means `T::f(x, a)`. The value is not dereferenced: `->`
//! consumes the value itself. Methods never consume their receiver (D46), so `->` is the explicit consuming form of
//! a call with receiver syntax; futures are consumed by `p->join()` and `p->cancel()`.

use super::Expect;
use super::calls::CallSite;
use super::concurrency::is_future_fn;
use super::methods::MemberCall;
use super::overloads::Cand;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::utils::diag::Fix;

impl<'p> Checker<'p> {
    /// `receiver->name[T](args)`.
    pub(super) fn check_move_call(&mut self, call: MemberCall, ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        let MemberCall { receiver, op, name, type_args, args } = call;
        let explicit: Vec<TyId> = type_args.iter().map(|t| self.lower_ty(t)).collect();
        let value = self.check_expr(receiver, Expect::None);
        let ty = self.ety_default(value);
        match self.kind_of(ty) {
            TyKind::Error => return self.reject_call(args, span, origin),
            TyKind::Future(inner) if is_future_fn(&name.name) => {
                if !args.is_empty() || !explicit.is_empty() {
                    let d = self
                        .err(span, format!("`p->{}()` takes no arguments", name.name))
                        .note("the future before `->` is the only argument")
                        .hint(format!("write `p->{}()`", name.name));
                    self.emit(d);
                    return self.reject_call(args, span, origin);
                }
                return self.future_intrinsic(&name.name, value, inner, span, origin);
            }
            TyKind::Raw { own: true, .. } if name.name == "ignore" && args.is_empty() => {
                return self.ignore_value(value, receiver.span, span, origin);
            }
            _ => {}
        }
        let fns = self.self_taking_fns(ty, name);
        if fns.is_empty() {
            self.report_not_self_taking(ty, name, op.span);
            return self.reject_call(args, span, origin);
        }
        let fns = self.check_visible_fns(&name.name, &fns, name.span, Some(receiver.span));
        // the candidates without their first parameter, which `value` is passed to
        let mut firsts = Vec::new();
        let cands: Vec<Cand> = fns
            .iter()
            .map(|f| {
                let mut cand = self.self_cand(*f, ty, &explicit, ex);
                firsts.push(cand.params.remove(0).ty);
                cand
            })
            .collect();
        let Some(resolved) = self.resolve_overload(&name.name, &cands, args, span) else {
            return self.error_expr(span, origin);
        };
        let def = cands[resolved.cand].def;
        let first = self.types.subst(firsts[resolved.cand], &resolved.ty_args);
        let value = self.coerce(value, first);
        self.check_unsafe_call(def, &name.name, CallSite { span, name: name.span, origin });
        let path = format!("{}::{}", self.ty_str(ty), name.name);
        self.check_destructor_call(def, &path, span);
        self.finish_call(def, resolved, vec![value], span, origin)
    }

    /// The associated functions named `name` that take a value of type `ty` as their first parameter: those of the
    /// inherent impls of its struct or enum or of the built-in type that cover `ty`, or else those of the traits in
    /// scope implemented for it.
    pub(super) fn self_taking_fns(&mut self, ty: TyId, name: &ast::Ident) -> Vec<DefId> {
        let takes_self = |c: &Checker, f: &DefId| c.fns.get(f).is_some_and(|s| s.takes_self());
        let mut fs = self.inherent_fns_of(ty, &name.name);
        fs.extend(self.builtin_fns_named(ty, &name.name, false));
        fs.retain(|f| takes_self(self, f));
        if !fs.is_empty() {
            return fs;
        }
        let members = self.trait_members_named(ty, name, false);
        members.into_iter().filter(|f| takes_self(self, f)).collect()
    }

    /// The candidate for calling `f` (of [`Self::self_taking_fns`]) with a first argument of type `ty`: the type
    /// arguments of its impl for `ty` (or `ty` itself, the `Self` of a trait member) and the explicit ones are known.
    fn self_cand(&mut self, f: DefId, ty: TyId, explicit: &[TyId], ex: Expect) -> Cand {
        let in_trait = self.program.def(f).parent.is_some_and(|p| self.traits.contains_key(&p));
        let mut known = match in_trait {
            true => self.trait_member_args(f, ty),
            false => self.impl_args_for(f, ty).unwrap_or_default(),
        };
        known.extend(explicit.iter().copied());
        self.cand_of(f, false, &known, ex)
    }

    /// Reports `x->name(..)` where the type `ty` of `x` has no associated function `name` taking it by value (the
    /// `->` is at `arrow`): a method is called with `.`, another associated function as `T::name(..)`.
    fn report_not_self_taking(&mut self, ty: TyId, name: &ast::Ident, arrow: Span) {
        let ts = self.ty_str(ty);
        let msg = format!("`->{}` needs a function `{}` that takes `{}` by value", name.name, name.name, ts);
        let d = self
            .err(name.span, msg)
            .local_label(arrow, format!("`->` moves the value of type `{ts}` into `{}`", name.name));
        let (methods, others) = match self.kind_of(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                let fs = self.program.assoc_fns(def, &name.name);
                fs.into_iter().partition(|f| self.fns.get(f).is_some_and(|s| s.receiver.is_some()))
            }
            _ => (self.trait_members_named(ty, name, true), Vec::new()),
        };
        let try_name = format!("try_{}", name.name);
        let try_form = match self.kind_of(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                let fs = self.program.assoc_fns(def, &try_name);
                fs.into_iter().find(|f| self.fns.get(f).is_some_and(|s| s.receiver.is_none() && s.error_ty.is_some()))
            }
            _ => None,
        };
        let d = if let Some(m) = methods.first() {
            let label = self.def_label(*m, format!("`{}` is declared here as a method", name.name));
            let title = format!("replace `->` by `.`: the method `{}` links to its receiver", name.name);
            d.with_label(label).fix(Fix::replace(title, arrow, "."))
        } else if let Some(f) = others.first() {
            let label =
                self.def_label(*f, format!("`{}` is declared here; its first parameter is not `Self`", name.name));
            d.with_label(label).hint(format!("call it as `{}::{}(..)`", ts, name.name))
        } else if let Some(f) = try_form {
            // a handle of `sal` is closed with `try_close`; the panicking `close` is a convenience of `std` (D218)
            let label = self.def_label(f, format!("`{try_name}` is declared here; it returns its error"));
            d.with_label(label)
                .note(format!(
                    "`{ts}` has no `{}`, only `{try_name}`, which returns the error of its rare failure",
                    name.name
                ))
                .fix(Fix::replace(format!("call `{try_name}` and handle its error"), name.span, try_name))
        } else if matches!(self.kind_of(ty), TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Slice { .. }) {
            d.note("`->` does not dereference: it moves the value before it, here a link or an owner")
                .hint(format!("call a function of `{ts}` itself, or use `.` to call a method of its target"))
        } else {
            d.note(format!("`{ts}` has no associated function `{}` with `Self` as its first parameter", name.name))
                .hint(format!("declare `{}(Self self, ..)` in an `impl` block, or call a method with `.`", name.name))
        };
        self.emit(d);
    }
}
