//! Where things come from, for diagnostics: labels at declarations ("`x` is declared here"), spelling suggestions
//! for unknown names, and the sources of expected types (the declared type of a variable, the parameter an argument
//! is passed to, the return type), which a type mismatch names next to the mismatched expression.
//!
//! A source is registered for the span of the expression that must have the expected type
//! ([`Checker::check_coerce_because`], [`Checker::coerce_because`]); a mismatch of an expression with exactly that
//! span shows it. Nested expressions with other expected types have other spans, so they never show it.

use super::Checker;
use super::expr::overloads::Cand;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyId;
use crate::utils::diag::{Diag, Fix, Label};
use crate::utils::suggest::closest;

/// `d`, an error about the unknown name `bool` at its primary location, explaining that the boolean type is spelled
/// `u1` (`docs/language-reference/src/types/primitive.md`), with the fix.
fn renamed_bool(d: Diag) -> Diag {
    let span = d.span;
    let why = "the boolean type is spelled `u1` since 0.0.6 (the one-bit type next to `u0`); `bool` is no longer a type \
               name";
    d.note(why)
        .fix(Fix::replace("write `u1`", span, "u1"))
}

impl<'p> Checker<'p> {
    /// A label at the declaration of `def`.
    pub(super) fn def_label(&self, def: DefId, msg: impl Into<String>) -> Label {
        let d = self.program.def(def);
        Label { module: d.module, span: d.span, msg: msg.into() }
    }

    /// A label at `span` in the current module.
    pub(super) fn here(&self, span: Span, msg: impl Into<String>) -> Label {
        Label { module: self.module, span, msg: msg.into() }
    }

    /// Runs `f` with `because` as the source of the expected type of the expression at `at`.
    pub(super) fn with_source<T>(&mut self, at: Span, because: Option<Label>, f: impl FnOnce(&mut Self) -> T) -> T {
        let Some(label) = because else { return f(self) };
        self.b.expected_because.push((at, label));
        let out = f(self);
        self.b.expected_because.pop();
        out
    }

    /// Checks `e` and converts it to `ty`; a mismatch names `because` as the source of `ty`.
    pub(super) fn check_coerce_because(&mut self, e: &ast::Expr, ty: TyId, because: Option<Label>) -> ExprId {
        self.with_source(e.span, because, |c| c.check_coerce(e, ty))
    }

    /// Converts the checked expression `e` to `ty`; a mismatch names `because` as the source of `ty`.
    pub(super) fn coerce_because(&mut self, e: ExprId, ty: TyId, because: Option<Label>) -> ExprId {
        let at = self.ex(e).span;
        self.with_source(at, because, |c| c.coerce(e, ty))
    }

    /// The source of the expected type of the expression at `span`, if one is registered.
    pub(super) fn expectation_source(&self, span: Span) -> Option<Label> {
        self.b.expected_because.iter().rev().find(|(at, _)| *at == span).map(|(_, l)| l.clone())
    }

    /// A label at the declaration of parameter `k` of the call candidate `cand` (a function parameter, a field of a
    /// field-wise constructor, or the variant of a variant constructor).
    pub(super) fn param_label(&mut self, cand: &Cand, k: usize) -> Option<Label> {
        if cand.def.0 as usize >= self.program.defs.len() {
            return None; // a built-in method such as `push`
        }
        let (name, ty) = cand.params.get(k)?;
        let ts = self.ty_str(*ty);
        let name = name.clone();
        if let Some(info) = self.fn_items.get(&cand.def) {
            // a method called as a function has `this` before the declared parameters
            let offset = cand.params.len().checked_sub(info.f.sig.params.len())?;
            let p = info.f.sig.params.get(k.checked_sub(offset)?)?;
            let msg = format!("parameter `{name}` is declared here with type `{ts}`");
            return Some(Label { module: info.module, span: p.span, msg });
        }
        if let Some(s) = self.structs.get(&cand.def) {
            let f = s.fields.get(k)?;
            return Some(self.def_label(f.def, format!("field `{name}` is declared here with type `{ts}`")));
        }
        // a variant constructor
        self.variant_sig(cand.def)?;
        let name = &self.program.def(cand.def).name;
        Some(self.def_label(cand.def, format!("variant `{name}` is declared here")))
    }

    /// A label at the error set clause of the function being checked (`!E`), if it has one.
    pub(super) fn errset_clause_label(&mut self) -> Option<Label> {
        let set = self.ty_str(self.b.errset?);
        let info = self.fn_items.get(&self.b.owner?)?;
        let (first, last) = (info.f.sig.errset.first()?, info.f.sig.errset.last()?);
        let msg = format!("the function may fail with the errors of `{set}`, declared here");
        Some(Label { module: info.module, span: first.span.to(last.span), msg })
    }

    /// The module and the bounds written at the declaration of the type parameter `name` of the function being
    /// checked or of its `impl` block (`T: Ord + Fmt`), if one of them declares it.
    pub(super) fn param_bounds_decl(&self, name: &str) -> Option<(ModuleId, &'p [ast::Path])> {
        let info = self.fn_items.get(&self.b.owner?)?;
        let (module, item) = (info.module, info.item.id);
        let in_impl = self.impl_items.iter().find(|i| i.module == module && i.imp.items.iter().any(|f| f.id == item));
        let impl_params = in_impl.into_iter().flat_map(|i| i.imp.header_bounds.iter().chain(&i.imp.generics));
        let param = info.f.sig.generics.iter().chain(impl_params).find(|g| g.name.name == name)?;
        Some((module, param.bounds.as_slice()))
    }

    /// A label at the return type of the function being checked.
    pub(super) fn return_type_label(&mut self) -> Option<Label> {
        let ts = self.ty_str(self.b.ret?);
        let info = self.fn_items.get(&self.b.owner?)?;
        let msg = format!("the function returns `{ts}`, declared here");
        Some(Label { module: info.module, span: info.f.sig.ret.span, msg })
    }

    /// `d` with a hint for the unknown name `name`: a similar name visible here (a local variable or a name of the
    /// module) if there is one, else `otherwise`.
    pub(super) fn unknown_name_hint(&self, d: Diag, name: &str, otherwise: &str) -> Diag {
        if name == "bool" {
            return renamed_bool(d);
        }
        let locals = self.b.scopes.iter().flat_map(|s| s.keys().map(String::as_str));
        let names: Vec<&str> = locals.chain(self.program.visible_names(self.module)).collect();
        self.suggestion_hint(d, name, names, otherwise)
    }

    /// `d` with a hint naming the candidate closest to `name` (`did you mean ..?`), else `otherwise`.
    pub(super) fn suggestion_hint<'c>(
        &self,
        d: Diag,
        name: &str,
        candidates: impl IntoIterator<Item = &'c str>,
        otherwise: &str,
    ) -> Diag {
        match closest(name, candidates) {
            Some(c) => d.hint(format!("a similar name exists: `{c}`")),
            None => d.hint(otherwise),
        }
    }
}
