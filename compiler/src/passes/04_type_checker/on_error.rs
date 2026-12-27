//! Error-path releases (book: `errors.md`, "Error-path destructors"; D226): the method of a linear type marked
//! `@implicit(on_error)`, which an error exit (`!`, `oof`) calls to give up a value of the type it would otherwise
//! lose. It is the destructor (`@implicit(on_error) u0 drop(Self self)`) or any other consuming method of the form
//! `u0 name(Self self)` (e.g. `abort`, which rolls a transaction back): one parameter `Self` by value, the result `u0`,
//! no error clause and no type parameters of its own, since the exit calls it with nothing but the value and nothing
//! could receive a result or an error. A type has at most one.
//!
//! The marks are collected once all signatures are known (a method may come before the destructor of its type) and
//! attached to the type's destructor ([`Destructor::on_error`]): only a linear type, whose destructor is explicit,
//! can have one.

use std::collections::BTreeMap;

use super::Checker;
use super::ctors::CTOR_NAME;
use super::signatures::{ImplicitKind, is_word};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::Destructor;
use crate::passes::resolver::DROP;
use crate::utils::diag::Diag;

/// Whether `attrs` hold an `@implicit` attribute with arguments: the method is meant as an error-path destructor
/// (`@implicit(on_error)`; other arguments are reported by [`Checker::implicit_kind`]).
pub(super) fn marked_on_error(attrs: &[ast::Attribute]) -> bool {
    attrs.iter().any(|a| a.name.name == "implicit" && !a.args.is_empty())
}

/// The attribute `@implicit(on_error)` among `attrs`.
fn on_error_attr(attrs: &[ast::Attribute]) -> Option<&ast::Attribute> {
    attrs.iter().find(|a| a.name.name == "implicit" && matches!(a.args.as_slice(), [arg] if is_word(arg, "on_error")))
}

/// A method marked `@implicit(on_error)` with a valid signature.
struct Mark {
    method: DefId,
    module: ModuleId,
    /// the attribute
    span: Span,
}

impl Checker<'_> {
    /// Checks the methods marked `@implicit(on_error)` and attaches each to the destructor of its type.
    pub(super) fn attach_on_error_releases(&mut self) {
        let mut marks: BTreeMap<DefId, Vec<Mark>> = BTreeMap::new();
        let candidates: Vec<DefId> = (self.fn_items.iter())
            .filter(|(_, i)| i.self_def.is_some() && i.trait_decl.is_none() && i.trait_impl.is_none())
            .filter(|(_, i)| i.f.sig.name.name != CTOR_NAME && marked_on_error(&i.item.attrs))
            .map(|(d, _)| *d)
            .collect();
        for def in candidates {
            if let Some((ty, mark)) = self.on_error_mark(def) {
                marks.entry(ty).or_default().push(mark);
            }
        }
        for (ty, marks) in marks {
            self.attach_on_error(ty, &marks);
        }
    }

    /// The type and the mark of the method `def` if it is a valid error-path destructor. A destructor was checked with
    /// its signature (`fn_sig`); another method is checked here.
    fn on_error_mark(&mut self, def: DefId) -> Option<(DefId, Mark)> {
        let info = &self.fn_items[&def];
        let (module, item, f, ty) = (info.module, info.item, info.f, info.self_def?);
        if f.sig.name.name == DROP {
            let dtor = self.destructor_of(ty).filter(|d| d.def == def && !d.implicit)?;
            let span = on_error_attr(&item.attrs)?.span;
            return Some((ty, Mark { method: dtor.def, module, span }));
        }
        self.enter_fn(def);
        if self.implicit_kind(&item.attrs) != Some(ImplicitKind::OnError) {
            return None;
        }
        if self.program.def(ty).kind == DefKind::Extension {
            self.report_ext_destructor(ty, &f.sig.name);
            return None;
        }
        let span = on_error_attr(&item.attrs)?.span;
        if !self.check_on_error_sig(def, span) {
            return None;
        }
        if let Some(self_ty) = self.fns[&def].self_ty {
            self.check_destructor_covers(ty, def, self_ty);
        }
        Some((ty, Mark { method: def, module, span }))
    }

    /// Reports an error-path destructor `def` (marked at `attr`) that is not declared as `u0 name(Self self)`. Returns
    /// whether it is well-formed.
    fn check_on_error_sig(&mut self, def: DefId, attr: Span) -> bool {
        let f = self.fn_items[&def].f;
        let (name, sig) = (f.sig.name.name.as_str(), &self.fns[&def]);
        let form = format!("u0 {name}(Self self)");
        let well_formed = sig.receiver.is_none()
            && sig.params.len() == 1
            && Some(sig.params[0].ty) == sig.self_ty
            && sig.ret == self.common.unit;
        let d = if !well_formed {
            self.err(f.sig.span, format!("an error-path destructor must be declared as `{form}`"))
                .local_label(attr, "marked as the error-path destructor here")
                .note("an error exit calls it with the value it gives up and nothing else, and nothing receives a result")
                .hint(format!("declare it as `{form}`, or remove `@implicit(on_error)`"))
        } else if sig.error_ty.is_some() {
            self.err(f.sig.span, "an error-path destructor cannot have an error clause")
                .local_label(attr, "marked as the error-path destructor here")
                .note("it runs while an error leaves the function: there is no caller that could handle a second one")
                .hint("handle the errors inside it (`catch`) and ignore or log them, or panic with `!!`")
        } else if !f.sig.generics.is_empty() {
            self.err(f.sig.span, "an error-path destructor cannot have type parameters of its own")
                .local_label(attr, "marked as the error-path destructor here")
                .note("an error exit calls it with the value it gives up, without type arguments")
                .hint(format!("remove the type parameters: `{form}`"))
        } else {
            return true;
        };
        self.emit(d);
        false
    }

    /// Attaches the error-path destructor of `marks` to the destructor of the struct or enum `ty`: reports a type with
    /// two of them and a type that is not linear.
    fn attach_on_error(&mut self, ty: DefId, marks: &[Mark]) {
        let n = self.program.def(ty).name.clone();
        let name = |c: &Self, m: &Mark| format!("{n}::{}", c.program.def(m.method).name);
        if let [first, second, ..] = marks {
            let (a, b) = (name(self, first), name(self, second));
            let d = Diag::error(second.module, second.span, format!("`{n}` has two error-path destructors, `{a}` and `{b}`"))
                .label(first.module, first.span, format!("`{a}` is marked `@implicit(on_error)` here"))
                .label(second.module, second.span, format!("`{b}` is marked `@implicit(on_error)` here"))
                .note("an error exit gives a value up by exactly one method, so a type can mark only one")
                .hint("keep `@implicit(on_error)` on the method that should run when an error leaves a function");
            self.emit(d);
            return;
        }
        let mark = &marks[0];
        let Some(dtor) = self.destructor_of(ty).filter(|d| !d.implicit) else {
            let decl = self.program.def(ty);
            let d = Diag::error(mark.module, mark.span, format!("`{}` is marked `@implicit(on_error)`, but `{n}` is not linear", name(self, mark)))
                .label(decl.module, decl.span, format!("`{n}` is declared here"))
                .note(format!(
                    "values of `{n}` may be destroyed implicitly, so an error exit destroys them as usual; an \
                     error-path destructor replaces that destruction for linear types, which are otherwise consumed \
                     explicitly"
                ))
                .hint(format!("declare `{n}` `@linear`, or remove `@implicit(on_error)`"));
            self.emit(d);
            return;
        };
        self.set_destructor(ty, Some(Destructor { on_error: Some(mark.method), ..dtor }));
    }
}
