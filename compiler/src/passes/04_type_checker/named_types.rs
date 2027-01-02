//! The part shared by type aliases (`use <type> as Name[params]`) and `ext` types (`ext <type> as Name[params]`,
//! D150): the name and the type parameters of the declaration, and the lowering of its type.
//!
//! The parameters are the names in brackets after the name (`use [T] as List[T]`). Like the parameters of an impl
//! header (D122) they must not name anything visible, so a parameter never shadows a type; every parameter must occur
//! in the type.

use super::Checker;
use super::types::is_primitive_type;
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::generics::Generics;
use crate::datastructures::types::ty::{TyId, TyKind};

impl<'p> Checker<'p> {
    /// Checks the name and declares the type parameters of the `what` (`"alias"`, `` "`ext` type" ``) `def`
    /// declared by `named` in the current module.
    pub(super) fn declare_named_type(&mut self, def: DefId, named: &ast::NamedType, what: &str) {
        self.reject_primitive_name(&named.name, &format!("an {what}"));
        for p in &named.generics {
            if self.program.lookup_at(self.module, &p.name.name, p.name.span).is_some() {
                let msg = format!(
                    "`{}` names something visible here, so it cannot be a parameter of `{}`",
                    p.name.name, named.name.name
                );
                let d = self
                    .err(p.name.span, msg)
                    .note(format!(
                        "the names in brackets after the name of an {what} are its type parameters; a parameter must \
                         not hide a visible name"
                    ))
                    .hint(format!("use a name that is not taken, e.g. `{}[T]`", named.name.name));
                self.emit(d);
            }
        }
        let generics = self.lower_generics(&Generics::default(), &named.generics);
        if !generics.is_empty() {
            self.item_generics.insert(def, generics);
        }
    }

    /// Reports the `name` of a declared type, trait or type parameter (`what`, with its article) if it is the name of a
    /// primitive type.
    pub(super) fn reject_primitive_name(&mut self, name: &ast::Ident, what: &str) {
        if !is_primitive_type(&name.name) {
            return;
        }
        let (_, noun) = what.split_once(' ').unwrap_or(("", what));
        let d = self
            .err(name.span, format!("`{}` is a primitive type and cannot name {what}", name.name))
            .note("the names of the primitive types are reserved: every use would name the primitive type")
            .hint(format!("choose another name for the {noun}"));
        self.emit(d);
    }

    /// The type of the `what` `def` declared by `named` in `module`, in terms of its parameters (`Param 0 ..`).
    /// Can be called while other code is checked: the context is restored.
    pub(super) fn lower_named_type(&mut self, def: DefId, module: ModuleId, named: &ast::NamedType, what: &str) -> TyId {
        self.in_declaration_of(def, module, |c| {
            let ty = c.lower_ty(&named.target);
            c.check_params_used(named, ty, what);
            ty
        })
    }

    /// Runs `f` in `module` with the type parameters of the declaration `def`. Can be called while other code is
    /// checked: the context is restored.
    pub(super) fn in_declaration_of<T>(&mut self, def: DefId, module: ModuleId, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = (self.module, self.self_ty, self.self_def, std::mem::take(&mut self.generics));
        self.enter_module(module);
        self.generics = self.generics_of(def);
        let out = f(self);
        (self.module, self.self_ty, self.self_def, self.generics) = outer;
        out
    }

    /// Every parameter must occur in the type (it could not be inferred from the type otherwise).
    fn check_params_used(&mut self, named: &ast::NamedType, ty: TyId, what: &str) {
        for (i, p) in named.generics.iter().enumerate() {
            let mut used = false;
            self.types.visit_ty(ty, &mut |k| used |= matches!(k, TyKind::Param { index, .. } if *index as usize == i));
            if !used {
                let d = self
                    .err(p.name.span, format!("the parameter `{}` does not occur in the type of the {what}", p.name.name))
                    .local_label(named.target.span, format!("the type of `{}`", named.name.name))
                    .note(format!("the {what} is made from its type; a parameter that does not occur in it has no meaning"))
                    .hint(format!("remove `{}`, or use it in the type", p.name.name));
                self.emit(d);
            }
        }
    }
}
