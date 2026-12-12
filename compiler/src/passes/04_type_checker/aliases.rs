//! Type aliases (`use <type> as Name[params]`, D150, `docs/language-reference/src/items/modules.md#type-aliases`).
//!
//! An alias is another name for a type: wherever it is written, the type checker uses its expansion with the type
//! arguments substituted, so an alias and its type are interchangeable. The parameters of a generic alias are the
//! names in brackets after its name (`use [T] as List[T]`); like the parameters of an impl header (D122) they must
//! not name anything visible, so a parameter never shadows a type. Expansions are lowered on first use, so aliases
//! may refer to aliases declared later; an alias that refers to itself is an error.
//!
//! Diagnostics show a type under the name of an alias visible in the module of the message
//! ([`TypeAliases`]), so the messages use the names the code was written with.

use super::Checker;
use super::types::is_primitive_type;
use crate::datastructures::ir::ast;
use crate::datastructures::types::aliases::VisibleAlias;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::generics::Generics;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

impl<'p> Checker<'p> {
    /// Lowers the expansion of every alias and records the aliases visible in each module.
    pub(super) fn alias_sigs(&mut self) {
        let defs: Vec<DefId> = self.alias_items.keys().copied().collect();
        for d in defs {
            let expansion = self.alias_ty(d);
            self.aliases.set_expansion(d, expansion);
        }
        let program = self.program;
        for m in &program.modules {
            let mut names: Vec<(&String, DefId)> = m
                .names
                .iter()
                .filter_map(|(n, b)| match b {
                    Binding::Def(d) if program.def(*d).kind == DefKind::TypeAlias => Some((n, *d)),
                    _ => None,
                })
                .collect();
            // the most specific alias is tried first: aliases without parameters before generic ones
            names.sort_by_key(|(n, d)| (self.generics_of(*d).len(), *n));
            for (name, d) in names {
                let Some(&expansion) = self.alias_tys.get(&d) else { continue };
                let params = self.generics_of(d).len();
                self.aliases.add(m.id, VisibleAlias { name: name.clone(), expansion, params });
            }
        }
    }

    /// The type the alias `def` stands for, in terms of its parameters (`Param 0 ..`).
    pub(super) fn alias_ty(&mut self, def: DefId) -> TyId {
        if let Some(t) = self.alias_tys.get(&def) {
            return *t;
        }
        let Some(&(module, _, named)) = self.alias_items.get(&def) else { return self.common.error };
        if !self.alias_lowering.insert(def) {
            self.report_cyclic_alias(def, named);
            self.alias_tys.insert(def, self.common.error);
            return self.common.error;
        }
        let outer = (self.module, self.self_ty, self.self_def, std::mem::take(&mut self.generics));
        self.enter_module(module);
        self.check_alias_name(&named.name);
        let generics = self.alias_generics(named);
        if !generics.is_empty() {
            self.item_generics.insert(def, generics.clone());
        }
        self.generics = generics;
        let ty = self.lower_ty(&named.target);
        self.check_alias_params_used(named, ty);
        (self.module, self.self_ty, self.self_def, self.generics) = outer;
        self.alias_lowering.remove(&def);
        *self.alias_tys.entry(def).or_insert(ty)
    }

    /// An alias may not be named like a primitive type: the primitive type would always win.
    fn check_alias_name(&mut self, name: &ast::Ident) {
        if is_primitive_type(&name.name) {
            let d = self
                .err(name.span, format!("`{}` is a primitive type and cannot name an alias", name.name))
                .note("the names of the primitive types are reserved: every use would name the primitive type")
                .hint("choose another name for the alias");
            self.emit(d);
        }
    }

    /// The parameters of a generic alias: names that do not resolve to anything visible (D122 style).
    fn alias_generics(&mut self, named: &ast::NamedType) -> Generics {
        for p in &named.generics {
            if is_primitive_type(&p.name.name) || self.program.lookup(self.module, &p.name.name).is_some() {
                let msg = format!("`{}` names something visible here, so it cannot be a parameter of `{}`", p.name.name, named.name.name);
                let d = self
                    .err(p.name.span, msg)
                    .note("the names in brackets after an alias name are its type parameters; a parameter must not hide a visible name")
                    .hint(format!("use a name that is not taken, e.g. `{}[T]`", named.name.name));
                self.emit(d);
            }
        }
        self.lower_generics(&Generics::default(), &named.generics)
    }

    /// Every parameter of an alias must occur in its type (it could not be inferred from the type otherwise).
    fn check_alias_params_used(&mut self, named: &ast::NamedType, ty: TyId) {
        for (i, p) in named.generics.iter().enumerate() {
            let mut used = false;
            self.types.visit_ty(ty, &mut |k| used |= matches!(k, TyKind::Param { index, .. } if *index as usize == i));
            if !used {
                let d = self
                    .err(p.name.span, format!("the parameter `{}` does not occur in the type of the alias", p.name.name))
                    .local_label(named.target.span, format!("the type of `{}`", named.name.name))
                    .note("an alias stands for its type; a parameter that does not occur in it has no meaning")
                    .hint(format!("remove `{}`, or use it in the type", p.name.name));
                self.emit(d);
            }
        }
    }

    fn report_cyclic_alias(&mut self, def: DefId, named: &ast::NamedType) {
        let (name, module) = (&self.program.def(def).name, self.program.def(def).module);
        let d = Diag::error(module, named.target.span, format!("the type alias `{name}` refers to itself"))
            .label(module, named.name.span, format!("`{name}` is declared here"))
            .note("an alias is only another name for its type, so it cannot be part of that type")
            .hint("declare a struct or enum for a recursive type: `struct Node(u32 value, ?*Node next)`");
        self.emit(d);
    }
}
