//! Type aliases (`use <type> as Name[params]`, D150, `docs/language-reference/src/items/modules.md#type-aliases`).
//!
//! An alias is another name for a type: wherever it is written, the type checker uses its expansion with the type
//! arguments substituted, so an alias and its type are interchangeable (its parameters: `named_types.rs`).
//! Expansions are lowered on first use, so aliases may refer to aliases declared later; an alias that refers to
//! itself is an error.
//!
//! Diagnostics show a type under the name of an alias visible in the module of the message
//! ([`TypeAliases`]), so the messages use the names the code was written with.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::types::aliases::VisibleAlias;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

impl<'p> Checker<'p> {
    /// Lowers the expansion of every alias and records the aliases visible in each module.
    pub(super) fn alias_sigs(&mut self) {
        let mut defs: Vec<DefId> = self.alias_items.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        for d in defs {
            let expansion = self.alias_ty(d);
            self.aliases.set_expansion(d, expansion);
        }
        self.deprecate_set_aliases();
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

    /// The type the alias `def` stands for, in terms of its parameters (`Param 0 ..`), or the type of the union enum
    /// `def` (D234).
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
        let ty = match self.program.def(def).kind {
            DefKind::UnionEnum => self.in_declaration_of(def, module, |c| c.union_enum_ty(def, named)),
            _ => self.lower_named_type(def, module, named, "alias"),
        };
        self.alias_lowering.remove(&def);
        *self.alias_tys.entry(def).or_insert(ty)
    }

    /// Reports the type aliases and `ext` types `cycle`, each made from a path through the next one and the last from
    /// one through the first (`use B::X as A`, `use A::Y as B`), once for every cycle.
    pub(super) fn report_alias_cycle(&mut self, cycle: &[DefId]) {
        if cycle.iter().any(|d| !self.cyclic_aliases.insert(*d)) {
            return;
        }
        // from the first declaration on, wherever the cycle was entered
        let first = (0..cycle.len()).min_by_key(|i| cycle[*i]).unwrap_or(0);
        let cycle: Vec<DefId> = cycle[first..].iter().chain(&cycle[..first]).copied().collect();
        let def = self.program.def(cycle[0]);
        let what = if def.kind == DefKind::Extension { "extension type" } else { "type alias" };
        let names: Vec<String> = cycle.iter().map(|d| format!("`{}`", self.program.def(*d).name)).collect();
        let through = match names.len() {
            1 => String::new(),
            _ => format!(" through {}", names[1..].join(", ")),
        };
        let mut d = Diag::error(def.module, def.span, format!("the {what} {} refers to itself{through}", names[0]));
        for (i, declared) in cycle.iter().enumerate() {
            let next = &names[(i + 1) % names.len()];
            d = d.with_label(self.def_label(*declared, format!("the type of {} is looked up in {next}", names[i])));
        }
        let d = d
            .note(format!("a path such as `{}::T` names a member of the type, so that type must be known first", def.name))
            .hint("start one of the paths with the struct or the module that declares the type");
        self.emit(d);
    }

    fn report_cyclic_alias(&mut self, def: DefId, named: &ast::NamedType) {
        let (name, module) = (&self.program.def(def).name, self.program.def(def).module);
        let d = match self.program.def(def).kind {
            DefKind::UnionEnum => Diag::error(module, named.target.span, format!("the enum `{name}` is its own member"))
                .label(module, named.name.span, format!("`{name}` is declared here"))
                .note("a union enum has the variants of its members, so it cannot be one of them, not even indirectly")
                .hint(format!("remove `{name}` from the members")),
            _ => Diag::error(module, named.target.span, format!("the type alias `{name}` refers to itself"))
                .label(module, named.name.span, format!("`{name}` is declared here"))
                .note("an alias is only another name for its type, so it cannot be part of that type")
                .hint("declare a struct or enum for a recursive type: `struct Node(u32 value, ?*Node next)`"),
        };
        self.emit(d);
    }
}
