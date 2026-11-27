//! Type aliases (`use <type> as Name[params]`, D150, `docs/language-reference/src/items/modules.md`): an alias is
//! another name for a type, not a type of its own, so the type checker replaces it by its expansion. This table keeps
//! the aliases visible in each module, so that diagnostics and hover can show a type under the alias name that the
//! module uses for it.

use std::collections::HashMap;

use super::def::{DefId, ModuleId};
use super::ty::{TyId, TyKind, Types};

/// An alias visible in a module.
#[derive(Debug, Clone, PartialEq)]
pub struct VisibleAlias {
    /// the name the module knows the alias by
    pub name: String,
    /// the aliased type, in terms of the alias's parameters `Param 0 .. Param params`
    pub expansion: TyId,
    pub params: usize,
}

/// The type aliases visible in each module (declared or imported), in the order in which they are tried.
#[derive(Debug, Clone, Default)]
pub struct TypeAliases {
    by_module: HashMap<ModuleId, Vec<VisibleAlias>>,
    /// alias → its expansion
    expansions: HashMap<DefId, TyId>,
}

impl TypeAliases {
    /// Records the expansion of the alias `def` (in terms of its parameters).
    pub fn set_expansion(&mut self, def: DefId, expansion: TyId) {
        self.expansions.insert(def, expansion);
    }

    /// The expansion of the alias `def`, if it was lowered.
    pub fn expansion(&self, def: DefId) -> Option<TyId> {
        self.expansions.get(&def).copied()
    }

    /// Makes `alias` visible in `module` (after the aliases added before).
    pub fn add(&mut self, module: ModuleId, alias: VisibleAlias) {
        self.by_module.entry(module).or_default().push(alias);
    }

    /// The first alias visible in `module` whose expansion is `ty`, with its type arguments. An alias of a bare
    /// parameter (`use T as Same[T]`) would name every type and is never used for display.
    pub fn name_of(&self, types: &Types, module: ModuleId, ty: TyId) -> Option<(String, Vec<TyId>)> {
        self.by_module.get(&module)?.iter().find_map(|a| {
            if matches!(types.kind(a.expansion), TyKind::Param { .. }) {
                return None;
            }
            let args = types.exact_instance_args(a.expansion, ty)?;
            let args: Option<Vec<TyId>> = (0..a.params).map(|i| args.get(i).copied().flatten()).collect();
            Some((a.name.clone(), args?))
        })
    }
}
