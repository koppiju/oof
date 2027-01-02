//! Which traits are in scope in a module, and the edit that brings an item into scope with a `use` item. The type
//! checker uses both for method calls (a trait method is found only if its trait is in scope) and for the fix of a
//! call that needs an import; completion uses them to offer such methods with the import.

use super::{Binding, Program};
use crate::datastructures::ir::ast::ItemKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::diag::Edit;

impl Program {
    /// What the name `name`, written at `span` of `module`, denotes among the items: in generated code, names resolve
    /// where the code that produced them was written ([`Expansions::scope_at`]).
    ///
    /// [`Expansions::scope_at`]: crate::datastructures::expansions::Expansions::scope_at
    pub fn lookup_at(&self, module: ModuleId, name: &str, span: Span) -> Option<Binding> {
        self.lookup(self.expansions.scope_at(module, span), name)
    }

    /// Whether the trait `tr` is in scope in `module`: declared there, imported by `use` (explicitly, under any name,
    /// or by a wildcard), or part of the prelude (`docs/language-reference/src/items/traits.md#visibility-of-methods`).
    pub fn trait_in_scope(&self, module: ModuleId, tr: DefId) -> bool {
        let d = self.def(tr);
        if d.module == module || self.lookup(module, &d.name) == Some(Binding::Def(tr)) {
            return true;
        }
        self.module(module).names.values().any(|b| *b == Binding::Def(tr))
    }

    /// The `use` item that imports the item `def` under its own name: `use std.io::{ Write }`.
    pub fn use_line(&self, def: DefId) -> String {
        let d = self.def(def);
        use_line(&self.module(d.module).name, &d.name)
    }

    /// The edit that adds [`Program::use_line`] of `def` to `module`: on a line of its own after the module's last
    /// `use` item, or at the start of the file if it has none.
    pub fn import_edit(&self, module: ModuleId, def: DefId) -> Edit {
        self.import_line_edit(module, self.use_line(def))
    }

    /// The edit that adds the `use` item `line` to `module` (see [`Program::import_edit`]).
    pub fn import_line_edit(&self, module: ModuleId, line: String) -> Edit {
        let items = &self.module(module).ast.items;
        let last_use = items.iter().filter(|i| matches!(i.kind, ItemKind::Use(_))).map(|i| i.span.hi).max();
        match last_use {
            Some(end) => Edit { span: Span::new(end, end), text: format!("\n{line}") },
            None => Edit { span: Span::new(0, 0), text: format!("{line}\n") },
        }
    }
}

/// The `use` item that imports the item `name` of the module `module` under its own name: `use std.io::{ Write }`.
pub(super) fn use_line(module: &str, name: &str) -> String {
    format!("use {module}::{{ {name} }}")
}
