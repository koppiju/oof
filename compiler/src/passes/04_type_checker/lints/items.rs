//! Private items that nothing uses: functions, structs, enums (union enums too) and globals declared without `pub`
//! that no code of their module names outside their own declaration (a recursive call or a field of the struct's own
//! type does not count, nor does the header of an `impl` block for the type).
//!
//! A name in broken code counts as a use, and so does one that a template of a generator looks up in the module.
//!
//! Not reported: `main`, `@test`, `@entry_hook` and generator (`@implements`) functions, the library functions the
//! compiler calls (`LangItems::functions`), functions of `impl` blocks, traits and `extern` blocks, and names starting
//! with `_`, and types declared inside a struct (the struct itself is reported).

use super::templates::TemplateNames;
use super::{Lint, Lints};
use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::Entity;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::diag::{Diag, Edit, Fix};

/// The attributes that make a function used by the compiler or the runtime rather than by the program.
const USED_BY_THE_COMPILER: [&str; 5] = ["test", "entry_hook", "intrinsic", "export", "implements"];

impl Lints<'_> {
    pub(super) fn unused_items(&mut self, module: ModuleId, in_templates: &TemplateNames) {
        let m = self.program.module(module);
        // the self types and traits of `impl` blocks name the type without using it
        let impl_headers: Vec<Span> = m
            .ast
            .items
            .iter()
            .filter_map(|i| match &i.kind {
                ItemKind::Impl(imp) => Some(Span::new(i.span.lo, imp.self_ty.span.hi)),
                _ => None,
            })
            .collect();
        for item in &m.ast.items {
            let Some(what) = unused_candidate(item) else { continue };
            let Some(def) = self.program.node_defs.get(&(module, item.id)).copied() else { continue };
            let name = &self.program.def(def).name;
            let is_main = name == "main" && module == self.program.root;
            let called_by_compiler = self.typed.generic.lang.functions().any(|f| f == def);
            // a type declared inside a struct is used by the field it is declared for
            if self.program.nested_types.outer(def).is_some() {
                continue;
            }
            if is_main || called_by_compiler || name.starts_with('_') || self.allowed(def, Lint::UnusedItem) {
                continue;
            }
            let maybe_used = in_templates.contains(name.as_str())
                || self.damage.covers(module, item.span)
                || self.damage.names(self.program, module, name, item.span);
            if !maybe_used && !self.is_used(def, item.span, &impl_headers) {
                self.diags.push(self.unused_item(module, item, def, what));
            }
        }
    }

    /// Whether the item `def`, declared at `decl`, is named anywhere outside its declaration and `ignored`.
    fn is_used(&self, def: DefId, decl: Span, ignored: &[Span]) -> bool {
        let Some(symbol) = self.symbols.of(Entity::Def(def)) else { return true };
        let module = self.program.def(def).module;
        let inside = |s: Span, outer: Span| outer.lo <= s.lo && s.hi <= outer.hi;
        self.symbols
            .references_to(symbol)
            .any(|r| r.module != module || !(inside(r.span, decl) || ignored.iter().any(|i| inside(r.span, *i))))
    }

    fn unused_item(&self, module: ModuleId, item: &ast::Item, def: DefId, what: &str) -> Diag {
        let decl = self.program.def(def);
        let name = &decl.name;
        let removal = Edit::removal(self.source(module), item.span);
        Diag::warning(module, decl.span, format!("the {what} `{name}` is never used"))
            .local_label(item.span, format!("`{name}` is declared here without `pub`"))
            .note(format!("a private {what} can only be used in its module, and no code of the module uses `{name}`"))
            .hint("declare it `pub` if other modules should use it, or start its name with `_` to keep it unused on purpose")
            .fix(Fix { title: format!("remove the {what} `{name}`"), edits: vec![removal] })
            .notes(self.template_note(module, name))
            .note(Lint::UnusedItem.allow_note())
    }
}

/// What the item is ("function", ...) if it is private and may be unused.
fn unused_candidate(item: &ast::Item) -> Option<&'static str> {
    if item.is_pub || item.attrs.iter().any(|a| USED_BY_THE_COMPILER.contains(&a.name.name.as_str())) {
        return None;
    }
    match &item.kind {
        ItemKind::Fn(f) if f.body.is_some() => Some("function"),
        ItemKind::Struct(_) => Some("struct"),
        ItemKind::Enum(_) | ItemKind::UnionEnum(_) => Some("enum"),
        ItemKind::Static(_) => Some("global variable"),
        _ => None,
    }
}
