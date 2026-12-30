//! `use` items whose names nothing uses. A name is used if code of the module (outside the `use` items) names what
//! it imports under the imported name; a glob import is used if code of the module names any item of the imported
//! module. An import of a module that declares methods of built-in types (`std.str`, D198) is used by a call of one
//! of them. In a module with broken code, a name in that code counts as a use, and an import that code may use
//! without naming it (a glob, a trait, a module with methods of built-in types) is not
//! reported. In the module of a generator, the names in its templates count as uses (`templates`). `pub use` (a re-export) is never reported: other modules may use it.

use std::collections::HashSet;

use super::templates::TemplateNames;
use super::{Lint, Lints};
use crate::datastructures::ir::ast::{self, ItemKind, UseTree};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolId};
use crate::datastructures::types::def::ModuleId;
use crate::passes::resolver::{Binding, module_target};
use crate::utils::diag::{Diag, Edit, Fix};

/// A `use` item of the module being checked.
struct UseDecl<'a> {
    item: &'a ast::Item,
    u: &'a ast::UseItem,
    /// the imported module
    target: ModuleId,
}

impl Lints<'_> {
    pub(super) fn unused_imports(&mut self, module: ModuleId, in_templates: &TemplateNames) {
        if self.module_allows(module, Lint::UnusedImport) {
            return;
        }
        let m = self.program.module(module);
        let uses: Vec<UseDecl> = m
            .ast
            .items
            .iter()
            .filter(|i| !i.is_pub)
            .filter_map(|item| match &item.kind {
                ItemKind::Use(u) => Some(UseDecl { item, u, target: self.imported_module(module, u)? }),
                _ => None,
            })
            .collect();
        let use_spans: Vec<Span> =
            m.ast.items.iter().filter(|i| matches!(i.kind, ItemKind::Use(_))).map(|i| i.span).collect();
        for decl in &uses {
            self.check_use(module, decl, &use_spans, in_templates);
        }
    }

    /// The module a `use` item imports from (`None` if it did not load).
    pub(super) fn imported_module(&self, module: ModuleId, u: &ast::UseItem) -> Option<ModuleId> {
        let names: Vec<&str> = u.module.iter().map(|s| s.name.as_str()).collect();
        let src_dir = self.program.source_root();
        let (name, _) = module_target(self.program.module(module), &src_dir, &self.program.dependencies, u.relative, &names)?;
        self.program.module_named(&name)
    }

    fn check_use(&mut self, module: ModuleId, decl: &UseDecl, use_spans: &[Span], in_templates: &TemplateNames) {
        let named = |symbols: &HashSet<SymbolId>| {
            symbols.iter().any(|s| in_templates.contains(self.symbols.symbol(*s).name.as_str()))
        };
        let module_name = self.program.module(decl.target).display_name().to_string();
        match &decl.u.tree {
            UseTree::Module { alias } => {
                let name = alias.as_ref().or(decl.u.module.last()).map(|i| i.name.as_str()).unwrap_or_default();
                let symbols: HashSet<SymbolId> = self.symbols.of(Entity::Module(decl.target)).into_iter().collect();
                let methods = self.builtin_methods(decl.target);
                if !in_templates.contains(name)
                    && !named(&methods)
                    && !self.maybe_used(module, decl, name, !methods.is_empty())
                    && !self.names_used(module, &symbols, Some(name), use_spans)
                    && !self.names_used(module, &methods, None, use_spans)
                {
                    let msg = format!("the module `{module_name}` is imported as `{name}` but `{name}` is never used");
                    self.diags.push(self.unused_use(module, decl.item, msg).notes(self.template_note(module, name)));
                }
            }
            UseTree::Glob => {
                let names = self.program.module(decl.target).names.keys();
                let symbols: HashSet<SymbolId> = names.flat_map(|n| self.entry_symbols(decl.target, n)).collect();
                if !self.damage.is_in(module) && !named(&symbols) && !self.names_used(module, &symbols, None, use_spans) {
                    let msg = format!("nothing that `use {module_name}::*` imports is used");
                    self.diags.push(self.unused_use(module, decl.item, msg));
                }
            }
            UseTree::Items(entries) => {
                let unused: Vec<usize> = (0..entries.len())
                    .filter(|&i| {
                        let bound = entries[i].alias.as_ref().unwrap_or(&entries[i].name);
                        let symbols = self.entry_symbols(decl.target, &entries[i].name.name);
                        let methods = self.trait_methods(decl.target, &entries[i].name.name);
                        !symbols.is_empty()
                            && !in_templates.contains(bound.name.as_str())
                            && !named(&methods)
                            && !self.maybe_used(module, decl, &bound.name, !methods.is_empty())
                            && !self.names_used(module, &symbols, Some(&bound.name), use_spans)
                            && !self.names_used(module, &methods, None, use_spans)
                    })
                    .collect();
                if !unused.is_empty() && unused.len() == entries.len() {
                    let names: Vec<String> = entries.iter().map(|e| format!("`{}`", e.name.name)).collect();
                    let msg = match names.as_slice() {
                        [one] => format!("the import {one} is never used"),
                        _ => format!("none of the imports {} is used", names.join(", ")),
                    };
                    let names = entries.iter().map(|e| &e.alias.as_ref().unwrap_or(&e.name).name);
                    let note = names.filter_map(|n| self.template_note(module, n)).next();
                    self.diags.push(self.unused_use(module, decl.item, msg).notes(note));
                } else {
                    for i in unused {
                        self.diags.push(self.unused_entry(module, decl, entries, i));
                    }
                }
            }
        }
    }

    /// Whether broken code of `module` may use what `decl` imports as `name`, also without naming it if `unnamed`.
    fn maybe_used(&self, module: ModuleId, decl: &UseDecl, name: &str, unnamed: bool) -> bool {
        self.damage.is_in(module) && (unnamed || self.damage.names(self.program, module, name, decl.item.span))
    }

    /// The symbols of the item `name` of the module `target` (all overloads of a function).
    fn entry_symbols(&self, target: ModuleId, name: &str) -> HashSet<SymbolId> {
        let defs = match self.program.module(target).names.get(name) {
            Some(Binding::Def(d)) => vec![Entity::Def(*d)],
            Some(Binding::Fns(fs)) => fs.iter().map(|f| Entity::Def(*f)).collect(),
            Some(Binding::Module(m)) => vec![Entity::Module(*m)],
            None => Vec::new(),
        };
        defs.into_iter().filter_map(|e| self.symbols.of(e)).collect()
    }

    /// The methods of built-in types that the module `target` declares (`impl []char` in `std.str`, D198): a call of
    /// one uses the import of the module, as only programs that load the module have them.
    fn builtin_methods(&self, target: ModuleId) -> HashSet<SymbolId> {
        let declared = self.typed.builtin_methods.iter().filter(|f| self.program.def(**f).module == target);
        declared.filter_map(|f| self.symbols.of(Entity::Def(*f))).collect()
    }

    /// The methods that calls find through the trait `name` of the module `target` (if it is a trait): its members
    /// and the functions implementing them. Method calls find a trait's methods only if the trait is in scope, so
    /// they use its import without naming it.
    fn trait_methods(&self, target: ModuleId, name: &str) -> HashSet<SymbolId> {
        let Some(Binding::Def(d)) = self.program.module(target).names.get(name) else { return HashSet::new() };
        let Some(t) = self.typed.generic.traits.get(d) else { return HashSet::new() };
        let impls = self.typed.generic.impls.iter().filter(|i| i.trait_ == *d);
        let fns = t.members.iter().copied().chain(impls.flat_map(|i| i.members.values().copied()));
        fns.filter_map(|f| self.symbols.of(Entity::Def(f))).collect()
    }

    /// Whether code of `module` outside the `use` items names one of `symbols` (as `name`, if given).
    fn names_used(
        &self,
        module: ModuleId,
        symbols: &HashSet<SymbolId>,
        name: Option<&str>,
        use_spans: &[Span],
    ) -> bool {
        symbols.iter().flat_map(|s| self.symbols.references_to(*s)).any(|r| {
            r.module == module
                && !use_spans.iter().any(|s| contains(*s, r.span))
                && name.is_none_or(|n| self.text(module, r.span) == n)
        })
    }

    /// The warning for a whole `use` item that imports nothing used.
    fn unused_use(&self, module: ModuleId, item: &ast::Item, msg: String) -> Diag {
        let removal = Edit::removal(self.source(module), item.span);
        Diag::warning(module, item.span, msg)
            .local_label(item.span, "this `use` item is not needed")
            .note("no code of this module names what the `use` item imports")
            .fix(Fix { title: "remove the `use` item".into(), edits: vec![removal] })
            .note("`pub use` re-exports names for other modules and is never reported")
            .note(Lint::UnusedImport.allow_note())
    }

    /// The warning for the unused entry `i` of the `use` item `decl`.
    fn unused_entry(&self, module: ModuleId, decl: &UseDecl, entries: &[ast::UseEntry], i: usize) -> Diag {
        let entry = &entries[i];
        let name = &entry.name.name;
        let span = entry_span(entry);
        let removed = match (entries.get(i + 1), i.checked_sub(1).map(|p| &entries[p])) {
            (Some(next), _) => Span::new(span.lo, entry_span(next).lo),
            (None, Some(prev)) => Span::new(entry_span(prev).hi, span.hi),
            (None, None) => span,
        };
        Diag::warning(module, span, format!("the import `{name}` is never used"))
            .local_label(decl.item.span, "in this `use` item")
            .note(format!("no code of this module names `{name}`"))
            .fix(Fix::replace(format!("remove `{name}` from the `use` item"), removed, ""))
            .notes(self.template_note(module, &entry.alias.as_ref().unwrap_or(&entry.name).name))
            .note(Lint::UnusedImport.allow_note())
    }
}

/// The span of an entry of a `use` item, with its alias.
fn entry_span(entry: &ast::UseEntry) -> Span {
    let hi = entry.alias.as_ref().map_or(entry.name.span.hi, |a| a.span.hi);
    Span::new(entry.name.span.lo, hi)
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.lo <= inner.lo && inner.hi <= outer.hi
}
