//! The names in the templates `code { .. }` of generators (D239). They are looked up in the module of the generator
//! that returns the code, also those of templates in the modules that help it. So what such a template names there is
//! used, although no code of the module says so.

use super::Lints;
use crate::datastructures::ir::ast::ItemKind;
use crate::datastructures::types::def::ModuleId;
use crate::passes::type_checker::damage::words;
use crate::utils::fx_hash::FxHashSet;

/// The names in the code of templates, whatever they name there.
pub(super) type TemplateNames<'a> = FxHashSet<&'a str>;

impl<'a> Lints<'a> {
    /// The names that templates look up in `module`: none if it declares no generator, otherwise those in the templates
    /// of the module and of the program's modules that it uses, directly or through others.
    pub(super) fn names_in_templates(&self, module: ModuleId) -> TemplateNames<'a> {
        let mut names = TemplateNames::default();
        if !self.has_generator(module) {
            return names;
        }
        let mut seen: FxHashSet<ModuleId> = FxHashSet::from_iter([module]);
        let mut work = vec![module];
        while let Some(m) = work.pop() {
            names.extend(self.own_template_names(m));
            let data = self.program.module(m);
            let used = data.ast.items.iter().filter_map(|item| match &item.kind {
                ItemKind::Use(u) => self.imported_module(m, u),
                _ => None,
            });
            work.extend(used.filter(|u| !self.program.module(*u).is_library() && seen.insert(*u)));
        }
        names
    }

    /// The note for something unused in `module` called `name`, if a template of the module names it: the name is
    /// looked up elsewhere.
    pub(super) fn template_note(&self, module: ModuleId, name: &str) -> Option<String> {
        let elsewhere = !self.has_generator(module) && self.own_template_names(module).any(|n| n == name);
        elsewhere.then(|| {
            format!(
                "a template of this module names `{name}`, but the names in a template are looked up in the module of the \
                 generator that returns the code: `{name}` is needed there"
            )
        })
    }

    /// The names in the templates written in `module`.
    fn own_template_names(&self, module: ModuleId) -> impl Iterator<Item = &'a str> {
        let (source, symbols) = (self.source(module), self.symbols);
        symbols.template_code(module).flat_map(|part| words(&source[part.lo..part.hi]).map(|(_, word)| word))
    }

    fn has_generator(&self, module: ModuleId) -> bool {
        self.typed.annotations.generators.values().any(|g| g.module == module)
    }
}
