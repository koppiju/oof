//! Rename: the declaration and every use of a local, parameter, item, field, method or variant in the whole program,
//! as one workspace edit. A method declared by a trait is renamed together with the methods that implement it.
//!
//! Names of the standard library, modules (named by their files), impls and the receiver `this` cannot be renamed;
//! the new name must be an identifier that is not a keyword or primitive type.

use std::collections::HashMap;

use lsp_types::{Location, Position, PrepareRenameResponse, TextEdit, Url, WorkspaceEdit};

use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind};
use crate::datastructures::types::def::DefId;
use crate::passes::lexer::Keyword;
use crate::passes::resolver::{Binding, Layer};
use crate::passes::type_checker::is_primitive_type;

use super::FileView;
use super::context::{is_name_char, name_start};

/// The refusal of a rename where no name is.
const NO_NAME: &str = "there is no name to rename here";

/// The refusal of a rename of a tuple element.
const TUPLE_ELEMENT: &str = "the name of a tuple element is part of a type, which can be written in many places: change \
                             it in the type, and the compiler reports the uses";

impl FileView<'_> {
    /// The name that a rename at `position` would change, or why it cannot be renamed.
    pub fn prepare_rename(&self, position: Position) -> Result<PrepareRenameResponse, String> {
        let (id, span) = self.symbol_at(position).ok_or_else(|| self.not_a_symbol(position))?;
        self.renamable(id)?;
        let range = self.range(span).ok_or("the file is not part of the program")?;
        Ok(PrepareRenameResponse::Range(range))
    }

    /// The edits that rename the symbol at `position` to `new_name`, or why it cannot be renamed.
    pub fn rename(&self, position: Position, new_name: &str) -> Result<WorkspaceEdit, String> {
        let (id, _) = self.symbol_at(position).ok_or_else(|| self.not_a_symbol(position))?;
        self.renamable(id)?;
        check_new_name(new_name)?;
        let mut changes: HashMap<Url, Vec<TextEdit>> = HashMap::new();
        for symbol in self.renamed_together(id)? {
            for Location { uri, range } in self.occurrences(symbol) {
                let edits = changes.entry(uri).or_default();
                if !edits.iter().any(|e| e.range == range) {
                    edits.push(TextEdit { range, new_text: new_name.to_string() });
                }
            }
        }
        Ok(WorkspaceEdit { changes: Some(changes), ..WorkspaceEdit::default() })
    }

    /// Why there is no symbol to rename at `position`: no name, or a name the compiler declares itself (a function
    /// of the standard library implemented by the compiler).
    fn not_a_symbol(&self, position: Position) -> String {
        let program = &self.analysis.program;
        let source = &program.module(self.module).source;
        let Some(offset) = self.offset(position) else { return NO_NAME.into() };
        if self.tuple_element_text(offset).is_some() {
            return TUPLE_ELEMENT.into();
        }
        let end = offset + source[offset..].len() - source[offset..].trim_start_matches(is_name_char).len();
        let name = &source[name_start(source, offset)..end];
        let module_of = |d: &DefId| program.module(program.def(*d).module).name.clone();
        let declared_in = match program.lookup(self.module, name) {
            Some(Binding::Def(d)) => Some(module_of(&d)),
            Some(Binding::Fns(fs)) => fs.first().map(module_of),
            _ => None,
        };
        match declared_in.filter(|m| Layer::of_module(m).is_some()) {
            Some(m) => std_message(name, &m),
            None => NO_NAME.into(),
        }
    }

    /// Whether the symbol `id` can be renamed (otherwise why not).
    fn renamable(&self, id: SymbolId) -> Result<(), String> {
        let symbol = self.table().symbol(id);
        let module = self.analysis.program.module(symbol.module);
        match symbol.kind {
            _ if module.is_library() => Err(std_message(&symbol.name, &module.name)),
            _ if symbol.implicit => Err(format!("`{}` is the receiver of its method and cannot be renamed", symbol.name)),
            SymbolKind::Module => {
                Err(format!("modules are named by their files: rename the file `{}` instead", module.file.display()))
            }
            SymbolKind::Impl => Err("an impl has no name".into()),
            _ => Ok(()),
        }
    }

    /// The symbols that must be renamed together with the symbol `id`: a trait method with the methods that
    /// implement it. Fails if one of them cannot be renamed (a method implementing a trait of the standard library).
    fn renamed_together(&self, id: SymbolId) -> Result<Vec<SymbolId>, String> {
        let Entity::Def(def) = self.table().entity(id) else { return Ok(vec![id]) };
        let Some(typed) = self.analysis.typed.as_ref() else { return Ok(vec![id]) };
        let implemented = |member: DefId| typed.generic.impls.iter().filter_map(move |imp| imp.members.get(&member));
        // the trait member that `def` is or implements
        let member = typed.generic.trait_of_member(def).map(|_| def).or_else(|| {
            typed.generic.impls.iter().find_map(|imp| imp.members.iter().find(|(_, f)| **f == def).map(|(m, _)| *m))
        });
        let Some(member) = member else { return Ok(vec![id]) };
        let defs = std::iter::once(member).chain(implemented(member).copied());
        let symbols: Vec<SymbolId> = defs.filter_map(|d| self.table().of(Entity::Def(d))).collect();
        for symbol in &symbols {
            self.renamable(*symbol)?;
        }
        Ok(symbols)
    }

    /// The declaration and the uses of the symbol `id`.
    fn occurrences(&self, id: SymbolId) -> Vec<Location> {
        let symbol = self.table().symbol(id);
        let declaration = std::iter::once((symbol.module, symbol.name_span));
        let uses = self.table().references_to(id).map(|r| (r.module, r.span));
        declaration.chain(uses).filter_map(|(module, span)| self.files.location(module, span)).collect()
    }
}

/// The message of a refused rename of `name`, declared in the module `module` of the library shipped with the compiler.
fn std_message(name: &str, module: &str) -> String {
    format!("`{name}` is declared in the library shipped with the compiler (`{module}`), which cannot be changed")
}

/// Whether `name` can be the new name of a symbol (otherwise why not).
fn check_new_name(name: &str) -> Result<(), String> {
    let starts_well = name.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    if !starts_well || !name.chars().all(is_name_char) {
        return Err(format!(
            "`{name}` is not a name: names start with an ASCII letter or `_` and consist of ASCII letters, digits and `_`"
        ));
    }
    if Keyword::from_word(name).is_some() {
        return Err(format!("`{name}` is a keyword and cannot be used as a name"));
    }
    if is_primitive_type(name) {
        return Err(format!("`{name}` is the name of a primitive type and cannot be used as a name"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_names_are_identifiers_but_no_keywords() {
        assert_eq!(check_new_name("total_2"), Ok(()));
        assert!(check_new_name("größe").unwrap_err().contains("is not a name"));
        assert!(check_new_name("2x").unwrap_err().contains("is not a name"));
        assert!(check_new_name("a-b").unwrap_err().contains("is not a name"));
        assert!(check_new_name("").unwrap_err().contains("is not a name"));
        assert!(check_new_name("while").unwrap_err().contains("is a keyword"));
        assert!(check_new_name("u32").unwrap_err().contains("primitive type"));
    }
}
