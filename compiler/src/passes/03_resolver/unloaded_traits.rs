//! The traits of the library modules a program does not load, for the hint of a method call that finds no method:
//! `f.read_to_end(..)` on a `File` of `std.fs` needs the trait `Read` of `std.io`, which `use std.fs` does not load.
//!
//! The library is scanned when such a hint is needed, not while a program is checked, so that checking a correct
//! program costs nothing. Only modules whose text contains a trait declaration are parsed (through the process-wide
//! cache of parsed library modules), and a module's names are resolved by its own items and `use` items (following
//! `pub use` re-exports), without loading it.
//!
//! An impl counts only if it is declared in the module of its trait: importing the trait then loads the impl too.
//! (An impl in a third module, such as `std.collections` implementing a trait of `std.cmp`, would need a second
//! `use`; the library declares such impls only for traits of the prelude, which are always in scope.)

use std::collections::HashSet;
use std::sync::Arc;

use super::Program;
use super::library::Library;
use super::parsed::parse_library_module;
use crate::datastructures::ir::ast::{self, ItemKind, UseTree};

/// How many `pub use` re-exports are followed to find where a type is declared.
const MAX_REEXPORTS: usize = 4;

/// The type an impl must be written for, as far as a hint tells types apart: a named type (struct, enum, `ext` type)
/// by the module declaring it and its name, any other type by its source form without spaces (`[]char`, `u8`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImplTarget {
    Named { module: String, name: String },
    Other(String),
}

impl ImplTarget {
    /// The target of the type written `text` that is not a named type.
    pub fn other(text: &str) -> ImplTarget {
        ImplTarget::Other(without_spaces(text))
    }
}

/// A trait of a library module that the program does not load.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnloadedTrait {
    /// the dotted name of its module
    pub module: String,
    pub name: String,
}

impl UnloadedTrait {
    /// The `use` item that imports the trait: `use std.io::{ Read }`.
    pub fn use_line(&self) -> String {
        super::scope::use_line(&self.module, &self.name)
    }
}

impl Program {
    /// A public trait of a library module this program does not load that has a method `method` (with a receiver)
    /// and is implemented for `target` in its own module; the first by module name if several are (see the module
    /// documentation).
    pub fn unloaded_trait_with_method(&self, method: &str, target: &ImplTarget) -> Option<UnloadedTrait> {
        let library = Library::embedded();
        let loaded: HashSet<&str> = self.modules.iter().map(|m| m.name.as_str()).collect();
        let unloaded = library.module_names().filter(|m| !loaded.contains(m));
        unloaded.filter_map(|m| LibraryModule::parse(library, m)).find_map(|module| module.trait_for(method, target))
    }
}

/// A parsed library module.
struct LibraryModule<'l> {
    library: &'l Library,
    name: String,
    ast: Arc<ast::Module>,
    source: &'l str,
}

impl<'l> LibraryModule<'l> {
    /// The module `name` of `library` if it declares a trait (judged by its text, before parsing).
    fn parse(library: &'l Library, name: &str) -> Option<Self> {
        let source = library.source(name).filter(|s| s.contains("trait "))?;
        Some(Self::parse_any(library, name, source))
    }

    fn parse_any(library: &'l Library, name: &str, source: &'l str) -> Self {
        let (ast, _) = parse_library_module(source);
        LibraryModule { library, name: name.to_string(), ast, source }
    }

    /// The public trait of this module with the method `method` that this module implements for `target`.
    fn trait_for(&self, method: &str, target: &ImplTarget) -> Option<UnloadedTrait> {
        self.ast.items.iter().find_map(|item| match &item.kind {
            ItemKind::Trait(t) if item.is_pub && has_method(&t.items, method) && self.implements(&t.name.name, target) => {
                Some(UnloadedTrait { module: self.name.clone(), name: t.name.name.clone() })
            }
            _ => None,
        })
    }

    /// Whether this module declares an impl of its trait `trait_name` for `target`.
    fn implements(&self, trait_name: &str, target: &ImplTarget) -> bool {
        self.ast.items.iter().any(|item| match &item.kind {
            ItemKind::Impl(imp) => {
                let names_trait = imp.trait_.as_ref().is_some_and(|t| matches!(t.segments.as_slice(), [n] if n.name == trait_name));
                names_trait && self.is_type(&imp.self_ty, target)
            }
            _ => false,
        })
    }

    /// Whether the type `ty` written in this module is `target`.
    fn is_type(&self, ty: &ast::Type, target: &ImplTarget) -> bool {
        match (target, &ty.kind) {
            (ImplTarget::Named { module, name }, ast::TypeKind::Path { path, .. }) => {
                self.resolve(&path.segments, MAX_REEXPORTS).is_some_and(|(m, n)| m == *module && n == *name)
            }
            (ImplTarget::Named { .. }, _) => false,
            (ImplTarget::Other(text), _) => self.source.get(ty.span.lo..ty.span.hi).is_some_and(|t| without_spaces(t) == *text),
        }
    }

    /// The module declaring the type that `segments` (`Name` or `module::Name`) names in this module, with its name
    /// there; `pub use` re-exports are followed `depth` times.
    fn resolve(&self, segments: &[ast::Ident], depth: usize) -> Option<(String, String)> {
        match segments {
            [name] if self.declares_type(&name.name) => Some((self.name.clone(), name.name.clone())),
            [name] => {
                let (module, original) = self.imported_item(&name.name)?;
                self.resolve_in(&module, &original, depth)
            }
            [module, name] => self.resolve_in(&self.imported_module(&module.name)?, &name.name, depth),
            _ => None,
        }
    }

    /// [`LibraryModule::resolve`] of the name `name` in the library module `module`.
    fn resolve_in(&self, module: &str, name: &str, depth: usize) -> Option<(String, String)> {
        let source = self.library.source(module)?;
        let other = Self::parse_any(self.library, module, source);
        if other.declares_type(name) {
            return Some((other.name, name.to_string()));
        }
        let depth = depth.checked_sub(1)?;
        let (next, original) = other.imported_item(name).filter(|_| other.reexports(name))?;
        other.resolve_in(&next, &original, depth)
    }

    /// Whether this module declares a struct, enum or `ext` type named `name`.
    fn declares_type(&self, name: &str) -> bool {
        self.ast.items.iter().any(|item| match &item.kind {
            ItemKind::Struct(s) => s.name.name == name,
            ItemKind::Enum(e) => e.name.name == name,
            ItemKind::Ext(ast::ExtItem::Type(t)) => t.name.name == name,
            ItemKind::Ext(ast::ExtItem::Entries { entries, .. }) => {
                entries.iter().any(|e| e.alias.as_ref().unwrap_or(&e.name).name == name)
            }
            _ => false,
        })
    }

    /// The module and original name of the item that a `use` item of this module binds to `name`.
    fn imported_item(&self, name: &str) -> Option<(String, String)> {
        self.uses().find_map(|(_, u)| match &u.tree {
            UseTree::Items(entries) => {
                let entry = entries.iter().find(|e| e.alias.as_ref().unwrap_or(&e.name).name == name)?;
                Some((self.module_path(u), entry.name.name.clone()))
            }
            _ => None,
        })
    }

    /// Whether a `pub use` item of this module binds `name`.
    fn reexports(&self, name: &str) -> bool {
        self.uses().any(|(item, u)| {
            item.is_pub && matches!(&u.tree, UseTree::Items(e) if e.iter().any(|e| e.alias.as_ref().unwrap_or(&e.name).name == name))
        })
    }

    /// The module that a `use` item of this module binds to `name` (`use std.fs` binds `fs`).
    fn imported_module(&self, name: &str) -> Option<String> {
        self.uses().find_map(|(_, u)| match &u.tree {
            UseTree::Module { alias } => {
                let bound = alias.as_ref().or(u.module.last())?;
                (bound.name == name).then(|| self.module_path(u))
            }
            _ => None,
        })
    }

    fn uses(&self) -> impl Iterator<Item = (&ast::Item, &ast::UseItem)> {
        self.ast.items.iter().filter_map(|item| match &item.kind {
            ItemKind::Use(u) => Some((item, u)),
            _ => None,
        })
    }

    /// The dotted name of the module a `use` item names; a relative path (`.fs.path`) starts in this module's
    /// directory.
    fn module_path(&self, u: &ast::UseItem) -> String {
        let path: Vec<&str> = u.module.iter().map(|s| s.name.as_str()).collect();
        let path = path.join(".");
        match self.name.rsplit_once('.') {
            Some((directory, _)) if u.relative => format!("{directory}.{path}"),
            _ => path,
        }
    }
}

/// Whether the members `items` of a trait include a method (a function with a receiver) named `name`.
fn has_method(items: &[ast::Item], name: &str) -> bool {
    items.iter().any(|m| matches!(&m.kind, ItemKind::Fn(f) if f.sig.name.name == name && f.sig.receiver.is_some()))
}

/// `text` without white space, to compare types written differently.
fn without_spaces(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}
