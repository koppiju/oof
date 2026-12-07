//! Completion in `use` and `ext` items: the roots (`std`, `src`, `dep`, ...) and the dependencies after `dep.`, the modules and directories after a `.` of a
//! module path (`use std.`, `use .`, `use src.net.`), and the public items of a module after `::` (`use .geo::`,
//! `use .geo::{ Point, `). Module paths are resolved like the resolver resolves them ([`module_target`]), and the
//! directories are listed through the program's [`SourceProvider`], so unsaved files count.
//!
//! The separators are corrected on the way (0.0.7): after `use .geo.` the public items of `geo` are offered too, as
//! `::Point`, and accepting one replaces the `.` by `::`; after `use std::` the submodules of `std` are offered as
//! `.io`, and accepting one replaces the `::` by `.`.

use std::collections::HashSet;

use lsp_types::{CompletionItem, CompletionItemKind, TextEdit};

use crate::datastructures::dependencies::{DEPENDENCY_ROOT, LIBRARY_ROOT, package_of};
use crate::datastructures::ir::ast::{self, ItemKind, UseTree};
use crate::datastructures::span::Span;
use crate::passes::parser::parse_module;
use crate::passes::resolver::{Layer, Library, library_module, module_target};

use super::super::FileView;
use super::super::context::is_name_char;
use super::{Rank, bound_as, plain_item};

/// What the text of a `use` or `ext` item before the name being written asks for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct UsePath<'s> {
    /// the path starts with `.`
    relative: bool,
    /// the complete components of the module path
    segments: Vec<&'s str>,
    /// after `::`: the items of the module `segments`; otherwise the modules after them
    items: bool,
    /// the trailing separator (`.`, or `::` directly before the name), as a span of the source
    separator: Option<Span>,
}

/// The module path being written in the `use` or `ext` item that the line of `start` (the start of the name
/// being written) begins with, if any.
pub(super) fn use_path(source: &str, start: usize) -> Option<UsePath<'_>> {
    let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
    let line = source[line_start..start].trim_start();
    let line = line.strip_prefix("pub").filter(|l| l.starts_with(char::is_whitespace)).unwrap_or(line).trim_start();
    let rest = ["use", "ext"]
        .iter()
        .find_map(|k| line.strip_prefix(k).filter(|r| r.starts_with(char::is_whitespace)))?
        .trim_start();
    let (path, items) = match rest.split_once("::") {
        // `use a.b::name`, `use a.b::{ x, name`
        Some((path, after)) if after.is_empty() || after.trim_start().starts_with('{') && !after.contains("::") => {
            (path.trim_end(), true)
        }
        Some(_) => return None,
        None => (rest.strip_suffix('.').unwrap_or(rest), false),
    };
    if !items && !rest.is_empty() && !rest.ends_with('.') {
        return None;
    }
    let relative = rest.starts_with('.');
    let body = path.strip_prefix('.').unwrap_or(path);
    let segments: Vec<&str> = if body.is_empty() { Vec::new() } else { body.split('.').collect() };
    let names = segments.iter().all(|s| !s.is_empty() && s.chars().all(is_name_char));
    let separator = match items {
        true if rest.ends_with("::") => Some(Span::new(start - 2, start)),
        false if rest.ends_with('.') && !segments.is_empty() => Some(Span::new(start - 1, start)),
        _ => None,
    };
    (names && (relative || !segments.is_empty() || !items)).then_some(UsePath { relative, segments, items, separator })
}

impl FileView<'_> {
    /// The completions of the module path `path` of a `use` or `ext` item.
    pub(super) fn use_path_items(&self, path: &UsePath) -> Vec<CompletionItem> {
        let mut items = if path.items { self.module_item_names(path) } else { self.module_names(path) };
        if let Some(separator) = path.separator {
            let (other, right) = match path.items {
                true => (self.module_names(path), "."),
                false => (self.module_item_names(path), "::"),
            };
            items.extend(self.with_separator(other, separator, right));
        }
        items
    }

    /// The `items` offered after the wrong separator at `separator`: labelled with the right one (`::Point`,
    /// `.io`), which accepting an item writes in place of the wrong one.
    pub(super) fn with_separator(&self, items: Vec<CompletionItem>, separator: Span, right: &str) -> Vec<CompletionItem> {
        let Some(range) = self.range(separator) else { return Vec::new() };
        let edit = TextEdit { range, new_text: right.to_string() };
        let corrected = |item: CompletionItem| CompletionItem {
            label: format!("{right}{}", item.label),
            filter_text: Some(item.label.clone()),
            insert_text: Some(item.label.clone()),
            additional_text_edits: Some(vec![edit.clone()]),
            ..item
        };
        // directories are no modules: only these can follow a `.`
        items.into_iter().filter(|i| i.kind != Some(CompletionItemKind::FOLDER)).map(corrected).collect()
    }

    /// The modules (and directories) that may follow the components of `path`.
    fn module_names(&self, path: &UsePath) -> Vec<CompletionItem> {
        if path.items && path.segments.is_empty() {
            return Vec::new();
        }
        let module = |name: &str, detail: &str| plain_item(name, CompletionItemKind::MODULE, detail, Rank::Item);
        let program = &self.analysis.program;
        if !path.relative && path.segments.is_empty() {
            let layers = Layer::ALL.into_iter().map(|l| module(l.root(), l.description()));
            let roots = [module("src", "the source root"), module(DEPENDENCY_ROOT, "the dependencies")];
            return layers.chain(roots).collect();
        }
        if !path.relative && Layer::of_module(path.segments[0]).is_some() {
            return library_entries(&path.segments.join("."));
        }
        if !path.relative && path.segments == [DEPENDENCY_ROOT] {
            let deps = &program.dependencies;
            let declared = deps.declared_by(package_of(&program.module(self.module).name));
            return declared.into_iter().map(|name| module(name, &format!("the dependency {name}"))).collect();
        }
        let current = program.module(self.module);
        let mut names = path.segments.clone();
        names.push("_");
        let Some((dotted, file)) = module_target(current, &program.source_root(), &program.dependencies, path.relative, &names) else {
            return Vec::new();
        };
        let (Some(dir), Some(prefix)) = (file.parent(), dotted.strip_suffix("_")) else { return Vec::new() };
        let entries = self.sources.entries(dir).into_iter();
        // a library's root module `src/lib.oof` is named by the path of the package itself (`dep.tui`)
        let package_dir = !path.relative && path.segments.len() == 2 && path.segments[0] == DEPENDENCY_ROOT;
        let others = entries
            .filter(|(name, is_dir)| *is_dir || dir.join(format!("{name}.oof")) != current.file)
            .filter(|(name, is_dir)| *is_dir || !(package_dir && name == LIBRARY_ROOT));
        let item = |(name, is_dir): (String, bool)| match is_dir {
            true => plain_item(&name, CompletionItemKind::FOLDER, "directory", Rank::Item),
            false => module(&name, &format!("module {prefix}{name}")),
        };
        merge_module_directories(others.map(item).collect())
    }

    /// The public items of the module named by `path`: from the program if it is loaded, otherwise from its file.
    fn module_item_names(&self, path: &UsePath) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let current = program.module(self.module);
        let target = module_target(current, &program.source_root(), &program.dependencies, path.relative, &path.segments);
        let Some((dotted, file)) = target else { return Vec::new() };
        if let Some(m) = program.module_named(&dotted) {
            return self.module_items(m);
        }
        if let Some((source, intrinsics)) = library_module(&dotted) {
            let function = |name: &&str| plain_item(name, CompletionItemKind::FUNCTION, "function", Rank::Item);
            return intrinsics.iter().map(function).chain(public_items(source)).collect();
        }
        let Ok(source) = self.sources.read(&file) else { return Vec::new() };
        public_items(&source)
    }
}

/// The completions of the public items declared in `source`, and of the items it re-exports with `pub use`.
fn public_items(source: &str) -> Vec<CompletionItem> {
    let (module, _) = parse_module(source);
    let items = |item: &ast::Item| match &item.kind {
        ItemKind::Use(u) => re_exported_items(u),
        _ => item_completion(item).into_iter().collect(),
    };
    module.items.iter().filter(|i| i.is_pub).flat_map(items).collect()
}

/// The completions of the public items declared in `source` (without its re-exports, so that modules
/// re-exporting each other's items are never read in a cycle).
fn declared_items(source: &str) -> Vec<CompletionItem> {
    let (module, _) = parse_module(source);
    module.items.iter().filter(|i| i.is_pub).filter_map(item_completion).collect()
}

/// The completions of the entries of the `pub use` item `u` (`pub use sal.fs::{ File, FileKind as Kind }`), each
/// under the name it is bound to. Their kind and detail are taken from the declaration if `u` names a library
/// module that declares the item itself; otherwise (a module of the program, whose file is not read here, or an
/// item re-exported twice) they are generic.
fn re_exported_items(u: &ast::UseItem) -> Vec<CompletionItem> {
    let UseTree::Items(entries) = &u.tree else { return Vec::new() };
    let dotted = u.module.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(".");
    let declared = match library_module(&dotted).filter(|_| !u.relative) {
        Some((source, _)) => declared_items(source),
        None => Vec::new(),
    };
    let from = format!("from {}{dotted}", if u.relative { "." } else { "" });
    let item = |entry: &ast::UseEntry| {
        let original = declared.iter().find(|i| i.label == entry.name.name).cloned();
        let original = original
            .unwrap_or_else(|| plain_item(&entry.name.name, CompletionItemKind::REFERENCE, &from, Rank::Item));
        bound_as(original, &entry.alias.as_ref().unwrap_or(&entry.name).name)
    };
    entries.iter().map(item).collect()
}

/// The completion of a public item of a module that the program does not load (yet).
fn item_completion(item: &ast::Item) -> Option<CompletionItem> {
    let (name, kind, detail) = match &item.kind {
        ItemKind::Struct(s) => (&s.name, CompletionItemKind::STRUCT, "struct"),
        ItemKind::Enum(e) => (&e.name, CompletionItemKind::ENUM, "enum"),
        ItemKind::Fn(f) => (&f.sig.name, CompletionItemKind::FUNCTION, "function"),
        ItemKind::Static(s) => (&s.name, CompletionItemKind::VARIABLE, "global variable"),
        ItemKind::Trait(t) => (&t.name, CompletionItemKind::INTERFACE, "trait"),
        _ => return None,
    };
    Some(plain_item(&name.name, kind, detail, Rank::Item))
}

/// The library modules and directories directly below the dotted path `dir` (`std`, `std.collections`).
fn library_entries(dir: &str) -> Vec<CompletionItem> {
    let prefix = format!("{dir}.");
    let mut out: Vec<CompletionItem> = Vec::new();
    for rest in Library::embedded().module_names().filter_map(|m| m.strip_prefix(&prefix)) {
        let item = match rest.split_once('.') {
            Some((sub, _)) => plain_item(sub, CompletionItemKind::FOLDER, "directory", Rank::Item),
            None => plain_item(rest, CompletionItemKind::MODULE, &format!("module {prefix}{rest}"), Rank::Item),
        };
        if !out.iter().any(|o| o.label == item.label && o.kind == item.kind) {
            out.push(item);
        }
    }
    merge_module_directories(out)
}

/// `entries` with each module that has a directory of the same name (`std.fs` and `std/fs`, which holds
/// `std.fs.path`) offered once, as the module: accepting it allows both `use std.fs` and `use std.fs.path`.
fn merge_module_directories(entries: Vec<CompletionItem>) -> Vec<CompletionItem> {
    let named = |kind: CompletionItemKind| -> HashSet<String> {
        entries.iter().filter(|i| i.kind == Some(kind)).map(|i| i.label.clone()).collect()
    };
    let (modules, directories) = (named(CompletionItemKind::MODULE), named(CompletionItemKind::FOLDER));
    let merged = |mut item: CompletionItem| {
        if item.kind == Some(CompletionItemKind::MODULE) && directories.contains(&item.label) {
            item.detail = item.detail.map(|d| format!("{d}, and its directory of submodules"));
        }
        item
    };
    let shadowed = |i: &CompletionItem| i.kind == Some(CompletionItemKind::FOLDER) && modules.contains(&i.label);
    entries.into_iter().filter(|i| !shadowed(i)).map(merged).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The path being written at the end of `src`, without its separator.
    fn at_end(src: &str) -> Option<(bool, Vec<&str>, bool)> {
        use_path(src, src.len()).map(|p| (p.relative, p.segments, p.items))
    }

    #[test]
    fn module_paths_of_use_items() {
        let path = |relative, segments: &[&'static str], items| Some((relative, segments.to_vec(), items));
        assert_eq!(at_end("use "), path(false, &[], false));
        assert_eq!(at_end("use std."), path(false, &["std"], false));
        assert_eq!(at_end("x\n  use ."), path(true, &[], false));
        assert_eq!(at_end("pub use .geo."), path(true, &["geo"], false));
        assert_eq!(at_end("ext src.a.b."), path(false, &["src", "a", "b"], false));
        assert_eq!(at_end("use .geo::"), path(true, &["geo"], true));
        assert_eq!(at_end("use std.io::{ println, "), path(false, &["std", "io"], true));
        // not a module path being written
        assert_eq!(at_end("use std"), None);
        assert_eq!(at_end("x := use."), None);
        assert_eq!(at_end("use .a::b::"), None);
        assert_eq!(at_end("user."), None);
        // the trailing separator
        fn separator(src: &str) -> Option<&str> {
            use_path(src, src.len()).and_then(|p| p.separator).map(|s| &src[s.lo..s.hi])
        }
        assert_eq!(separator("use std.io."), Some("."));
        assert_eq!(separator("use std::"), Some("::"));
        assert_eq!(separator("use std.io::{ x, "), None);
        assert_eq!(separator("use ."), None);
    }

    #[test]
    fn a_module_and_its_directory_are_offered_once() {
        let module = |name: &str| {
            plain_item(name, CompletionItemKind::MODULE, &format!("module std.{name}"), Rank::Item)
        };
        let folder = |name: &str| plain_item(name, CompletionItemKind::FOLDER, "directory", Rank::Item);
        let merged = merge_module_directories(vec![module("fs"), folder("fs"), folder("tools"), module("io")]);
        let shown: Vec<(&str, Option<CompletionItemKind>)> =
            merged.iter().map(|i| (i.label.as_str(), i.kind)).collect();
        let (module_kind, folder_kind) = (Some(CompletionItemKind::MODULE), Some(CompletionItemKind::FOLDER));
        assert_eq!(shown, [("fs", module_kind), ("tools", folder_kind), ("io", module_kind)]);
        assert_eq!(merged[0].detail.as_deref(), Some("module std.fs, and its directory of submodules"));
    }
}
