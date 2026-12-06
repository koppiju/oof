//! Completion in `use` and `extend` items: the roots `std` and `src`, the modules and directories after a `.` of a
//! module path (`use std.`, `use .`, `use src.net.`), and the public items of a module after `::` (`use .geo::`,
//! `use .geo::{ Point, `). Module paths are resolved like the resolver resolves them ([`module_target`]), and the
//! directories are listed through the program's [`SourceProvider`], so unsaved files count.

use lsp_types::{CompletionItem, CompletionItemKind};

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::passes::parser::parse_module;
use crate::passes::resolver::{STD_MODULES, module_target};

use super::super::FileView;
use super::super::context::is_name_char;
use super::{Rank, plain_item};

/// What the text of a `use` or `extend` item before the name being written asks for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct UsePath<'s> {
    /// the path starts with `.`
    relative: bool,
    /// the complete components of the module path
    segments: Vec<&'s str>,
    /// after `::`: the items of the module `segments`; otherwise the modules after them
    items: bool,
}

/// The module path being written in the `use` or `extend` item that the line of `start` (the start of the name
/// being written) begins with, if any.
pub(super) fn use_path(source: &str, start: usize) -> Option<UsePath<'_>> {
    let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
    let line = source[line_start..start].trim_start();
    let line = line.strip_prefix("pub").filter(|l| l.starts_with(char::is_whitespace)).unwrap_or(line).trim_start();
    let rest = ["use", "extend"]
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
    (names && (relative || !segments.is_empty() || !items)).then_some(UsePath { relative, segments, items })
}

impl FileView<'_> {
    /// The completions of the module path `path` of a `use` or `extend` item.
    pub(super) fn use_path_items(&self, path: &UsePath) -> Vec<CompletionItem> {
        if path.items {
            self.module_item_names(path)
        } else {
            self.module_names(path)
        }
    }

    /// The modules (and directories) that may follow the components of `path`.
    fn module_names(&self, path: &UsePath) -> Vec<CompletionItem> {
        let module = |name: &str, detail: &str| plain_item(name, CompletionItemKind::MODULE, detail, Rank::Item);
        if !path.relative && path.segments.is_empty() {
            return vec![module("std", "the standard library"), module("src", "the source root")];
        }
        if path.segments.first() == Some(&"std") {
            let prefix = format!("{}.", path.segments.join("."));
            let next = STD_MODULES.iter().filter_map(|m| m.strip_prefix(&prefix)).filter(|m| !m.contains('.'));
            return next.map(|m| module(m, &format!("module {prefix}{m}"))).collect();
        }
        let program = &self.analysis.program;
        let current = program.module(self.module);
        let mut names = path.segments.clone();
        names.push("_");
        let Some((dotted, file)) = module_target(current, &program.source_root(), path.relative, &names) else {
            return Vec::new();
        };
        let (Some(dir), Some(prefix)) = (file.parent(), dotted.strip_suffix("_")) else { return Vec::new() };
        let entries = self.sources.entries(dir).into_iter();
        let others = entries.filter(|(name, is_dir)| *is_dir || dir.join(format!("{name}.oof")) != current.file);
        let item = |(name, is_dir): (String, bool)| match is_dir {
            true => plain_item(&name, CompletionItemKind::FOLDER, "directory", Rank::Item),
            false => module(&name, &format!("module {prefix}{name}")),
        };
        others.map(item).collect()
    }

    /// The public items of the module named by `path`: from the program if it is loaded, otherwise from its file.
    fn module_item_names(&self, path: &UsePath) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let current = program.module(self.module);
        let target = module_target(current, &program.source_root(), path.relative, &path.segments);
        let Some((dotted, file)) = target else { return Vec::new() };
        if let Some(m) = program.module_named(&dotted) {
            return self.module_items(m);
        }
        let Ok(source) = self.sources.read(&file) else { return Vec::new() };
        let (module, _) = parse_module(&source);
        module.items.iter().filter(|i| i.is_pub).filter_map(item_completion).collect()
    }
}

/// The completion of a public item of a module that the program does not load (yet).
fn item_completion(item: &ast::Item) -> Option<CompletionItem> {
    let (name, kind, detail) = match &item.kind {
        ItemKind::Struct(s) => (&s.name, CompletionItemKind::STRUCT, "struct"),
        ItemKind::Enum(e) => (&e.name, CompletionItemKind::ENUM, "enum"),
        ItemKind::Errset(e) => (&e.name, CompletionItemKind::ENUM, "errset"),
        ItemKind::Fn(f) => (&f.sig.name, CompletionItemKind::FUNCTION, "function"),
        ItemKind::Static(s) => (&s.name, CompletionItemKind::VARIABLE, "global variable"),
        ItemKind::Trait(t) => (&t.name, CompletionItemKind::INTERFACE, "trait"),
        _ => return None,
    };
    Some(plain_item(&name.name, kind, detail, Rank::Item))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at_end(src: &str) -> Option<UsePath<'_>> {
        use_path(src, src.len())
    }

    #[test]
    fn module_paths_of_use_items() {
        let path = |relative, segments: &[&'static str], items| Some(UsePath { relative, segments: segments.to_vec(), items });
        assert_eq!(at_end("use "), path(false, &[], false));
        assert_eq!(at_end("use std."), path(false, &["std"], false));
        assert_eq!(at_end("x\n  use ."), path(true, &[], false));
        assert_eq!(at_end("pub use .geo."), path(true, &["geo"], false));
        assert_eq!(at_end("extend src.a.b."), path(false, &["src", "a", "b"], false));
        assert_eq!(at_end("use .geo::"), path(true, &["geo"], true));
        assert_eq!(at_end("use std.io::{ println, "), path(false, &["std", "io"], true));
        // not a module path being written
        assert_eq!(at_end("use std"), None);
        assert_eq!(at_end("x := use."), None);
        assert_eq!(at_end("use .a::b::"), None);
        assert_eq!(at_end("user."), None);
    }
}
