//! Completion of attributes (from the compiler's attribute table, `datastructures::attributes`): after `@` the
//! attributes that apply to the item that follows, after `@!` at the start of a module the inner ones, and inside the
//! parentheses of an attribute its arguments (`@impl(` → `Clone`, `Fmt`). Each item carries what the attribute does;
//! an attribute that needs arguments is inserted as a snippet with the cursor between its parentheses.

use lsp_types::{CompletionItem, CompletionItemKind, Documentation, InsertTextFormat};

use crate::datastructures::attributes::{ATTRIBUTES, AttrSpec, AttrTarget, attribute, attributes_for};
use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::ast::{self, ItemKind};
use crate::passes::resolver::Layer;

use super::super::FileView;
use super::super::context::is_name_char;
use super::{Rank, plain_item};

/// What is completed at an attribute.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum AttrSite<'s> {
    /// the name of an outer attribute, after `@`
    Outer,
    /// the name of an inner attribute, after `@!`
    Inner,
    /// an argument of the attribute `name`, inside its parentheses, after the arguments `written`
    Args { name: &'s str, written: Vec<&'s str> },
}

/// The attribute position at `start` (the start of the name being written), if it is one.
pub(super) fn attribute_site(source: &str, start: usize) -> Option<AttrSite<'_>> {
    let before = &source[..start];
    if before.ends_with("@!") {
        return Some(AttrSite::Inner);
    }
    if before.ends_with('@') {
        return Some(AttrSite::Outer);
    }
    // `@name(` followed by arguments on the same line
    let line = &before[before.rfind('\n').map_or(0, |i| i + 1)..];
    let at = line.rfind('@')?;
    let rest = line[at + 1..].strip_prefix('!').unwrap_or(&line[at + 1..]);
    let (name, args) = rest.split_once('(')?;
    let simple = |s: &str| s.chars().all(|c| is_name_char(c) || c == ',' || c.is_whitespace());
    let written = args.split(',').map(str::trim).filter(|a| !a.is_empty()).collect();
    (!name.is_empty() && name.chars().all(is_name_char) && simple(args)).then_some(AttrSite::Args { name, written })
}

impl FileView<'_> {
    /// The completions at the attribute position `site`, whose name starts at `start`.
    pub(super) fn attribute_items(&self, site: &AttrSite, start: usize) -> Vec<CompletionItem> {
        match site {
            AttrSite::Outer => match self.attributed_target(start) {
                Target::Known(t) => {
                    let mut written = self.written_attributes(start);
                    // a constructor's result is never discarded
                    if t == AttrTarget::Fn && self.before_constructor(start) {
                        written.push("implicit_discardable");
                    }
                    // only foreign functions promise what they do with their pointers and the stack
                    if t == AttrTarget::Fn && !self.in_extern_block(start) {
                        written.extend(["noescape", "stack_size"]);
                    }
                    // tests and generators are functions of a module
                    if t == AttrTarget::Fn && self.in_member_block(start) {
                        written.extend(["test", "implements"]);
                    }
                    // entry hooks belong to SAL ports
                    let module = &self.analysis.program.module(self.module).name;
                    if t == AttrTarget::Fn && Layer::of_module(module) != Some(Layer::Sal) {
                        written.push("entry_hook");
                    }
                    // exports belong to the runtime written in oof
                    if t == AttrTarget::Fn && Layer::of_module(module) != Some(Layer::Rt) {
                        written.push("export");
                    }
                    // a type is either `@copy` or `@linear` (D146)
                    let excluded = |a: &&AttrSpec| {
                        written.contains(&a.name)
                            || a.name == "copy" && written.contains(&"linear")
                            || a.name == "linear" && written.contains(&"copy")
                    };
                    attributes_for(t).filter(|a| !excluded(a)).flat_map(attribute_items).collect()
                }
                Target::FnType => {
                    let written = self.written_attributes(start);
                    // a function type carries capabilities without arguments (no `@halts(input)`)
                    let caps = ATTRIBUTES.iter().filter(|a| Capability::from_name(a.name).is_some());
                    let items = caps.filter(|a| !written.contains(&a.name)).flat_map(attribute_items);
                    items.filter(|item| !item.label.contains('(')).collect()
                }
                Target::None => Vec::new(),
                Target::Unknown => ATTRIBUTES
                    .iter()
                    .filter(|a| a.targets.iter().any(|t| *t != AttrTarget::Module))
                    .flat_map(attribute_items)
                    .collect(),
            },
            AttrSite::Inner if self.at_module_start(start) => {
                attributes_for(AttrTarget::Module).flat_map(attribute_items).collect()
            }
            AttrSite::Inner => Vec::new(),
            AttrSite::Args { name, written } => {
                let Some(spec) = attribute(name) else { return Vec::new() };
                let unusable = self.underivable(start);
                let item = |arg: &&str| plain_item(arg, CompletionItemKind::VALUE, &format!("@{name}({arg})"), Rank::Item);
                let open = spec.args.iter().filter(|a| !written.contains(*a) && !unusable.contains(*a));
                open.map(item).collect()
            }
        }
    }

    /// Whether `start` lies inside an `impl`, trait or `extern` block of the module.
    fn in_member_block(&self, start: usize) -> bool {
        let ast = &self.analysis.program.module(self.module).ast;
        let is_block = |k: &ItemKind| matches!(k, ItemKind::Impl(_) | ItemKind::Trait(_) | ItemKind::Extern(_));
        ast.items.iter().any(|i| is_block(&i.kind) && i.span.lo <= start && start <= i.span.hi)
    }

    /// Whether `start` lies inside an `extern` block of the module.
    fn in_extern_block(&self, start: usize) -> bool {
        let ast = &self.analysis.program.module(self.module).ast;
        ast.items.iter().any(|i| matches!(i.kind, ItemKind::Extern(_)) && i.span.lo <= start && start <= i.span.hi)
    }

    /// The arguments of `@impl` that the struct or enum the attribute at `start` belongs to cannot take: `Clone` if a
    /// field holds a link (D138).
    fn underivable(&self, start: usize) -> Vec<&'static str> {
        let ast = &self.analysis.program.module(self.module).ast;
        let Some(item) = ast.items.iter().find(|i| i.attrs.iter().any(|a| a.span.lo <= start && start <= a.span.hi)) else {
            return Vec::new();
        };
        let fields: Vec<&ast::Type> = match &item.kind {
            ItemKind::Struct(s) => s.fields.iter().map(|f| &f.ty).collect(),
            ItemKind::Enum(e) => e
                .variants
                .iter()
                .flat_map(|v| match &v.kind {
                    ast::VariantKind::Unit { .. } => Vec::new(),
                    ast::VariantKind::Tuple(values) => values.iter().map(|v| &v.ty).collect(),
                    ast::VariantKind::Record(fs) => fs.iter().map(|f| &f.ty).collect(),
                })
                .collect(),
            _ => Vec::new(),
        };
        match fields.into_iter().any(holds_link) {
            true => vec!["Clone"],
            false => Vec::new(),
        }
    }

    /// The names of the other attributes written before the item the attribute at `start` belongs to (on the item's
    /// lines up to its keyword).
    fn written_attributes(&self, start: usize) -> Vec<&'static str> {
        let source = &self.analysis.program.module(self.module).source;
        let mut line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
        // and the attribute lines above
        while line_start > 0 {
            let prev = source[..line_start - 1].rfind('\n').map_or(0, |i| i + 1);
            if !source[prev..line_start].trim_start().starts_with('@') {
                break;
            }
            line_start = prev;
        }
        let after = skip_attributes(&source[start..]);
        let around = &source[line_start..source.len() - after.len()];
        ATTRIBUTES.iter().map(|a| a.name).filter(|n| around.contains(&format!("@{n}"))).collect()
    }

    /// Whether the item after the attribute at `start` is a constructor `Self init(..)`.
    fn before_constructor(&self, start: usize) -> bool {
        let source = &self.analysis.program.module(self.module).source;
        let after = skip_attributes(&source[start..]);
        let line = after.lines().next().unwrap_or("");
        let head = line.split('(').next().unwrap_or("");
        head.split_whitespace().last() == Some("init")
    }

    /// Whether `start` lies before the first item of the module (where inner attributes are written).
    fn at_module_start(&self, start: usize) -> bool {
        self.analysis.program.module(self.module).ast.items.iter().all(|item| item.span.lo >= start)
    }

    /// What the attribute being written at `start` applies to: the item after it, or the function type after it.
    fn attributed_target(&self, start: usize) -> Target {
        let source = &self.analysis.program.module(self.module).source;
        let in_member = self.in_member_list(start);
        let after = skip_attributes(&source[start..]);
        let after = after.strip_prefix("pub").filter(|r| r.starts_with(char::is_whitespace)).unwrap_or(after).trim_start();
        let word: String = after.chars().take_while(|c| is_name_char(*c)).collect();
        let next_word = after[word.len()..].trim_start();
        match word.as_str() {
            "struct" => Target::Known(AttrTarget::Struct),
            "enum" => Target::Known(AttrTarget::Enum),
            "copy" | "linear" if next_word.starts_with("enum") => Target::Known(AttrTarget::Enum),
            "copy" | "linear" => Target::Known(AttrTarget::Struct),
            "impl" => Target::Known(AttrTarget::Impl),
            "use" | "ext" | "trait" | "extern" => Target::None,
            // capabilities right before `fn` qualify the function type (the parser's `at_fn_caps`)
            "fn" => Target::FnType,
            "unsafe" if next_word.starts_with("fn") => Target::FnType,
            _ if in_member => Target::Known(AttrTarget::Fn),
            "" => Target::Unknown,
            "mut" | "sync" => Target::Known(AttrTarget::Global),
            _ => {
                // a function `T name(..)` or a global `T name = ..`: whichever comes first on the line
                let line = after.lines().next().unwrap_or("");
                match (line.find('('), line.find('=')) {
                    (Some(p), Some(e)) if e < p => Target::Known(AttrTarget::Global),
                    (None, Some(_)) => Target::Known(AttrTarget::Global),
                    (Some(_), _) => Target::Known(AttrTarget::Fn),
                    (None, None) => Target::Unknown,
                }
            }
        }
    }

    /// Whether `offset` lies in the member list of an `impl`, a trait or an `extern` block.
    fn in_member_list(&self, offset: usize) -> bool {
        let ast = &self.analysis.program.module(self.module).ast;
        ast.items.iter().any(|item| {
            matches!(item.kind, ItemKind::Impl(_) | ItemKind::Trait(_) | ItemKind::Extern(_))
                && item.span.lo < offset
                && offset < item.span.hi
                && !item.attrs.iter().any(|a: &ast::Attribute| a.span.lo <= offset && offset <= a.span.hi)
        })
    }
}

/// What an attribute position applies to.
enum Target {
    Known(AttrTarget),
    /// a function type, which takes capabilities as qualifiers (`@nowait fn u0 (u8)`, D170)
    FnType,
    /// an item that takes no attributes
    None,
    /// not known yet (nothing written after the attribute)
    Unknown,
}

/// Whether a field of the written type `ty` holds a link inline (itself, or in an optional or array).
fn holds_link(ty: &ast::Type) -> bool {
    match &ty.kind {
        ast::TypeKind::Link { .. } | ast::TypeKind::Slice { .. } => true,
        ast::TypeKind::Optional(t) | ast::TypeKind::Array { elem: t, .. } => holds_link(t),
        _ => false,
    }
}

/// `text` (starting at the name of the attribute being written) after that name, its arguments and the attributes
/// that follow it.
fn skip_attributes(text: &str) -> &str {
    let mut rest = text.trim_start_matches(is_name_char);
    loop {
        rest = rest.trim_start();
        if rest.starts_with('(') {
            rest = rest.find(')').map_or("", |i| &rest[i + 1..]);
            continue;
        }
        match rest.strip_prefix('@') {
            Some(r) => rest = r.trim_start_matches('!').trim_start_matches(is_name_char),
            None => return rest,
        }
    }
}

/// The completion items of the attribute `spec`: its name, with its arguments as a snippet if it needs them, and
/// each argument form if they are optional (`static`, `static(bounds)`).
fn attribute_items(spec: &AttrSpec) -> Vec<CompletionItem> {
    let documented = |mut item: CompletionItem| {
        item.documentation = Some(Documentation::String(format!("{} (on {})", spec.doc, spec.targets_text())));
        item
    };
    let kind = CompletionItemKind::PROPERTY;
    let mut items = Vec::new();
    if spec.args.is_empty() || spec.optional_args {
        items.push(documented(plain_item(spec.name, kind, &format!("@{}", spec.name), Rank::Item)));
    }
    if spec.optional_args {
        for arg in spec.args {
            let label = format!("{}({arg})", spec.name);
            items.push(documented(plain_item(&label, kind, &format!("@{label}"), Rank::Item)));
        }
    } else if !spec.args.is_empty() {
        let mut item = plain_item(spec.name, kind, &format!("@{}({})", spec.name, spec.args.join(", ")), Rank::Item);
        item.insert_text = Some(format!("{}($1)", spec.name));
        item.insert_text_format = Some(InsertTextFormat::SNIPPET);
        items.push(documented(item));
    }
    items
}

#[cfg(test)]
mod tests {
    use super::{AttrSite, attribute_site};

    #[test]
    fn attribute_positions() {
        fn site(src: &str) -> Option<AttrSite<'_>> {
            attribute_site(src, src.len())
        }
        assert_eq!(site("@"), Some(AttrSite::Outer));
        assert_eq!(site("x\n@!"), Some(AttrSite::Inner));
        assert_eq!(site("@impl("), Some(AttrSite::Args { name: "impl", written: vec![] }));
        assert_eq!(site("@impl(Clone, "), Some(AttrSite::Args { name: "impl", written: vec!["Clone"] }));
        assert_eq!(site("f(x, "), None);
        assert_eq!(site("a.b"), None);
    }
}
