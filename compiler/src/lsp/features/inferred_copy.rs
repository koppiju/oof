//! The copy types the compiler infers: a struct or enum without an attribute whose fields can all be copied is a copy type.
//! A code lens above it (`inferred: @copy`), or an inlay hint before it, says so, as for the inferred attributes of functions
//! ([`super::inferred_attributes`], with the same setting); a click on the lens writes `@copy`, which makes sure that the type
//! stays one. A generic type that is only copied for some type arguments has none, since `@copy` would limit it to those; its
//! declaration on hover names the type parameters. Hover on a public type warns that other modules may rely on the copies.

use std::collections::HashMap;

use lsp_types::{CodeLens, Command, InlayHint, InlayHintLabel, InlayHintTooltip, Position, Range, TextEdit, Url, WorkspaceEdit};
use serde_json::json;

use super::{FileView, INSERT_ATTRIBUTES};
use crate::datastructures::ir::ast::{Item, ItemKind, TypeAttrs};
use crate::datastructures::span::Span;
use crate::datastructures::types::copying::Copying;
use crate::datastructures::types::def::DefId;
use crate::lsp::requests::to_value;

const COPY: &str = "@copy";

/// The text over the lens (plain text, since editors do not format it there).
const TOOLTIP: &str = "The values of this type are copied where they are passed on, since all its fields can be copied and it has \
                       no destructor.\n\nClick to write @copy above the type. The compiler then makes sure that it stays a copy \
                       type: adding a field that cannot be copied is an error here. Write @affine instead if its values must be \
                       moved.";

/// A type of a file that is inferred to be a copy type.
struct InferredCopy<'a> {
    name: &'a str,
    /// where its declaration starts, attributes included
    start: usize,
    at: Position,
}

impl FileView<'_> {
    /// The code lenses of the inferred copy types of this file, the document `uri`.
    pub(super) fn inferred_copy_lenses(&self, uri: &Url) -> Vec<CodeLens> {
        let types = self.inferred_copy_types();
        let lens = |t: &InferredCopy| {
            // on a line with other types, also the struct that this type is declared in
            let alone = self.line_start(t).trim().is_empty() && types.iter().filter(|o| o.at.line == t.at.line).count() == 1;
            let title = match alone {
                true => format!("inferred: {COPY}"),
                false => format!("inferred for {}: {COPY}", t.name),
            };
            CodeLens {
                range: Range::new(t.at, t.at),
                command: Some(Command {
                    title,
                    command: INSERT_ATTRIBUTES.to_string(),
                    arguments: Some(vec![to_value(self.copy_insertion(uri, t))]),
                }),
                data: Some(json!({ "tooltip": TOOLTIP })),
            }
        };
        types.iter().map(lens).collect()
    }

    /// The inlay hints `@copy` before the inferred copy types of this file that lie in `range`.
    pub(super) fn inferred_copy_hints(&self, range: Range) -> Vec<InlayHint> {
        let types = self.inferred_copy_types().into_iter().filter(|t| range.start <= t.at && t.at <= range.end);
        let hint = |t: InferredCopy| InlayHint {
            position: t.at,
            label: InlayHintLabel::String(COPY.to_string()),
            kind: None,
            text_edits: None,
            tooltip: Some(InlayHintTooltip::String(TOOLTIP.to_string())),
            padding_left: None,
            padding_right: Some(true),
            data: None,
        };
        types.map(hint).collect()
    }

    /// What hover says about the public type `def` if it is an inferred copy type, for some type arguments at least.
    pub(super) fn inferred_copy_text(&self, def: DefId) -> Option<&'static str> {
        let is_pub = self.analysis.program.def(def).is_pub;
        let inferred = is_pub && matches!(self.copying(def)?, Copying::Where(_)) && !self.declares_copy(def);
        inferred.then_some(
            "Other modules can rely on its values being copied. `@copy` makes sure that this stays so when a field is added; \
             `@affine` makes its values move.",
        )
    }

    fn copying(&self, def: DefId) -> Option<&Copying> {
        let typed = self.analysis.typed.as_ref()?;
        let of_struct = typed.structs.get(&def).map(|s| &s.copying);
        of_struct.or_else(|| typed.enums.get(&def).map(|e| &e.copying))
    }

    /// Whether the struct or enum `def` is declared `@copy`.
    fn declares_copy(&self, def: DefId) -> bool {
        let program = &self.analysis.program;
        let module = program.def(def).module;
        let mut items = program.module(module).ast.items.iter();
        let item = items.find(|i| program.node_defs.get(&(module, i.id)) == Some(&def));
        item.and_then(type_attrs).is_some_and(|(_, attrs)| attrs.copy.is_some())
    }

    fn inferred_copy_types(&self) -> Vec<InferredCopy<'_>> {
        let program = &self.analysis.program;
        let types = program.module(self.module).ast.items.iter().filter_map(|item| {
            let (name, attrs) = type_attrs(item)?;
            let def = program.node_defs.get(&(self.module, item.id))?;
            // `@linear(R)` excludes `@copy`
            let linear = item.attrs.iter().any(|a| a.name.name == "linear");
            if attrs.copy.is_some() || linear || self.copying(*def) != Some(&Copying::ALWAYS) {
                return None;
            }
            let start = item.attrs.iter().map(|a| a.span.lo).chain([item.span.lo]).min()?;
            Some(InferredCopy { name, start, at: self.range(Span::new(start, start))?.start })
        });
        types.collect()
    }

    /// The text before the type on its line.
    fn line_start(&self, t: &InferredCopy) -> &str {
        let before = &self.analysis.program.module(self.module).source[..t.start];
        &before[before.rfind('\n').map_or(0, |i| i + 1)..]
    }

    /// The edit of the document `uri` that writes `@copy` on a line of its own above the type, with its indentation.
    fn copy_insertion(&self, uri: &Url, t: &InferredCopy) -> WorkspaceEdit {
        let indentation: String = self.line_start(t).chars().take_while(|c| c.is_whitespace()).collect();
        let edit = TextEdit { range: Range::new(t.at, t.at), new_text: format!("{COPY}\n{indentation}") };
        WorkspaceEdit { changes: Some(HashMap::from([(uri.clone(), vec![edit])])), ..WorkspaceEdit::default() }
    }
}

/// The name of the struct or enum `item` and its attributes.
fn type_attrs(item: &Item) -> Option<(&str, TypeAttrs)> {
    match &item.kind {
        ItemKind::Struct(s) => Some((&s.name.name, s.kind)),
        ItemKind::Enum(e) => Some((&e.name.name, e.kind)),
        _ => None,
    }
}
