//! Hover: the declaration of the symbol at the position (with the input space of a parameterized test, the inferred
//! attributes of a function and its tests, `@test(sut = ..)`), or what the keyword, attribute or sigil there means ([`syntax`], from the table
//! in [`keywords`]), with the runtime operations that remain there and what an error exit there gives up. On the
//! trait of an `@impl(Trait)` whose generator ran, the code it generated (the expansion view, D239).

mod keywords;
mod literals;
mod syntax;

pub use literals::literal_hover;
pub use syntax::{syntax_at, word_hovers};

use lsp_types::{Hover, HoverContents, MarkupContent, MarkupKind, Position};

use crate::datastructures::builtins::Builtin;
use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind};
use crate::datastructures::types::def::DefId;
use crate::testing::space::Space;
use crate::testing::sut;
use crate::utils::diag::Diag;
use crate::utils::formatter::{Config, break_declaration};

use super::FileView;

impl FileView<'_> {
    /// The declaration of the symbol named at `position` (the type, signature or inferred type and the doc comment)
    /// or what the keyword, attribute or sigil there means, the runtime operations that remain at the position and
    /// what an error exit there gives up, and the implicit constructor call of a converted value there. `has_links`: a
    /// section of the reference is a link (`keywords::section_link`).
    pub fn hover(&self, position: Position, has_links: bool) -> Option<Hover> {
        let offset = self.offset(position)?;
        let symbol = self.table().at(self.module, offset).filter(|(_, name)| !self.operator_after(*name, offset));
        let residual: Vec<(String, Span)> = self
            .analysis
            .runtime_notes()
            .map(|(d, _)| d)
            .filter(|d| self.covers(d, offset) && !d.undecided)
            .filter_map(|d| Some((residual_text(d)?, d.span)))
            .collect();
        let name = self.name_at(offset, symbol, has_links);
        let syntax = self.syntax_at(offset, name.as_ref().map(|(_, span)| *span), has_links);
        // nothing else explains a literal
        let literal = if name.is_none() && syntax.is_none() { self.literal_at(offset, has_links) } else { None };
        let mut parts: Vec<(String, Span)> = syntax.into_iter().chain(name).chain(residual).collect();
        parts.extend(self.error_release_at(offset));
        parts.extend(self.implicit_call_at(offset));
        parts.extend(self.expansion_at(offset));
        parts.extend(literal);
        let span = parts.first()?.1;
        let sections: Vec<String> = parts.into_iter().map(|(text, _)| text).collect();
        let contents = MarkupContent { kind: MarkupKind::Markdown, value: sections.join("\n\n---\n\n") };
        Some(Hover { contents: HoverContents::Markup(contents), range: self.range(span) })
    }

    /// The hover text of the name at `offset`, with its span: something the compiler provides, the `symbol` there, an
    /// element of a tuple or a type parameter.
    fn name_at(&self, offset: usize, symbol: Option<(SymbolId, Span)>, has_links: bool) -> Option<(String, Span)> {
        if let Some((builtin, span)) = self.table().builtin_at(self.module, offset) {
            return Some((builtin_text(builtin, has_links), span));
        }
        if let Some((id, span)) = symbol {
            return Some((self.symbol_text(id, span), span));
        }
        self.tuple_element_at(offset).or_else(|| self.type_parameter_text(offset))
    }

    /// The hover text of the type parameter named at `offset`, as declared, with the span of the name.
    fn type_parameter_text(&self, offset: usize) -> Option<(String, Span)> {
        let parameter = self.type_parameter_at(offset)?;
        let source = &self.analysis.program.module(self.module).source;
        let kind = if parameter.is_const { "const parameter" } else { "type parameter" };
        let owner = parameter.owner.map(|name| format!(" of `{name}`")).unwrap_or_default();
        let declaration = source.get(parameter.declaration.lo..parameter.declaration.hi)?;
        Some((format!("```oof\n{declaration}\n```\n\n*{kind}*{owner}"), parameter.used))
    }

    /// The code a generator produced for the `@impl(Trait)` whose trait is at `offset`, with the trait's span.
    fn expansion_at(&self, offset: usize) -> Option<(String, Span)> {
        let program = &self.analysis.program;
        let e = program.expansions.list.iter().find(|e| {
            !e.missing && e.module == self.module && e.request.lo <= offset && offset <= e.request.hi
        })?;
        let code = &program.module(e.module).source[e.region.lo..e.region.hi];
        let text = format!(
            "**Generated** by `{}` for `@impl({})` on `{}`:\n\n```oof\n{}\n```",
            e.generator,
            e.trait_name,
            e.type_name,
            code.trim()
        );
        Some((text, e.request))
    }

    /// Whether `offset` is at the end of the `name` (where the symbol table still finds it) and at the start of an
    /// operator with an explanation of its own: `?.` in `b?.m`, `?!` in `o?!`. The position is then on the operator.
    fn operator_after(&self, name: Span, offset: usize) -> bool {
        let source = &self.analysis.program.module(self.module).source;
        name.hi == offset && syntax::syntax_at(source, offset).is_some_and(|(_, span)| span.lo == offset)
    }

    /// The explanation of the keyword, attribute or sigil at `offset` (see [`syntax::syntax_at`]), with its span;
    /// none on a name (`name`: the span of the symbol named at `offset`), except on the keyword `impl`, where the
    /// symbol of the impl block is located.
    fn syntax_at(&self, offset: usize, name: Option<Span>, has_links: bool) -> Option<(String, Span)> {
        let source = &self.analysis.program.module(self.module).source;
        let (doc, span) = syntax::syntax_at(source, offset)?;
        let on_name = name.is_some_and(|name| name != span || !doc.is_keyword());
        (!on_name).then(|| (doc.markdown(has_links), span))
    }

    /// The hover text of the tuple element whose index (`0` in `t.0`, D153) is at `offset`, with the span of the
    /// index: tuple elements have no declarations, so they are found in the typed body.
    fn tuple_element_at(&self, offset: usize) -> Option<(String, Span)> {
        let body = self.body_at(offset)?;
        let source = &self.analysis.program.module(self.module).source;
        body.body.written_exprs().find_map(|(_, e)| {
            let ExprKind::Field { base, field: None, index } = e.kind else { return None };
            let digits = source.get(..e.span.hi)?.len() - source[..e.span.hi].trim_end_matches(|c: char| c.is_ascii_digit()).len();
            let span = Span::new(e.span.hi - digits, e.span.hi);
            if digits == 0 || offset < span.lo || offset > span.hi {
                return None;
            }
            let tuple = self.ty_text(body.body.expr(base).ty);
            Some((format!("```oof\n{} {index}\n```\n\n*element* of `{tuple}`", self.ty_text(e.ty)), span))
        })
    }

    /// The hover text of the symbol `id` named at `name`: its declaration as code, what it is and where it is
    /// declared, its doc comment. An associated constant is shown for the type it is named through there.
    fn symbol_text(&self, id: SymbolId, name: Span) -> String {
        let symbol = self.table().symbol(id);
        let mut text = match (symbol.kind, self.table().entity(id)) {
            (SymbolKind::AssocConst, Entity::Def(def)) => {
                let view = self.constant_use_view(id, def, name).unwrap_or_else(|| self.constant_view(id, def, None));
                format!("```oof\n{}\n```\n\n{}", view.declaration, view.kind_text())
            }
            _ => {
                let declaration = break_declaration(&self.signature(id), &Config::default());
                let mut text = format!("```oof\n{declaration}\n```\n\n*{}*", kind_name(symbol.kind));
                if let Some(parent) = symbol.parent {
                    text.push_str(&format!(" in `{}`", self.qualified_name(parent)));
                }
                text
            }
        };
        if let (Entity::Def(def), Some(typed)) = (self.table().entity(id), &self.analysis.typed)
            && let Some(space) = Space::of(&self.analysis.program, typed, def)
        {
            text.push_str(&format!("\n\n*test inputs*: {}", space.summary()));
        }
        if let Entity::Def(def) = self.table().entity(id)
            && let Some(inherited) = self.inherited_impls_text(def)
        {
            text.push_str(&format!("\n\n{inherited}"));
        }
        if let Entity::Def(def) = self.table().entity(id)
            && let Some(attributes) = self.inferred_attributes_text(def)
        {
            text.push_str(&format!("\n\n{attributes}"));
        }
        if let (Entity::Def(def), Some(typed)) = (self.table().entity(id), &self.analysis.typed)
            && matches!(symbol.kind, SymbolKind::Function | SymbolKind::Method | SymbolKind::AssocFn)
            && let tests = sut::tests_of(&self.analysis.program, typed, def)
            && !tests.is_empty()
        {
            let names: Vec<String> = tests.iter().map(|t| format!("`{}`", self.analysis.program.def(*t).name)).collect();
            text.push_str(&format!("\n\n*tests*: {} ({})", tests.len(), names.join(", ")));
        }
        if let Some(docs) = self.docs(id) {
            text.push_str("\n\n");
            text.push_str(&docs);
        }
        text
    }

    /// ``*implements* `Fmt`, `Eq` (from the `@impl` of `Token`)``: the traits that the type `def`, declared inside a
    /// struct, implements because of the `@impl(..)` of a struct around it.
    fn inherited_impls_text(&self, def: DefId) -> Option<String> {
        let program = &self.analysis.program;
        let inherited = self.analysis.typed.as_ref()?.generic.inherited_impls.get(&def)?;
        let mut structs: Vec<DefId> = inherited.iter().map(|i| i.from).collect();
        structs.sort();
        structs.dedup();
        let from = |outer: DefId| {
            let traits = inherited.iter().filter(|i| i.from == outer);
            let traits: Vec<String> = traits.map(|i| format!("`{}`", program.def(i.trait_).name)).collect();
            format!("*implements* {} (from the `@impl` of `{}`)", traits.join(", "), program.def(outer).name)
        };
        Some(structs.into_iter().map(from).collect::<Vec<_>>().join("\n\n"))
    }

    /// Whether the diagnostic `d` is located in this file at `offset`.
    fn covers(&self, d: &Diag, offset: usize) -> bool {
        d.module == self.module && d.span.lo <= offset && offset <= d.span.hi
    }
}

/// The hover text of a function, method or field that the compiler provides.
pub(super) fn builtin_text(builtin: &Builtin, has_links: bool) -> String {
    let heading = format!("```oof\n{}\n```\n\n{}, provided by the compiler", builtin.declaration, builtin.kind_text());
    syntax::card(&heading, builtin.text, builtin.example, builtin.book, has_links)
}

/// The hover text of a runtime operation that remains: the reasons and hints of its report entry, one item each. The
/// headline is left out: the editor shows it already, as the message of the diagnostic at the operation (whose
/// notes are therefore not part of the message, see `DiagSource::notes_in_hover`). `None` without notes.
fn residual_text(d: &Diag) -> Option<String> {
    let items: Vec<String> = d.shown_notes().map(|n| format!("- {n}")).collect();
    (!items.is_empty()).then(|| items.join("\n"))
}

fn kind_name(kind: SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Module => "module",
        SymbolKind::Struct => "struct",
        SymbolKind::Enum => "enum",
        SymbolKind::Variant => "variant",
        SymbolKind::Field => "field",
        SymbolKind::Function => "function",
        SymbolKind::Method => "method",
        SymbolKind::AssocFn => "associated function",
        SymbolKind::AssocConst => "associated constant",
        SymbolKind::Global => "global variable",
        SymbolKind::Trait => "trait",
        SymbolKind::Impl => "impl",
        SymbolKind::Extension => "extension type",
        SymbolKind::TypeAlias => "type alias",
        SymbolKind::Param => "parameter",
        SymbolKind::Local => "local variable",
    }
}
