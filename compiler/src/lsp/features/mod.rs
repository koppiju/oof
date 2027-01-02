//! The answers to the requests about a file. They are read from the front end output of the program that owns the
//! file (`analysis`: the symbol table, the typed bodies) and from its diagnostics; no pass runs for a request.
//!
//! - [`hover`]: the declarations of symbols and what keywords, attributes and sigils mean
//! - [`navigation`]: go to definition, find references and document symbols
//! - [`constants`]: associated constants as named through a type (hover, completion)
//! - [`completion`]: names in scope, members after `.` and path items after `::` ([`context`]: what surrounds the
//!   position in half-written code)
//! - [`signature_help`]: the parameters of the call at the position
//! - [`rename`]: renaming a name in the whole program
//! - [`code_actions`]: the mechanical fixes of the diagnostics
//! - [`semantic_tokens`]: the classification of the names, keywords and attributes
//! - [`error_releases`]: the values given up by error-path destructors at error exits (inlay hints and hover)
//! - [`implicit_calls`]: the calls of `@implicit` constructors (hover, and inlay hints if enabled)
//! - [`inferred_attributes`]: the attributes inferred for functions, such as `@pure` (hover, and code lenses or
//!   inlay hints as the settings ask)
//! - [`tuple_elements`]: the elements of tuples, `t.0` and `t.x` (hover, go to definition)
//! - [`type_hints`]: the inferred types of variables declared without one, and inferred type arguments (inlay hints
//!   if enabled; [`declarations`]: the variables as written)

mod code_actions;
mod completion;
mod constants;
mod context;
mod declarations;
mod error_releases;
pub mod hover;
mod implicit_calls;
mod inferred_attributes;
mod inferred_copy;
mod navigation;
mod rename;
mod semantic_tokens;
mod signature_help;
mod tuple_elements;
mod type_hints;
mod type_parameters;

pub use inferred_attributes::INSERT_ATTRIBUTES;
pub use semantic_tokens::legend as semantic_tokens_legend;

use lsp_types::{CodeLens, InlayHint, Position, Range, Url};

use crate::datastructures::ir::hir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind, SymbolTable};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::display::{ItemName, render_ty_aliased};
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::SourceProvider;
use crate::passes::type_checker::SymbolDocs;

use super::analysis::ProgramAnalysis;
use super::convert::ProgramFiles;
use super::settings::{AttributeDisplay, Settings};

/// A file of an analysed program, as the subject of requests.
pub struct FileView<'a> {
    analysis: &'a ProgramAnalysis,
    module: ModuleId,
    files: ProgramFiles<'a>,
    /// the module files as the analysis read them (unsaved documents included), for completing module paths
    sources: &'a dyn SourceProvider,
}

impl<'a> FileView<'a> {
    pub fn new(analysis: &'a ProgramAnalysis, module: ModuleId, sources: &'a dyn SourceProvider) -> Self {
        FileView { analysis, module, files: ProgramFiles::new(&analysis.program), sources }
    }

    fn table(&self) -> &'a SymbolTable {
        &self.analysis.symbols
    }

    fn offset(&self, position: Position) -> Option<usize> {
        Some(self.files.index(self.module)?.offset(position))
    }

    fn range(&self, span: Span) -> Option<Range> {
        Some(self.files.index(self.module)?.range(span))
    }

    /// The source form of the type `ty` (as the type checker shows it, with alias names).
    fn ty_text(&self, ty: TyId) -> String {
        let Some(typed) = self.analysis.typed.as_ref() else { return String::new() };
        let program = &self.analysis.program;
        let alias_of = |t: TyId| typed.aliases.name_of(&typed.types, self.module, t);
        render_ty_aliased(ty, &mut |t| typed.types.kind(t).clone(), &|d| ItemName::of(program.def(d).name.clone()), &alias_of)
    }

    /// The declaration of the symbol `id` in source syntax (see [`SymbolDocs::signature`]).
    fn signature(&self, id: SymbolId) -> String {
        self.symbol_docs().map(|docs| docs.signature(id)).unwrap_or_default()
    }

    /// The doc comment of the symbol `id`.
    fn docs(&self, id: SymbolId) -> Option<String> {
        self.symbol_docs()?.docs(id)
    }

    /// The renderer of the declarations of the symbols; `None` if the root module could not be read (then there are
    /// no symbols).
    fn symbol_docs(&self) -> Option<SymbolDocs<'a>> {
        Some(SymbolDocs::new(&self.analysis.program, self.analysis.typed.as_ref()?, self.table()))
    }

    /// The typed body of the function or global `owner` (generic or not).
    fn typed_body(&self, owner: DefId) -> Option<&'a Body> {
        self.analysis.typed.as_ref()?.body(owner)
    }

    /// The inlay hints of this file in `range`, in source order: the values given up at error exits and, if the
    /// `settings` ask for them, the inferred types, the implicit constructor calls and the inferred attributes of
    /// the functions and types.
    pub fn inlay_hints(&self, range: Range, settings: Settings) -> Vec<InlayHint> {
        let mut hints = self.error_release_hints(range);
        if settings.type_hints {
            hints.extend(self.type_hints(range, settings.obvious_type_hints));
        }
        if settings.implicit_conversion_hints {
            hints.extend(self.implicit_call_hints(range));
        }
        if settings.inferred_attributes == AttributeDisplay::Inlay {
            hints.extend(self.inferred_attribute_hints(range));
            hints.extend(self.inferred_copy_hints(range));
        }
        hints.sort_by_key(|h| (h.position.line, h.position.character));
        hints
    }

    /// The code lenses of this file, the document `uri`: the inferred attributes of the functions and types, if the
    /// `settings` show them as code lenses.
    pub fn code_lenses(&self, uri: &Url, settings: Settings) -> Vec<CodeLens> {
        match settings.inferred_attributes {
            AttributeDisplay::CodeLens => {
                let mut lenses = self.inferred_attribute_lenses(uri);
                lenses.extend(self.inferred_copy_lenses(uri));
                lenses
            }
            AttributeDisplay::Inlay | AttributeDisplay::Off => Vec::new(),
        }
    }

    /// The name of the symbol `id` in its module: `LexerErr::Kind` for a type declared inside a struct.
    fn qualified_name(&self, id: SymbolId) -> &str {
        match (self.table().symbol(id).kind, self.table().entity(id)) {
            (SymbolKind::Struct | SymbolKind::Enum, Entity::Def(def)) => &self.analysis.program.def(def).name,
            _ => &self.table().symbol(id).name,
        }
    }

    /// The symbol named at `position`, with the span of the name.
    fn symbol_at(&self, position: Position) -> Option<(SymbolId, Span)> {
        self.table().at(self.module, self.offset(position)?)
    }
}

/// `text` with its first letter in upper case (titles of code actions, sentences of hover texts).
pub(super) fn capitalized(text: &str) -> String {
    let mut chars = text.chars();
    chars.next().map(|c| c.to_uppercase().chain(chars).collect()).unwrap_or_default()
}
