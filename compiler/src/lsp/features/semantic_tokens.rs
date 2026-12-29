//! Semantic tokens (full document): every name classified by what it denotes, so that editors can tell types from
//! values where the syntax cannot (D70: `f[x]` applies a generic function to a type argument or indexes a value),
//! plus keywords and attributes (one token each, with their arguments, of the custom type `attribute`; also `@copy`
//! and `@linear`, D146). Functions called with `->` are methods, like the ones called with `.`.
//!
//! Only the control-flow keywords (and `unsafe`, D126, and `discard`, 0.0.7) are sent as `keyword` (which VS Code colours like
//! `keyword.control`); the others have token types of their own (declaring, modifying and constant keywords, the
//! variants `none` and `some`, the modifier `pub`), which the VS Code extension maps to the TextMate scopes its grammar gives
//! them, so both colour a word alike. `as` and the contextual `own` of `#own T` are modifying keywords like `mut` (0.0.7). The
//! keywords that are operators (`new`, `typeof`, `sizeof`), `this`, `Self` and the reserved words
//! are left to the grammar. Keywords in the holes of f-strings are classified too.
//!
//! Names are classified by the symbol table (uses and declarations), primitive types and type parameters by their
//! names, the indexes of tuple elements (`t.0`) as properties; keywords and attributes come from the tokens of the file. A position keeps the first classification it
//! gets in that order.

use lsp_types::{
    SemanticToken, SemanticTokenModifier, SemanticTokenType, SemanticTokens, SemanticTokensFullOptions,
    SemanticTokensLegend, SemanticTokensOptions,
};

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Symbol, SymbolKind};
use crate::passes::lexer::{FPart, Keyword, Punct, TokenKind, is_spawn_keyword, lex};
use crate::passes::type_checker::is_primitive_type;

use super::FileView;

/// The token types, in the order of the legend.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokenType {
    Namespace,
    Type,
    Struct,
    Enum,
    Interface,
    EnumMember,
    Function,
    Method,
    Property,
    Parameter,
    Variable,
    TypeParameter,
    Keyword,
    /// an attribute with its arguments: `@tls`, `@impl(Clone, Fmt)`, `@!static(bounds)`
    Attribute,
    /// `struct`, `enum`, `trait`, `impl`, `extern`, `fn`
    DeclarationKeyword,
    /// `mut`, `as`, `own`
    ModifierKeyword,
    /// `pub`
    VisibilityModifier,
    /// `override`
    OverrideModifier,
    /// `true`, `false`
    ConstantKeyword,
    /// `none`, `some`: the variants of an optional
    VariantKeyword,
}

const TOKEN_TYPES: [SemanticTokenType; 20] = [
    SemanticTokenType::NAMESPACE,
    SemanticTokenType::TYPE,
    SemanticTokenType::STRUCT,
    SemanticTokenType::ENUM,
    SemanticTokenType::INTERFACE,
    SemanticTokenType::ENUM_MEMBER,
    SemanticTokenType::FUNCTION,
    SemanticTokenType::METHOD,
    SemanticTokenType::PROPERTY,
    SemanticTokenType::PARAMETER,
    SemanticTokenType::VARIABLE,
    SemanticTokenType::TYPE_PARAMETER,
    SemanticTokenType::KEYWORD,
    SemanticTokenType::new("attribute"),
    // declared by the VS Code extension (`contributes.semanticTokenTypes`)
    SemanticTokenType::new("declarationKeyword"),
    SemanticTokenType::new("modifierKeyword"),
    SemanticTokenType::new("visibilityModifier"),
    SemanticTokenType::new("overrideModifier"),
    SemanticTokenType::new("constantKeyword"),
    SemanticTokenType::new("variantKeyword"),
];

/// The modifiers of the legend, as bits.
const DECLARATION: u32 = 1;
/// a variable declared `mut` or `sync` (not a standard modifier)
const MUTABLE: u32 = 2;
/// declared in the standard library
const DEFAULT_LIBRARY: u32 = 4;

/// The legend of the tokens: what the numbers of [`FileView::semantic_tokens`] mean.
pub fn legend() -> SemanticTokensOptions {
    let modifiers = vec![
        SemanticTokenModifier::DECLARATION,
        SemanticTokenModifier::new("mutable"),
        SemanticTokenModifier::DEFAULT_LIBRARY,
    ];
    SemanticTokensOptions {
        legend: SemanticTokensLegend { token_types: TOKEN_TYPES.to_vec(), token_modifiers: modifiers },
        full: Some(SemanticTokensFullOptions::Bool(true)),
        range: None,
        ..SemanticTokensOptions::default()
    }
}

/// A classified piece of the file.
#[derive(Debug, Clone, Copy)]
struct Token {
    span: Span,
    ty: TokenType,
    modifiers: u32,
}

impl FileView<'_> {
    /// The semantic tokens of the file, in the relative encoding of the protocol.
    pub fn semantic_tokens(&self) -> SemanticTokens {
        let module = self.analysis.program.module(self.module);
        let (lexed, _) = lex(&module.source);
        let mut tokens = self.symbol_tokens();
        let future_fns = move_call_tokens(&lexed, &mut tokens);
        tokens.extend(future_fns);
        tokens.extend(tuple_element_tokens(&lexed));
        let names: Vec<(Span, &str)> = lexed
            .iter()
            .filter_map(|t| match &t.kind {
                TokenKind::Ident(name) => Some((t.loc, name.as_str())),
                _ => None,
            })
            .collect();
        let primitives = names.iter().filter(|(_, name)| is_primitive_type(name));
        let primitive = |(span, _): &(Span, &str)| Token { span: *span, ty: TokenType::Type, modifiers: DEFAULT_LIBRARY };
        tokens.extend(primitives.map(primitive));
        tokens.extend(type_parameter_tokens(&module.ast.items, &names));
        tokens.extend(keyword_and_attribute_tokens(&lexed, &module.source));
        SemanticTokens { result_id: None, data: self.encode(tokens) }
    }

    /// The uses and declarations of the symbols in the file, without the uses that keep the colour of the grammar.
    fn symbol_tokens(&self) -> Vec<Token> {
        let program = &self.analysis.program;
        let table = self.table();
        let token = |span: Span, s: &Symbol, declaration: bool| {
            let ty = token_type(s.kind)?;
            let std = program.module(s.module).is_library();
            let modifiers = flag(declaration, DECLARATION) | flag(s.mutable, MUTABLE) | flag(std, DEFAULT_LIBRARY);
            Some(Token { span, ty, modifiers })
        };
        let declared = table.symbols().filter(|(_, s)| s.module == self.module && !s.implicit);
        let declarations = declared.filter_map(|(_, s)| token(s.name_span, s, true));
        let used = table.references().iter().filter(|r| r.module == self.module && r.coloured);
        let uses = used.filter_map(|r| token(r.span, table.symbol(r.symbol), false));
        declarations.chain(uses).collect()
    }

    /// `tokens` sorted, without overlaps (the first token at a position wins) and in the relative encoding: the line
    /// and start character of each token relative to the previous one, lengths in UTF-16 code units.
    fn encode(&self, mut tokens: Vec<Token>) -> Vec<SemanticToken> {
        let Some(index) = self.files.index(self.module) else { return Vec::new() };
        // a stable sort keeps the order of classification among tokens at the same position
        tokens.sort_by_key(|t| t.span.lo);
        let mut out = Vec::new();
        let (mut line, mut start, mut end) = (0, 0, 0);
        for t in tokens.into_iter().filter(|t| t.span.lo < t.span.hi) {
            if t.span.lo < end {
                continue;
            }
            let range = index.range(t.span);
            if range.start.line != range.end.line {
                continue;
            }
            let delta_line = range.start.line - line;
            let delta_start = if delta_line == 0 { range.start.character - start } else { range.start.character };
            out.push(SemanticToken {
                delta_line,
                delta_start,
                length: range.end.character - range.start.character,
                token_type: t.ty as u32,
                token_modifiers_bitset: t.modifiers,
            });
            (line, start, end) = (range.start.line, range.start.character, t.span.hi);
        }
        out
    }
}

/// `bit` if `set`, otherwise no modifier.
fn flag(set: bool, bit: u32) -> u32 {
    if set { bit } else { 0 }
}

/// The token type of the names of symbols of `kind`; `None` for impls, whose symbol is located at the keyword.
fn token_type(kind: SymbolKind) -> Option<TokenType> {
    Some(match kind {
        SymbolKind::Module => TokenType::Namespace,
        SymbolKind::Struct => TokenType::Struct,
        SymbolKind::Enum => TokenType::Enum,
        SymbolKind::Extension | SymbolKind::TypeAlias => TokenType::Type,
        SymbolKind::Trait => TokenType::Interface,
        SymbolKind::Variant => TokenType::EnumMember,
        SymbolKind::Function | SymbolKind::AssocFn => TokenType::Function,
        SymbolKind::Method => TokenType::Method,
        SymbolKind::Field => TokenType::Property,
        SymbolKind::Param => TokenType::Parameter,
        SymbolKind::Global | SymbolKind::Local | SymbolKind::AssocConst => TokenType::Variable,
        SymbolKind::Impl => return None,
    })
}

/// The type parameters of the items (with their members), at their declarations and at every name `names` (all
/// names of the file) inside the item that spells one of them.
fn type_parameter_tokens(items: &[ast::Item], names: &[(Span, &str)]) -> Vec<Token> {
    let mut out = Vec::new();
    for item in items {
        let (generics, members): (&[ast::GenericParam], &[ast::Item]) = match &item.kind {
            ItemKind::Struct(s) => (&s.generics, &[]),
            ItemKind::Enum(e) => (&e.generics, &[]),
            ItemKind::Fn(f) => (&f.sig.generics, &[]),
            ItemKind::Trait(t) => (&t.generics, &t.items),
            ItemKind::Impl(i) => (if i.generics.is_empty() { &i.header_bounds } else { &i.generics }, &i.items),
            _ => (&[], &[]),
        };
        out.extend(type_parameter_tokens(members, names));
        for g in generics {
            out.push(Token { span: g.name.span, ty: TokenType::TypeParameter, modifiers: DECLARATION });
            let uses = names.iter().filter(|(span, name)| {
                *name == g.name.name && *span != g.name.span && item.span.lo <= span.lo && span.hi <= item.span.hi
            });
            out.extend(uses.map(|(span, _)| Token { span: *span, ty: TokenType::TypeParameter, modifiers: 0 }));
        }
    }
    out
}

/// The functions called with `->` (D101) are classified as methods, like the functions called with `.`: the
/// symbol tokens among `tokens` at those names become methods, and the functions of futures (`p->join()`,
/// `p->cancel()`, which have no symbols) are returned as methods of the standard library.
fn move_call_tokens(lexed: &[crate::passes::lexer::Token], tokens: &mut [Token]) -> Vec<Token> {
    let called = lexed.windows(2).filter_map(|w| match (&w[0].kind, &w[1].kind) {
        (TokenKind::Punct(Punct::Arrow), TokenKind::Ident(name)) => Some((w[1].loc, name.as_str())),
        _ => None,
    });
    let mut builtin = Vec::new();
    for (span, name) in called {
        match tokens.iter_mut().find(|t| t.span == span) {
            Some(t) if t.ty == TokenType::Function => t.ty = TokenType::Method,
            Some(_) => {}
            None if matches!(name, "join" | "cancel") => {
                builtin.push(Token { span, ty: TokenType::Method, modifiers: DEFAULT_LIBRARY })
            }
            None => {}
        }
    }
    builtin
}

/// The indexes of tuple elements (`0` and `1` in `t.0.1`, D153): the numbers right after a `.`, classified as
/// properties like the names of fields (they have no symbols); also in the holes of f-strings.
fn tuple_element_tokens(lexed: &[crate::passes::lexer::Token]) -> Vec<Token> {
    let mut out = Vec::new();
    for (i, t) in lexed.iter().enumerate() {
        match &t.kind {
            TokenKind::FStr(parts) => {
                for part in parts {
                    if let FPart::Hole(hole) = part {
                        out.extend(tuple_element_tokens(&hole.tokens));
                    }
                }
            }
            TokenKind::Int { suffix: None, .. } if i > 0 && lexed[i - 1].kind == TokenKind::Punct(Punct::Dot) => {
                out.push(Token { span: t.loc, ty: TokenType::Property, modifiers: 0 });
            }
            _ => {}
        }
    }
    out
}

/// The token type of the keyword `k`; `None` for the keywords left to the grammar (see the module documentation).
fn keyword_token_type(k: Keyword) -> Option<TokenType> {
    use Keyword as K;
    Some(match k {
        K::If | K::Else | K::Match | K::While | K::For | K::Loop | K::In | K::Return | K::Break | K::Continue
        | K::Oof | K::Catch | K::Assume | K::Ensure | K::Unreachable | K::Context | K::Lock | K::Use | K::Ext | K::Unsafe
        | K::Discard => {
            TokenType::Keyword
        }
        K::Struct | K::Enum | K::Trait | K::Impl | K::Extern | K::Fn => TokenType::DeclarationKeyword,
        K::Mut | K::As => TokenType::ModifierKeyword,
        K::Override => TokenType::OverrideModifier,
        K::Pub => TokenType::VisibilityModifier,
        K::True | K::False => TokenType::ConstantKeyword,
        K::None | K::Some => TokenType::VariantKeyword,
        K::New | K::Typeof | K::Sizeof | K::This | K::SelfType | K::Class | K::Static => {
            return None;
        }
    })
}

/// The keywords, the contextual `own` of `#own T` and `spawn` (D232), and the attributes (`@name`, `@!name`) among the tokens of the file,
/// also in the holes of f-strings. The tokens are those of the source text `src`.
fn keyword_and_attribute_tokens(tokens: &[crate::passes::lexer::Token], src: &str) -> Vec<Token> {
    let mut out = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match &t.kind {
            TokenKind::FStr(parts) => {
                for part in parts {
                    if let FPart::Hole(hole) = part {
                        out.extend(keyword_and_attribute_tokens(&hole.tokens, src));
                    }
                }
            }
            TokenKind::Ident(name)
                if name == "own" && i > 0 && tokens[i - 1].kind == TokenKind::Punct(Punct::Hash) =>
            {
                out.push(Token { span: t.loc, ty: TokenType::ModifierKeyword, modifiers: 0 });
            }
            TokenKind::Ident(_) if is_spawn_keyword(tokens, i) => {
                out.push(Token { span: t.loc, ty: TokenType::Keyword, modifiers: 0 });
            }
            TokenKind::Keyword(k) => {
                if let Some(ty) = keyword_token_type(*k) {
                    out.push(Token { span: t.loc, ty, modifiers: 0 });
                }
            }
            TokenKind::Punct(Punct::At) => {
                if let Some(span) = attribute_span(tokens, i, src) {
                    out.push(Token { span, ty: TokenType::Attribute, modifiers: 0 });
                }
            }
            _ => {}
        }
    }
    out
}

/// The span of the attribute whose `@` is `tokens[at]`: `@name` or `@!name` (the name may be a keyword, as in
/// `@impl`) together with its arguments `(..)` if they end on the same line, so that it is one token. The tokens
/// it covers (the name, the traits in `@impl(Clone)`) are not classified on their own (`encode` drops overlaps).
pub(super) fn attribute_span(tokens: &[crate::passes::lexer::Token], at: usize, src: &str) -> Option<Span> {
    let bang = usize::from(tokens.get(at + 1)?.kind == TokenKind::Punct(Punct::Bang));
    let name_at = at + 1 + bang;
    let name = tokens.get(name_at)?;
    if !matches!(name.kind, TokenKind::Ident(_) | TokenKind::Keyword(_)) {
        return None;
    }
    let span = tokens[at].loc.to(name.loc);
    if tokens.get(name_at + 1).is_none_or(|t| t.kind != TokenKind::Punct(Punct::LParen)) {
        return Some(span);
    }
    let mut depth = 0usize;
    for t in &tokens[name_at + 1..] {
        match t.kind {
            TokenKind::Punct(Punct::LParen) => depth += 1,
            TokenKind::Punct(Punct::RParen) => {
                depth -= 1;
                if depth == 0 {
                    let whole = span.to(t.loc);
                    let one_line = !src.get(whole.lo..whole.hi).is_some_and(|text| text.contains('\n'));
                    return Some(if one_line { whole } else { span });
                }
            }
            _ => {}
        }
    }
    Some(span)
}
