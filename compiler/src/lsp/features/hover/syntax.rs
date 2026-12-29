//! The keyword, attribute or sigil at a position of a file, and its hover text. The position is classified from the
//! tokens of the file alone (also in the holes of f-strings), so it works in half-written code too: a sigil with
//! several meanings is told apart by its neighbours (`*` after an operand multiplies and has no hover, `!` after a
//! parameter list and before a type declares the error type, `!` after a call forwards its error).

use crate::datastructures::attributes::{ATTRIBUTES, AttrSpec, attribute};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::PRIMITIVE_TYPE_NAMES;
use crate::passes::lexer::{
    CONTEXTUAL_KEYWORDS, FPart, KEYWORDS, Keyword, Punct, Token, TokenKind, is_spawn_keyword, lex,
};

use super::super::capitalized;
use super::super::semantic_tokens::attribute_span;
use super::keywords::{AttrDoc, SyntaxDoc, attr_doc, page_name, section_link, syntax_doc};

/// The first names of module paths: the layers of the library, the dependencies and the program itself.
const MODULE_ROOTS: [&str; 6] = ["std", "sal", "rt", "cix", "dep", "src"];

/// What hover explains at a position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyntaxHover {
    /// a keyword, sigil or operator
    Syntax(&'static SyntaxDoc),
    /// an attribute, as written in the source (`@implicit(on_error)`)
    Attribute { spec: &'static AttrSpec, doc: &'static AttrDoc, written: String },
}

impl SyntaxHover {
    /// What tells the entry apart from all others: the keyword or sigil ([`SyntaxDoc::key`]) or the attribute's name.
    pub fn key(&self) -> &'static str {
        match self {
            SyntaxHover::Syntax(d) => d.key,
            SyntaxHover::Attribute { spec, .. } => spec.name,
        }
    }

    /// Whether it is a keyword (a token that the symbol table may locate a symbol at: `impl`).
    pub fn is_keyword(&self) -> bool {
        matches!(self, SyntaxHover::Syntax(d) if Keyword::from_word(d.key).is_some())
    }

    /// The hover text: the form as the heading with the version it exists since, the explanation, the example and the
    /// section of the reference, as a link if `has_links`.
    pub fn markdown(&self, has_links: bool) -> String {
        let (heading, text, example, book, since) = match self {
            SyntaxHover::Syntax(d) => (format!("**`{}`**", d.form), d.text.to_string(), d.example, d.book, d.since),
            SyntaxHover::Attribute { spec, doc, written } => {
                let shown = if written.len() <= 40 && !written.contains('\n') {
                    written.clone()
                } else {
                    format!("@{}", spec.name)
                };
                let heading = format!("**`{shown}`** · *attribute on {}*", spec.targets_text());
                (heading, format!("{}.", capitalized(spec.doc)), doc.example, doc.book, doc.since)
            }
        };
        let since = if since.is_empty() { String::new() } else { format!(" · *{since}*") };
        card(&format!("{heading}{since}"), &text, example, book, has_links)
    }
}

/// The hover text with the given heading, explanation and example (empty: none), and the section `book` of the
/// reference, as a link if `has_links`.
pub fn card(heading: &str, text: &str, example: &str, book: &str, has_links: bool) -> String {
    let example = if example.is_empty() { String::new() } else { format!("```oof\n{example}\n```\n\n") };
    let page = page_name(book);
    let page = if has_links { format!("[{page}]({})", section_link(book)) } else { page };
    format!("{heading}\n\n{text}\n\n{example}{page}")
}

/// The keyword, attribute or sigil of the source text `source` at `offset`, with its span (a sigil with its modifier:
/// `#own`, `&mut`, `[]`; an attribute with its arguments).
pub fn syntax_at(source: &str, offset: usize) -> Option<(SyntaxHover, Span)> {
    let (tokens, _) = lex(source);
    syntax_in(&tokens, source, offset)
}

/// The hover texts of the keywords, primitive types and attributes (`lock`, `u32`, `@nowait`) by themselves, with
/// links to the reference, for a client that explains them in running text.
pub fn word_hovers() -> Vec<(String, String)> {
    let keywords = KEYWORDS.iter().map(|(word, _)| word).chain(CONTEXTUAL_KEYWORDS).chain(&PRIMITIVE_TYPE_NAMES);
    let keywords = keywords.filter_map(|w| Some((w.to_string(), SyntaxHover::Syntax(syntax_doc(w)?))));
    let attributes = ATTRIBUTES.iter().filter_map(|spec| {
        let written = format!("@{}", spec.name);
        Some((written.clone(), SyntaxHover::Attribute { spec, doc: attr_doc(spec.name)?, written }))
    });
    keywords.chain(attributes).map(|(word, hover)| (word, hover.markdown(true))).collect()
}

fn syntax_in(tokens: &[Token], source: &str, offset: usize) -> Option<(SyntaxHover, Span)> {
    let i = tokens.iter().position(|t| t.loc.lo <= offset && offset < t.loc.hi)?;
    if let TokenKind::FStr(parts) = &tokens[i].kind {
        return parts.iter().find_map(|part| match part {
            FPart::Hole(hole) if hole.span.lo <= offset && offset < hole.span.hi => {
                syntax_in(&hole.tokens, source, offset)
            }
            _ => None,
        });
    }
    if let Some(found) = attribute_at(tokens, i, source) {
        return Some(found);
    }
    let (key, span) = syntax_key(tokens, i)?;
    Some((SyntaxHover::Syntax(syntax_doc(key)?), span))
}

/// The attribute whose `@`, name or arguments are `tokens[i]`.
fn attribute_at(tokens: &[Token], i: usize, source: &str) -> Option<(SyntaxHover, Span)> {
    // an attribute and its arguments fit on one line; a few tokens back are enough
    let at = (i.saturating_sub(16)..=i).rev().find(|&a| {
        tokens[a].kind == TokenKind::Punct(Punct::At)
            && attribute_span(tokens, a, source).is_some_and(|s| s.lo <= tokens[i].loc.lo && tokens[i].loc.hi <= s.hi)
    })?;
    let span = attribute_span(tokens, at, source)?;
    let bang = usize::from(tokens[at + 1].kind == TokenKind::Punct(Punct::Bang));
    let name = &source[tokens[at + 1 + bang].loc.lo..tokens[at + 1 + bang].loc.hi];
    let (spec, doc) = (attribute(name)?, attr_doc(name)?);
    Some((SyntaxHover::Attribute { spec, doc, written: source[span.lo..span.hi].to_string() }, span))
}

/// The key of the entry (see [`SyntaxDoc::key`]) of the keyword or sigil `tokens[i]`, with the span it covers; `None`
/// for names and for the operators without an entry of their own (arithmetic, comparisons, ...).
fn syntax_key(tokens: &[Token], i: usize) -> Option<(&'static str, Span)> {
    let t = &tokens[i];
    let next = tokens.get(i + 1).map(|n| &n.kind);
    let prev = i.checked_sub(1).map(|p| &tokens[p]);
    let punct_before = |p: Punct| prev.is_some_and(|prev| prev.kind == TokenKind::Punct(p));
    let with_next = || t.loc.to(tokens[i + 1].loc);
    let with_prev = || tokens[i - 1].loc.to(t.loc);
    let one = |key| Some((key, t.loc));
    match &t.kind {
        TokenKind::Keyword(Keyword::Mut) if punct_before(Punct::And) => Some(("&mut", with_prev())),
        TokenKind::Keyword(Keyword::Mut) if punct_before(Punct::Star) => Some(("*mut", with_prev())),
        TokenKind::Keyword(Keyword::Mut) if punct_before(Punct::Hash) => Some(("#mut", with_prev())),
        // `e else f` (D222); an `else` after the block of an `if` belongs to the `if`, and so does one with an arrow
        // (`if c => a else => b`)
        TokenKind::Keyword(Keyword::Else)
            if !after_if_block(tokens, i) && next != Some(&TokenKind::Punct(Punct::FatArrow)) =>
        {
            one("e else f")
        }
        TokenKind::Keyword(k) => one(KEYWORDS.iter().find(|(_, kw)| kw == k)?.0),
        TokenKind::Ident(name) if name == "own" && punct_before(Punct::Hash) => Some(("#own", with_prev())),
        TokenKind::Ident(name) if name == "sync" => one(contextual(name)?),
        TokenKind::Ident(_) if is_spawn_keyword(tokens, i) => one("spawn"),
        TokenKind::Ident(name) if matches!(prev.map(|p| &p.kind), Some(TokenKind::Keyword(Keyword::Use))) => {
            one(MODULE_ROOTS.iter().find(|root| *root == name)?)
        }
        TokenKind::Ident(name) => one(PRIMITIVE_TYPE_NAMES.iter().find(|ty| *ty == name)?),
        TokenKind::Punct(p) => {
            punct_key(tokens, i, *p, next).map(|(key, two)| (key, if two { with_next() } else { t.loc }))
        }
        _ => None,
    }
}

/// Whether `tokens[i]` follows a block that is not the handler of `catch` or `else` (`f() catch { 0 } else 1`, D241):
/// an `else` there belongs to an `if`.
fn after_if_block(tokens: &[Token], i: usize) -> bool {
    if i == 0 || tokens[i - 1].kind != TokenKind::Punct(Punct::RBrace) {
        return false;
    }
    let mut depth = 0usize;
    let Some(open) = (0..i).rev().find(|&j| {
        match tokens[j].kind {
            TokenKind::Punct(Punct::RBrace) => depth += 1,
            TokenKind::Punct(Punct::LBrace) => depth -= 1,
            _ => {}
        }
        depth == 0
    }) else {
        return true;
    };
    let kw = |j: usize, k: Keyword| tokens.get(j).is_some_and(|t| t.kind == TokenKind::Keyword(k));
    let handler = match open.checked_sub(1) {
        Some(p) if kw(p, Keyword::Catch) || kw(p, Keyword::Else) => true,
        // `catch e {`
        Some(p) => {
            matches!(tokens[p].kind, TokenKind::Ident(_)) && p.checked_sub(1).is_some_and(|c| kw(c, Keyword::Catch))
        }
        None => false,
    };
    !handler
}

/// The contextual keyword `name` as a `'static` key.
fn contextual(name: &str) -> Option<&'static str> {
    CONTEXTUAL_KEYWORDS.iter().find(|k| **k == name).copied()
}

/// The key of the punctuation `p` at `tokens[i]` (followed by `next`), and whether its entry covers the next token
/// too (`&mut`, `#own`, `[]`, `!in`).
fn punct_key(tokens: &[Token], i: usize, p: Punct, next: Option<&TokenKind>) -> Option<(&'static str, bool)> {
    use Punct as P;
    let next_is_mut = next == Some(&TokenKind::Keyword(Keyword::Mut));
    let binary = after_operand(tokens, i);
    let name_follows = tokens.get(i + 1).is_some_and(|n| !n.newline_before && matches!(n.kind, TokenKind::Ident(_)));
    let set_operator = binary && type_name_at(tokens, i.wrapping_sub(1)) && type_name_at(tokens, i + 1);
    Some(match p {
        // after an operand, `?` is an error (D222); elsewhere it starts an optional type
        P::Question if binary => return None,
        P::Question => ("?", false),
        P::QuestionBang => ("?!", false),
        P::QuestionDot => ("?.", false),
        P::QuestionArrow => ("?->", false),
        P::BangBang => ("!!", false),
        P::Arrow => ("->", false),
        P::ColonEq => (":=", false),
        P::DotDot | P::DotDotEq => ("..", false),
        P::FatArrow => ("=>", false),
        P::PlusPercent | P::MinusPercent | P::StarPercent | P::PlusPercentEq | P::MinusPercentEq | P::StarPercentEq => {
            ("+%", false)
        }
        P::PlusPipe | P::MinusPipe | P::PlusPipeEq | P::MinusPipeEq => ("+|", false),
        P::Hash if matches!(next, Some(TokenKind::Ident(n)) if n == "own") => ("#own", true),
        P::Hash if next_is_mut => ("#mut", true),
        P::Hash => ("#", false),
        // `ParseErr | RangeErr`: between two type names, an enum set type
        P::Or | P::And if set_operator => ("A | B", false),
        P::Star | P::And if binary => return None,
        P::Star if next_is_mut => ("*mut", true),
        P::Star => ("*", false),
        P::And if next_is_mut => ("&mut", true),
        P::And => ("&", false),
        P::LBracket if next == Some(&TokenKind::Punct(P::RBracket)) => ("[]", true),
        P::LBracket if binary => ("[index", false),
        P::LBracket => ("[", false),
        P::Bang if next == Some(&TokenKind::Keyword(Keyword::In)) => ("!in", true),
        // `R f() !E`, `R f() ![char]`, `R f() ! {`: a name follows on the same line, or the `!` stands apart; a
        // forwarded call `f()!` ends its operand
        P::Bang if binary && (name_follows || tokens[i - 1].loc.hi < tokens[i].loc.lo) => ("!E", false),
        P::Bang if binary => ("!", false),
        _ => return None,
    })
}

/// Whether `tokens[i]` is a name written like a type: capitalized and not all capitals (`ParseErr`, not the constant
/// `MAX` or the variable `flags`), so that `|` and `&` between two of them form an enum set type.
fn type_name_at(tokens: &[Token], i: usize) -> bool {
    match tokens.get(i).map(|t| &t.kind) {
        Some(TokenKind::Ident(name)) => {
            name.starts_with(|c: char| c.is_ascii_uppercase()) && name.chars().any(|c| c.is_ascii_lowercase())
        }
        _ => false,
    }
}

/// Whether `tokens[i]` follows an operand on the same line, so that it is a binary or postfix operator (`a * b`,
/// `a[i]`, `f()!`) rather than a prefix one or a type sigil (`*p`, `[]T`, `!done`).
fn after_operand(tokens: &[Token], i: usize) -> bool {
    use Keyword as K;
    let Some(prev) = i.checked_sub(1).map(|p| &tokens[p].kind) else { return false };
    if tokens[i].newline_before {
        return false;
    }
    match prev {
        TokenKind::Ident(_)
        | TokenKind::Int { .. }
        | TokenKind::Float { .. }
        | TokenKind::Char(_)
        | TokenKind::Str(_)
        | TokenKind::FStr(_)
        | TokenKind::Keyword(K::This | K::True | K::False | K::None | K::SelfType)
        | TokenKind::Punct(Punct::RParen | Punct::QuestionBang | Punct::BangBang | Punct::Bang) => true,
        // `[]T` is a type, `a[i]` an operand
        TokenKind::Punct(Punct::RBracket) => i < 2 || tokens[i - 2].kind != TokenKind::Punct(Punct::LBracket),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The key of the entry hover shows at the `n`-th occurrence of `needle` in `src` (on its first character), with
    /// the covered text; the attribute's name for an attribute.
    fn key_at<'s>(src: &'s str, needle: &str, n: usize) -> Option<(String, &'s str)> {
        let offset = src.match_indices(needle).nth(n).unwrap_or_else(|| panic!("no `{needle}` {n}")).0;
        let (found, span) = syntax_at(src, offset)?;
        let key = match found {
            SyntaxHover::Syntax(d) => d.key.to_string(),
            SyntaxHover::Attribute { spec, .. } => format!("@{}", spec.name),
        };
        Some((key, &src[span.lo..span.hi]))
    }

    fn key(src: &str, needle: &str, n: usize) -> Option<String> {
        key_at(src, needle, n).map(|(k, _)| k)
    }

    /// D232: `spawn` has an entry where it spawns, and is a name elsewhere.
    #[test]
    fn spawn_where_it_spawns() {
        assert_eq!(key("f := thread::spawn { 1 }", "spawn", 0).as_deref(), Some("spawn"));
        assert_eq!(key("f := tp.spawn work(x)", "spawn", 0).as_deref(), Some("spawn"));
        assert_eq!(key("c := cmd.spawn()", "spawn", 0), None);
    }

    #[test]
    fn type_sigils_and_their_modifiers() {
        let src = "u0 f(&mut Point a, &Point b, *mut Node n, *Node m, #own u8 p, #mut u8 q, #u8 r, ?u32 o, []u32 s, \
                   [u8] g, [u8; 4] k, []*Node l) {}";
        assert_eq!(key_at(src, "&mut", 0), Some(("&mut".into(), "&mut")));
        assert_eq!(key_at(src, "mut Point", 0), Some(("&mut".into(), "&mut")));
        assert_eq!(key(src, "&Point", 0).as_deref(), Some("&"));
        assert_eq!(key_at(src, "*mut", 0), Some(("*mut".into(), "*mut")));
        assert_eq!(key(src, "*Node m", 0).as_deref(), Some("*"));
        assert_eq!(key_at(src, "#own", 0), Some(("#own".into(), "#own")));
        assert_eq!(key_at(src, "own", 0), Some(("#own".into(), "#own")));
        assert_eq!(key(src, "#mut", 0).as_deref(), Some("#mut"));
        assert_eq!(key(src, "#u8", 0).as_deref(), Some("#"));
        assert_eq!(key(src, "?u32", 0).as_deref(), Some("?"));
        assert_eq!(key_at(src, "[]u32", 0), Some(("[]".into(), "[]")));
        assert_eq!(key(src, "[u8]", 0).as_deref(), Some("["));
        assert_eq!(key(src, "[u8;", 0).as_deref(), Some("["));
        // an owner in a slice type, not a multiplication
        assert_eq!(key(src, "*Node l", 0).as_deref(), Some("*"));
    }

    /// D222: an `else` after the block of an `if` belongs to the `if`, after any other operand it is the fallback.
    #[test]
    fn else_of_an_if_and_fallback_else() {
        let src = "u0 f(?u32 o, u1 c) {\n    x := if c { 1 } else { 2 }\n    y := o else 0\n    z := o\n        else { 3 }\n}";
        assert_eq!(key(src, "else", 0).as_deref(), Some("else"));
        assert_eq!(key(src, "else", 1).as_deref(), Some("e else f"));
        assert_eq!(key(src, "else", 2).as_deref(), Some("e else f"));
        assert_eq!(key("u32 f() ! { 1 }", "!", 0).as_deref(), Some("!E"));
        assert_eq!(key("u32 f() ![char] { g()! }", "!", 0).as_deref(), Some("!E"));
        assert_eq!(key("u32 f() ![char] { g()! }", "!", 1).as_deref(), Some("!"));
        let src = "u0 f(u1 c) {\n    x := if c => 1 else => 2\n}";
        assert_eq!(key(src, "else", 0).as_deref(), Some("else"));
        // after the block of a `catch` (D241) or of another fallback, `else` is a fallback too
        let src = "u0 f(Result[?u32, E] r, u1 c) {\n    x := r catch { none } else 0\n    \
                   y := r catch e { none } else 1\n    z := if c { 1 } else { 2 }\n}";
        assert_eq!(key(src, "else", 0).as_deref(), Some("e else f"));
        assert_eq!(key(src, "else", 1).as_deref(), Some("e else f"));
        assert_eq!(key(src, "else", 2).as_deref(), Some("else"));
    }

    /// D222: the optional chaining tokens have entries of their own.
    #[test]
    fn optional_chaining_tokens() {
        let src = "u0 f(?Bag b) {\n    n := b?.count() else 0\n    s := b?->into_name()\n}";
        assert_eq!(key_at(src, "?.", 0), Some(("?.".into(), "?.")));
        assert_eq!(key_at(src, "?->", 0), Some(("?->".into(), "?->")));
    }

    #[test]
    fn operators_are_told_apart_by_their_neighbours() {
        let src = "u32 f() !MathErr {\n    x := a * b & c\n    y := g()!\n    z := h()!!\n    w := o?! else 0\n    \
                   v := a[i] +% 1 +| 2\n    if !done && k !in s { p->join() }\n    *q = 1\n    r := &x\n}";
        assert_eq!(key(src, "!MathErr", 0).as_deref(), Some("!E"));
        assert_eq!(key(src, ":=", 0).as_deref(), Some(":="));
        assert_eq!(key(src, "* b", 0), None);
        assert_eq!(key(src, "& c", 0), None);
        let sets = "u32 f() !ParseErr | RangeErr { a | b }\nuse ParseErr & AppErr as Both";
        assert_eq!(key(sets, "| RangeErr", 0).as_deref(), Some("A | B"));
        assert_eq!(key(sets, "& AppErr", 0).as_deref(), Some("A | B"));
        assert_eq!(key(sets, "| b", 0), None);
        assert_eq!(key(src, "!\n", 0).as_deref(), Some("!"));
        assert_eq!(key(src, "!!", 0).as_deref(), Some("!!"));
        assert_eq!(key(src, "?!", 0).as_deref(), Some("?!"));
        // a `?` after an operand is no operator (D222): no entry; before a type it is the optional
        assert_eq!(key("?u32 f(?u32 o) { x := o?\n    x }", "?", 2), None);
        assert_eq!(key("?u32 f(?u32 o) { x := o?\n    x }", "?", 1).as_deref(), Some("?"));
        assert_eq!(key(src, "else", 0).as_deref(), Some("e else f"));
        assert_eq!(key(src, "[i]", 0).as_deref(), Some("[index"));
        assert_eq!(key(src, "+%", 0).as_deref(), Some("+%"));
        assert_eq!(key(src, "+|", 0).as_deref(), Some("+|"));
        assert_eq!(key(src, "!done", 0), None);
        assert_eq!(key_at(src, "!in", 0), Some(("!in".into(), "!in")));
        assert_eq!(key(src, "->", 0).as_deref(), Some("->"));
        assert_eq!(key(src, "*q", 0).as_deref(), Some("*"));
        assert_eq!(key(src, "&x", 0).as_deref(), Some("&"));
        assert_eq!(key("f := (a, b) => a", "=>", 0).as_deref(), Some("=>"));
        // names have no entry
        assert_eq!(key(src, "done", 0), None);
    }

    #[test]
    fn keywords_contextual_keywords_and_f_string_holes() {
        let src = "u0 f() !IoErr {\n    sync n := 0\n    lock n as mut v { v += 1 }\n    \
                   io::println(f\"{x as u8}\")\n    for i in 0..3 {}\n}";
        assert_eq!(key(src, "lock", 0).as_deref(), Some("lock"));
        assert_eq!(key(src, "as mut", 0).as_deref(), Some("as"));
        assert_eq!(key(src, "mut v", 0).as_deref(), Some("mut"));
        assert_eq!(key(src, "sync", 0).as_deref(), Some("sync"));
        assert_eq!(key(src, "as u8", 0).as_deref(), Some("as"));
        assert_eq!(key(src, "in 0", 0).as_deref(), Some("in"));
        assert_eq!(key(src, "..", 0).as_deref(), Some(".."));
        // the text of the f-string has no entry
        assert_eq!(key("x := f\"lock {y}\"", "lock", 0), None);
    }

    #[test]
    fn attributes_with_their_arguments() {
        let src = "@!static(bounds)\n@impl(Clone, Fmt)\nstruct P(i32 x)\n\
                   impl P {\n    @implicit(on_error) pub u0 give_up(Self self) {}\n}";
        assert_eq!(key_at(src, "@!static", 0), Some(("@static".into(), "@!static(bounds)")));
        assert_eq!(key(src, "bounds", 0).as_deref(), Some("@static"));
        assert_eq!(key_at(src, "impl(", 0), Some(("@impl".into(), "@impl(Clone, Fmt)")));
        assert_eq!(key_at(src, "on_error", 0), Some(("@implicit".into(), "@implicit(on_error)")));
        // the `impl` block's keyword is the keyword
        assert_eq!(key(src, "impl P", 0).as_deref(), Some("impl"));
        // an unknown attribute has no entry
        assert_eq!(key("@affine struct A(i32 x)", "affine", 0), None);
    }

    /// Every primitive type and every root of a module path has an entry, so that a new one cannot be forgotten.
    #[test]
    fn primitive_types_and_module_roots_are_explained() {
        for name in PRIMITIVE_TYPE_NAMES {
            assert_eq!(key(&format!("{name} x = 1"), name, 0).as_deref(), Some(name), "{name}");
        }
        for name in MODULE_ROOTS {
            assert_eq!(key(&format!("use {name}.m"), name, 0).as_deref(), Some(name), "{name}");
            assert_eq!(key(&format!("x := {name}.m"), name, 0), None, "a name of the program: {name}");
        }
        assert_eq!(key("[u32] xs", "u32", 0).as_deref(), Some("u32"));
        assert_eq!(key("x := f(1) as u8", "u8", 0).as_deref(), Some("u8"));
    }

    #[test]
    fn words_have_the_text_of_their_entry() {
        let words = word_hovers();
        let text = |word: &str| words.iter().find(|(w, _)| w == word).map_or("", |(_, text)| text.as_str());
        assert!(text("discard").contains("](oof-docs:language-reference/"), "{}", text("discard"));
        assert!(text("@pure").ends_with("(oof-docs:language-reference/items/capabilities.html#pure-functions-pure)"));
        assert!(text("else").contains("if") && !text("true").is_empty());
    }

    #[test]
    fn the_hover_text_has_the_form_the_version_the_example_and_the_reference() {
        let src = "@nowait u0 f() {}";
        let (found, _) = syntax_at(src, 1).unwrap();
        let text = found.markdown(false);
        assert!(
            text.starts_with(
                "**`@nowait`** · *attribute on functions* · *since 0.0.13 (preview)*\n\nThe function never blocks"
            ),
            "{text}"
        );
        assert!(
            text.contains("```oof\n@nowait @nopanic @noalloc")
                && text.ends_with("\n\nLanguage reference: Capabilities"),
            "{text}"
        );
        let (found, _) = syntax_at("x := 1", 2).unwrap();
        let text = found.markdown(false);
        assert!(text.starts_with("**`[mut|sync] x := e`**\n\nDeclares a variable"), "{text}");
    }
}
