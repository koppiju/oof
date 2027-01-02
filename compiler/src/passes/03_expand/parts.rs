//! The parts of generated code that came from the user (`std.meta::source`, the descriptions of types and fields) stay
//! in the places where the template put them: each is one name, type or expression of its own.
//!
//! A part is checked on its own before it is used. So an open quote, comment or bracket in it cannot take over the code of
//! the template behind it, and `1; Cents u = -4` cannot add a statement. [`isolate`] also puts an expression such as
//! `a + b` into parentheses, so that the operators of the template around it do not take it apart, and rejects parts that
//! would become one token with the code next to them (`opt_$(f.name)`).

use super::report::BadPart;
use super::requests::Request;
use super::splice::UserPart;
use crate::datastructures::ir::ast::{self, ExprKind, ItemKind, Lit, VariantKind};
use crate::datastructures::span::Span;
use crate::passes::lexer::{Token, TokenKind, lex};
use crate::passes::parser::{self, PartSyntax, with_parser_stack};
use crate::utils::fx_hash::FxHashMap;

/// The generated code `text` with each of its parts `user` standing for itself, and the parts with their ranges in it.
pub(super) fn isolate(text: &str, user: &[UserPart]) -> Result<(String, Vec<UserPart>), BadPart> {
    if user.is_empty() {
        return Ok((text.to_string(), Vec::new()));
    }
    with_parser_stack(|| {
        let mut out = String::with_capacity(text.len());
        let mut parts = Vec::with_capacity(user.len());
        let mut copied = 0;
        for part in user {
            out.push_str(&text[copied..part.span.lo]);
            let lo = out.len();
            out.push_str(&on_its_own(&text[part.span.lo..part.span.hi])?);
            parts.push(UserPart { span: Span::new(lo, out.len()), ..*part });
            copied = part.span.hi;
        }
        out.push_str(&text[copied..]);
        separate(&out, &parts)?;
        Ok((out, parts))
    })
}

/// The part `text` as it is put into the code: without comments and line breaks around it, in parentheses if it is an
/// expression that the code around it could take apart.
fn on_its_own(text: &str) -> Result<String, BadPart> {
    let incomplete = |error| BadPart::Incomplete { text: text.to_string(), error: Box::new(error) };
    let (tokens, _) = lex(text);
    let tokens: Vec<&Token> = tokens.iter().filter(|t| t.kind != TokenKind::Eof).collect();
    // (without tokens, the text may still be an error: an open comment)
    let line = if tokens.is_empty() { text.to_string() } else { on_one_line(text, &tokens) };
    match parser::part_syntax(&line).map_err(incomplete)? {
        PartSyntax::Empty => Err(BadPart::Empty { text: text.to_string() }),
        PartSyntax::Closed => Ok(line.trim().to_string()),
        PartSyntax::Open => Ok(format!("({})", line.trim())),
    }
}

/// `text` with blanks for what lies between its `tokens` outside of brackets, where a line break would end a statement,
/// and for the comments around them.
fn on_one_line(text: &str, tokens: &[&Token]) -> String {
    use crate::passes::lexer::Punct as P;
    let mut out = String::with_capacity(text.len());
    let mut depth = 0u32;
    let mut end = 0;
    for t in tokens {
        match depth {
            0 => out.extend(std::iter::repeat_n(' ', t.loc.lo - end)),
            _ => out.push_str(&text[end..t.loc.lo]),
        }
        out.push_str(&text[t.loc.lo..t.loc.hi]);
        end = t.loc.hi;
        match t.kind {
            TokenKind::Punct(P::LParen | P::LBracket | P::LBrace) => depth += 1,
            TokenKind::Punct(P::RParen | P::RBracket | P::RBrace) => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    // what cannot be read as a token at the end (an open comment) stays, to be reported
    if lex(&text[end..]).1.is_empty() { out } else { out + &text[end..] }
}

/// Checks that no token of the generated code `text` reaches over an end of one of `parts`.
fn separate(text: &str, parts: &[UserPart]) -> Result<(), BadPart> {
    let (tokens, _) = lex(text);
    for part in parts.iter().map(|p| p.span).filter(|p| p.lo < p.hi) {
        let first = tokens.partition_point(|t| t.loc.lo < part.lo);
        let behind = tokens.partition_point(|t| t.loc.hi <= part.hi);
        let starts = tokens.get(first).is_some_and(|t| t.loc.lo == part.lo);
        let ends = behind > 0 && tokens[behind - 1].loc.hi == part.hi;
        if !starts || !ends {
            let joined = tokens[..first].last().filter(|t| t.loc.hi > part.lo).map(|t| &text[t.loc.lo..part.lo]);
            let sign = joined.filter(|before| before.chars().all(|c| c.is_ascii_punctuation() && c != '_'));
            return Err(BadPart::Joined { text: text[part.lo..part.hi].to_string(), sign: sign.map(str::to_string) });
        }
    }
    Ok(())
}

/// The first `unsafe` in the generated code `text` that the user did not write as code: it is outside of the user's `parts`,
/// or in one that is not found among the code of the declaration (the content of a text is data until the generator makes
/// it code).
pub(super) fn own_unsafe(text: &str, parts: &[UserPart]) -> Option<Span> {
    let is_user = |span: Span| parts.iter().any(|p| p.is_code && p.span.contains(span));
    parser::unsafe_code(text).into_iter().find(|&span| !is_user(span))
}

/// Where the user wrote the character at the offset `at` of the part `text`, in the request's module: in the argument of a
/// helper attribute with this content (the whole argument if the character cannot be found in it). `None` if the generator put the text together.
pub(super) fn place_of(request: &Request, source: &str, text: &str, at: usize) -> Option<Span> {
    let mut found = None;
    for argument in attributes(request.item).flat_map(|a| &a.args).chain(request.settings.iter().map(|a| &a.value)) {
        for_each_text(argument, &mut |content, span| {
            if found.is_none() && content == text.as_bytes() {
                let lo = offset_in_literal(source, span, text, at);
                found = Some(lo.map_or(span, |lo| Span::new(lo, lo + 1)));
            }
        });
    }
    found
}

/// Notes for each of the parts `user` of the code `text` where the user wrote it in `source`, the source of the request's
/// module: a type, default value or condition of the declaration, or the text of a helper attribute.
pub(super) fn locate(request: &Request, source: &str, text: &str, user: &mut [UserPart]) {
    // the first place of each text, and whether it is code there
    let mut written: FxHashMap<Vec<u8>, (Span, bool)> = FxHashMap::default();
    let fields = fields_of(request.item);
    let conditions = fields.iter().filter_map(|f| f.cond.as_ref());
    let values = fields.iter().filter_map(|f| f.default.as_ref()).chain(conditions).map(|e| e.span);
    for span in fields.iter().map(|f| f.ty.span).chain(values) {
        written.entry(source.as_bytes()[span.lo..span.hi].to_vec()).or_insert((span, true));
    }
    for argument in attributes(request.item).flat_map(|a| &a.args).chain(request.settings.iter().map(|a| &a.value)) {
        for_each_text(argument, &mut |content, span| {
            written.entry(content.to_vec()).or_insert((span, false));
        });
    }
    for part in user {
        if let Some(&(span, is_code)) = written.get(&text.as_bytes()[part.span.lo..part.span.hi]) {
            (part.written, part.is_code) = (Some(span), is_code);
        }
    }
}

/// The fields of the struct or enum `item`, of all its variants.
fn fields_of(item: &ast::Item) -> Vec<&ast::FieldDef> {
    match &item.kind {
        ItemKind::Struct(s) => s.fields.iter().collect(),
        ItemKind::Enum(e) => {
            let records = e.variants.iter().filter_map(|v| if let VariantKind::Record(fields) = &v.kind { Some(fields) } else { None });
            records.flatten().collect()
        }
        _ => Vec::new(),
    }
}

/// The attributes of the struct or enum `item` and of its fields and variants.
fn attributes(item: &ast::Item) -> impl Iterator<Item = &ast::Attribute> {
    let (fields, variants): (&[ast::FieldDef], &[ast::Variant]) = match &item.kind {
        ItemKind::Struct(s) => (&s.fields, &[]),
        ItemKind::Enum(e) => (&[], &e.variants),
        _ => (&[], &[]),
    };
    item.attrs.iter().chain(fields.iter().flat_map(|f| &f.attrs)).chain(variants.iter().flat_map(attributes_of_variant))
}

/// The attributes of the variant `v` and of its values.
fn attributes_of_variant(v: &ast::Variant) -> Vec<&ast::Attribute> {
    let values: Vec<_> = match &v.kind {
        VariantKind::Unit { .. } => Vec::new(),
        VariantKind::Tuple(values) => values.iter().flat_map(|p| &p.attrs).collect(),
        VariantKind::Record(fields) => fields.iter().flat_map(|f| &f.attrs).collect(),
    };
    v.attrs.iter().chain(values).collect()
}

/// Calls `f` with the content and the location of every text in the attribute argument `e`.
fn for_each_text(e: &ast::Expr, f: &mut impl FnMut(&[u8], Span)) {
    match &e.kind {
        ExprKind::Lit(Lit::Str(content)) => f(content, e.span),
        ExprKind::Paren(inner) | ExprKind::Some(inner) | ExprKind::Assign { value: inner, .. } => for_each_text(inner, f),
        ExprKind::List(items) => items.iter().for_each(|x| for_each_text(x, f)),
        _ => {}
    }
}

/// The place in `source` of the offset `at` of the content `text` of the string literal at `literal`; `None` for a raw
/// string or a text over several lines.
fn offset_in_literal(source: &str, literal: Span, text: &str, at: usize) -> Option<usize> {
    let written = source.get(literal.lo..literal.hi)?.strip_prefix('"')?.as_bytes();
    if written.starts_with(b"\"\"") && !text.is_empty() {
        return None;
    }
    let mut offset = 0;
    for _ in 0..at {
        offset += match written.get(offset..)? {
            [b'\\', b'x', ..] => 4,
            [b'\\', ..] => 2,
            _ => 1,
        };
    }
    (offset < written.len()).then_some(literal.lo + 1 + offset)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn part(lo: usize, hi: usize) -> UserPart {
        UserPart { span: Span::new(lo, hi), is_expr: true, written: None, is_code: false }
    }

    /// The part `text` in `x := $(..).y`.
    fn put(text: &str) -> Result<String, BadPart> {
        let (code, parts) = isolate(&format!("x := {text}.y"), &[part(5, 5 + text.len())])?;
        let span = parts[0].span;
        assert_eq!((&code[span.hi..], parts[0].is_expr), (".y", true));
        Ok(code[span.lo..span.hi].to_string())
    }

    #[test]
    fn names_types_and_expressions_are_parts() {
        for text in [
            "x", "a::b", "Vec[u8]", "[]mut T", "[&T]", "?[char]", "[u8; 4]", "f(1, \")\")", "\"a \\\" b\"", "r#\"a\"b\"#", "'\"'",
            "f\"{g(\"}\")}\"", "x.y[0]", "(a, b)",
        ] {
            assert_eq!(put(text).as_deref(), Ok(text));
        }
        // the operators around it do not take an expression apart
        for text in [
            "a + b", "-1", "a as u8", "(x) => x", "a else b", "if a { b } else { c }", "return 1", "&T", "*x", "A | B", "{ a := 1; a }",
            "{\n    a // b\n    c\n}",
        ] {
            assert_eq!(put(text), Ok(format!("({text})")));
        }
        // line breaks and comments around it have no effect on the code around it
        assert_eq!(put(" a // b").as_deref(), Ok("a"));
        assert_eq!(put("/* a */ b\n").as_deref(), Ok("b"));
        assert_eq!(put("a // b\n + c"), Ok(format!("(a{}+ c)", " ".repeat(7))));
    }

    #[test]
    fn incomplete_code_is_no_part() {
        for text in [
            "a, \"", "r#\"a\"", "f\"{a", "'a", "a /* b", "/* b", "/* /* */", "f(a", "a)", "a) + (b", "[a", "{ a", "a }", "a; b",
            "1; Cents u = -4", "a\nb", "a, b", "x := 1", "a +", "u32 a", "a /",
        ] {
            let bad = put(text);
            assert!(matches!(bad, Err(BadPart::Incomplete { .. })), "{text}: {bad:?}");
        }
        for text in ["", "  ", "// $", "/* a */"] {
            assert!(matches!(put(text), Err(BadPart::Empty { .. })), "{text}");
        }
    }

    #[test]
    fn unsafe_code_of_the_generator_is_found() {
        let body = |code: &str| format!("u0 f() {{ {code} }}");
        let own = |code: &str, parts: &[UserPart]| own_unsafe(&body(code), parts);
        for code in [
            "unsafe { g() }", "unsafe g()", "a := f\"{unsafe g()}\"", "a := f\"{f\"{unsafe { g() }}\"}\"", "h(f\"{b}{unsafe g():>8}\")",
            "a := (x) => f\"{((y) => unsafe g())(x)}\"", "a := f\"\"\"\n    {unsafe g()}\n    \"\"\"", "[u8; unsafe g()] a = b", "u8 a: a < unsafe g() = 1",
        ] {
            assert!(own(code, &[]).is_some(), "{code}");
        }
        assert!(own_unsafe("struct A(u8 a: a < unsafe g() = 1)", &[]).is_some());
        assert!(own_unsafe("unsafe u0 g() { }", &[]).is_some());
        assert_eq!(own("unsafely(\"unsafe\", f\"unsafe\") // unsafe", &[]), None);
        // `unsafe g()` in the hole is code of the user, or the content of one of the user's texts
        let code = "a := f\"{unsafe g()}\"";
        let lo = body(code).find("unsafe").unwrap();
        let user = |is_code| UserPart { is_code, ..part(lo, lo + "unsafe g()".len()) };
        assert_eq!(own(code, &[user(true)]), None);
        assert_eq!(own(code, &[user(false)]), Some(Span::new(lo, lo + "unsafe".len())));
    }

    #[test]
    fn parts_are_tokens_of_their_own() {
        let joined = |text: &str, lo, hi| matches!(isolate(text, &[part(lo, hi)]), Err(BadPart::Joined { .. }));
        assert!(joined("opt_a", 4, 5));
        assert!(joined("a_opt", 0, 1));
        // `r"..."` is a raw string
        assert!(joined("r\"a\"", 0, 1));
        // `/*` starts a comment, but `*a` is put in parentheses
        assert!(!joined("1 /*a", 3, 5));
        assert!(!joined("Set[a]", 4, 5));
        // `??` is one token
        assert!(matches!(isolate("??a x", &[part(1, 3)]), Err(BadPart::Joined { sign: Some(sign), .. }) if sign == "?"));
    }
}
