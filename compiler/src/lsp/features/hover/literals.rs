//! Hover on literals: the type and the value that the program sees. The value comes from the tokens of the file, the
//! type from the checked body, so a literal is also explained where there is none (in a sentence of the books). What
//! the source already says is left out: a plain number shows its type only.

use crate::datastructures::ir::hir::{Expr, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::FloatTy;
use crate::passes::lexer::{FHole, FPart, FloatSuffix, Token, TokenKind, lex};
use crate::utils::format_spec::{Align, FormatSpec, Radix};

use super::super::FileView;
use super::syntax::card;

/// How many characters of a text are shown.
const SHOWN_CHARS: usize = 300;

/// The longest text shown within the sentence.
const INLINE_CHARS: usize = 60;

const FORMATS: &str = "language-reference/src/expr/format.md#format-specifications";

/// What is at a position in or on a literal.
enum LiteralAt<'t> {
    /// a string, character, number or f-string
    Token(&'t Token),
    /// the braces of the hole of an f-string
    Hole(&'t FHole),
    /// the format of a hole, without the `:` before it
    Format(&'t FHole, Span),
}

/// The types of a literal, as far as the checked program tells them.
#[derive(Default)]
struct Types {
    /// the type of the literal
    own: Option<String>,
    /// the type it is converted to where it stands
    used_as: Option<String>,
}

impl FileView<'_> {
    /// The hover text of the literal at `offset`, with its span.
    pub(super) fn literal_at(&self, offset: usize, has_links: bool) -> Option<(String, Span)> {
        let source = &self.analysis.program.module(self.module).source;
        let (tokens, _) = lex(source);
        match literal_in(&tokens, source, offset)? {
            LiteralAt::Token(token) => Some((token_text(token, source, &self.literal_types(token.loc))?, token.loc)),
            LiteralAt::Hole(hole) => {
                let value = hole_value(hole)?;
                let ty = self.exprs_at(value).last().map(|e| format!(" of type `{}`", self.ty_text(e.ty)));
                let text = &source[value.lo..value.hi];
                let ty = ty.unwrap_or_default();
                Some((
                    format!("**`{{..}}`** · *hole of an f-string*\n\nWrites the value{ty} of `{text}` into the text."),
                    hole.span,
                ))
            }
            LiteralAt::Format(hole, span) => Some((format_text(&hole.spec, has_links), span)),
        }
    }

    /// The checked expressions written at exactly `span`, or the negated number there (`-5` is checked as a whole).
    fn exprs_at(&self, span: Span) -> Vec<&Expr> {
        let Some(at) = self.body_at(span.lo) else { return Vec::new() };
        let source = &self.analysis.program.module(self.module).source;
        let is_negated = |s: Span| s.hi == span.hi && source.get(s.lo..span.lo).is_some_and(|t| t.trim_end() == "-");
        let is_here = |e: &&Expr| e.span == span || (matches!(e.kind, ExprKind::Lit(_)) && is_negated(e.span));
        at.body.written_exprs().map(|(_, e)| e).filter(is_here).collect()
    }

    /// The type of the literal at `span`, and the one it is converted to: a conversion adds an expression, or for a
    /// text a second literal of the other type.
    fn literal_types(&self, span: Span) -> Types {
        let exprs = self.exprs_at(span);
        let mut literals = exprs.iter().filter(|e| matches!(e.kind, ExprKind::Lit(_) | ExprKind::Str(_)));
        let own = literals.next().map(|e| self.ty_text(e.ty));
        let converted = exprs.iter().rev().find(|e| matches!(e.kind, ExprKind::Coerce { .. })).or(literals.next_back());
        let used_as = converted.map(|e| self.ty_text(e.ty)).filter(|ty| Some(ty) != own.as_ref());
        Types { own, used_as }
    }
}

/// The hover text of `code` if it is a single literal that has something to explain without a program around it: a
/// text, a character, or a number written with a suffix, in another base, with `_` or with an exponent.
pub fn literal_hover(code: &str) -> Option<String> {
    let (tokens, errors) = lex(code);
    let [token, end] = tokens.as_slice() else { return None };
    let is_alone = errors.is_empty() && end.kind == TokenKind::Eof;
    let text = is_alone.then(|| token_text(token, code, &Types::default())).flatten()?;
    let is_plain = code.chars().all(|c| c.is_ascii_digit() || c == '.');
    (!is_plain).then_some(text)
}

/// The literal of `tokens` at `offset`; in the hole of an f-string, the one there.
fn literal_in<'t>(tokens: &'t [Token], source: &str, offset: usize) -> Option<LiteralAt<'t>> {
    let token = tokens.iter().find(|t| t.loc.lo <= offset && offset < t.loc.hi)?;
    let TokenKind::FStr(parts) = &token.kind else { return Some(LiteralAt::Token(token)) };
    let hole = parts.iter().find_map(|part| match part {
        FPart::Hole(hole) if hole.span.lo <= offset && offset < hole.span.hi => Some(hole),
        _ => None,
    });
    let Some(hole) = hole else { return Some(LiteralAt::Token(token)) };
    let value_end = hole.tokens.last().map_or(hole.span.hi, |eof| eof.loc.lo);
    if offset == hole.span.lo || offset + 1 == hole.span.hi {
        Some(LiteralAt::Hole(hole))
    } else if offset >= value_end && source[value_end..].starts_with(':') {
        Some(LiteralAt::Format(hole, Span::new(value_end + 1, hole.span.hi - 1)))
    } else {
        literal_in(&hole.tokens, source, offset)
    }
}

/// The span of the expression in `hole`.
fn hole_value(hole: &FHole) -> Option<Span> {
    let (_, value) = hole.tokens.split_last()?;
    Some(value.first()?.loc.to(value.last()?.loc))
}

/// The hover text of the literal `token` of `source`; `None` if it is none, or if there is nothing to say about it.
fn token_text(token: &Token, source: &str, types: &Types) -> Option<String> {
    let written = &source[token.loc.lo..token.loc.hi];
    let used_as = types.used_as.as_ref().map(|ty| format!(", used as `{ty}` here")).unwrap_or_default();
    let with_type = |ty: &str, text: String| format!("```oof\n{ty}\n```\n\n{text}");
    match &token.kind {
        TokenKind::Str(bytes) => {
            let ty = types.own.clone().unwrap_or_else(|| format!("&[char; {}]", bytes.len()));
            Some(with_type(&ty, format!("*string literal*, {}{used_as}{}", size(bytes), shown_text(bytes))))
        }
        TokenKind::FStr(parts) => Some(f_string_text(parts, source, &used_as)),
        TokenKind::Char(c) => {
            let name = control_name(*c).map(|n| format!("a {n}, ")).unwrap_or_default();
            Some(with_type("char", format!("*character literal*, {name}code {c} (`0x{c:02X}`, U+{c:04X})")))
        }
        TokenKind::Int { value, suffix } => {
            let default = [("i32", i32::MAX as u64), ("i64", i64::MAX as u64)].iter().find(|(_, max)| value <= max);
            let default = default.map_or("u64", |(ty, _)| ty);
            let digits = if suffix.is_some() { without_suffix(written) } else { written };
            number_text("integer literal", digits, &value.to_string(), suffix.is_some(), default, written, types)
        }
        TokenKind::Float { value, suffix } => {
            let is_f32 = *suffix == Some(FloatSuffix::F32) || types.own.as_deref() == Some("f32");
            let ty = if is_f32 { FloatTy::F32 } else { FloatTy::F64 };
            let shown = if is_f32 { shown_float(ty.round(*value) as f32) } else { shown_float(*value) };
            let digits = if suffix.is_some() { without_suffix(written) } else { written };
            number_text("floating point literal", digits, &shown, suffix.is_some(), "f64", written, types)
        }
        _ => None,
    }
}

/// The number `value` with the digits needed to read it back, with an exponent if it is very large or very small.
fn shown_float<F: std::fmt::Display + std::fmt::Debug + Into<f64> + Copy>(value: F) -> String {
    let size = value.into().abs();
    let is_usual = size == 0.0 || (1e-5..1e16).contains(&size);
    if is_usual { value.to_string() } else { format!("{value:?}") }
}

/// The number `written` without its type suffix (`7u64`, `1.5f32`).
fn without_suffix(written: &str) -> &str {
    const SUFFIXES: [&str; 12] = ["usize", "isize", "u16", "u32", "u64", "i16", "i32", "i64", "f32", "f64", "u8", "i8"];
    SUFFIXES.iter().find_map(|s| written.strip_suffix(s)).unwrap_or(written)
}

/// The hover text of a number: its type and where that comes from, and its value if `digits`, the number without its
/// suffix, writes it in another way. `default`: the type of the literal if its context asks for none.
fn number_text(
    kind: &str,
    digits: &str,
    value: &str,
    has_suffix: bool,
    default: &str,
    written: &str,
    types: &Types,
) -> Option<String> {
    let suffix = has_suffix.then(|| written[digits.len()..].to_string());
    let ty = types.own.clone().or(suffix);
    let origin = match &ty {
        Some(ty) if !has_suffix && ty == default => ", with the type of a literal where the context asks for no other",
        Some(_) if !has_suffix => ", with the type that the context asks for",
        _ => "",
    };
    let is_same = digits == value || digits.strip_suffix(".0") == Some(value);
    let value = if is_same { String::new() } else { format!(": {value}") };
    if ty.is_none() && value.is_empty() {
        return None;
    }
    let ty = ty.map(|ty| format!("```oof\n{ty}\n```\n\n")).unwrap_or_default();
    Some(format!("{ty}*{kind}*{value}{origin}"))
}

/// The hover text of an f-string: its text, with the holes as they are written.
fn f_string_text(parts: &[FPart], source: &str, used_as: &str) -> String {
    let mut bytes = Vec::new();
    let mut holes = 0usize;
    for part in parts {
        match part {
            FPart::Text(text) => bytes.extend(text),
            FPart::Hole(hole) => {
                holes += 1;
                bytes.extend(source[hole.span.lo..hole.span.hi].bytes());
            }
        }
    }
    let holes = match holes {
        0 => "without holes".to_string(),
        1 => "with the value of 1 hole".to_string(),
        n => format!("with the values of {n} holes"),
    };
    format!("*f-string*, a text {holes}{used_as}{}", shown_text(&bytes))
}

/// "3 bytes", "5 bytes, 4 characters".
fn size(bytes: &[u8]) -> String {
    let plural = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    let in_bytes = plural(bytes.len(), "byte");
    match std::str::from_utf8(bytes).map(|text| text.chars().count()) {
        Ok(chars) if chars != bytes.len() => format!("{in_bytes}, {}", plural(chars, "character")),
        _ => in_bytes,
    }
}

/// `: ` and the text `bytes` as the program sees it, with marks for invisible characters, which it explains. A long
/// text is cut.
fn shown_text(bytes: &[u8]) -> String {
    let mut shown = String::new();
    let mut marks: Vec<(String, String)> = Vec::new();
    let mut count = 0;
    for chunk in bytes.utf8_chunks() {
        let valid = chunk.valid().chars().map(Ok);
        for c in valid.chain(chunk.invalid().iter().map(Err)) {
            count += 1;
            if count > SHOWN_CHARS {
                continue;
            }
            let Some((mark, meaning)) = invisible(c) else {
                shown.extend(c);
                continue;
            };
            shown.push_str(&mark);
            if c == Ok('\n') {
                shown.push('\n');
            }
            if !marks.iter().any(|(m, _)| *m == mark) {
                marks.push((mark, meaning));
            }
        }
    }
    if bytes.is_empty() {
        return ": the empty text".into();
    }
    let cut =
        if count > SHOWN_CHARS { format!(" (the first {SHOWN_CHARS} of {count} characters)") } else { String::new() };
    let explained: Vec<String> = marks.iter().map(|(mark, meaning)| format!("`{mark}` is {meaning}")).collect();
    let explained = if marks.is_empty() { String::new() } else { format!("\n\n{}", explained.join(", ")) };
    format!("{cut}: {}{explained}", as_code(&shown))
}

/// `text` as Markdown code: within the sentence if it is short, otherwise as a block.
fn as_code(text: &str) -> String {
    let is_inline = text.chars().count() <= INLINE_CHARS && !text.contains(['`', '\n']) && text.trim() == text;
    if is_inline {
        return format!("`{text}`");
    }
    let mut fence = "```".to_string();
    while text.contains(&fence) {
        fence.push('`');
    }
    format!("\n\n{fence}text\n{text}\n{fence}")
}

/// The mark for a character that cannot be seen, or for a byte that is no character, and what it stands for.
fn invisible(c: Result<char, &u8>) -> Option<(String, String)> {
    let c = match c {
        Ok(c) => c,
        Err(byte) => return Some((format!("\\x{byte:02x}"), "a byte that is no UTF-8 text".into())),
    };
    let mark = match c {
        '\n' => '↵',
        '\t' => '⇥',
        '\x7f' => '␡',
        c if c.is_ascii_control() => char::from_u32(0x2400 + c as u32)?,
        // the spaces and direction marks of Unicode that look like a blank or like nothing
        '\u{80}'..='\u{a0}'
        | '\u{ad}'
        | '\u{2000}'..='\u{200f}'
        | '\u{2028}'..='\u{202f}'
        | '\u{2060}'..='\u{206f}'
        | '\u{3000}'
        | '\u{feff}' => {
            let code = format!("U+{:04X}", c as u32);
            return Some((format!("‹{code}›"), format!("the invisible character {code}")));
        }
        _ => return None,
    };
    let code = c as u8;
    let meaning =
        control_name(code).map_or_else(|| format!("the control character {code}"), |name| format!("a {name}"));
    Some((mark.to_string(), meaning))
}

/// The name of the control character `c` that an escape or a key writes.
fn control_name(c: u8) -> Option<&'static str> {
    Some(match c {
        0 => "zero byte",
        b'\t' => "tab",
        b'\n' => "line feed",
        b'\r' => "carriage return",
        0x1b => "escape character",
        b' ' => "space",
        _ => return None,
    })
}

/// The hover text of the format of a hole: what each part of it does.
fn format_text(spec: &FormatSpec, has_links: bool) -> String {
    let mut parts: Vec<String> = Vec::new();
    if spec.trace {
        parts.push("the error trace of the caught error, one place per line".into());
    }
    if spec.width > 0 {
        let align = match spec.align {
            Align::Auto => "numbers to the right, everything else to the left",
            Align::Left => "to the left",
            Align::Right => "to the right",
            Align::Center => "in the middle",
        };
        let fill = if spec.fill == b' ' { String::new() } else { format!(", filled up with `{}`", spec.fill as char) };
        parts.push(format!("at least {} bytes wide, {align}{fill}", spec.width));
    }
    if spec.zero {
        parts.push("numbers are filled up with zeros after the sign".into());
    }
    if let Some(precision) = spec.precision {
        parts.push(format!(
            "{precision} digits after the point of a floating point number, at most {precision} bytes of a text"
        ));
    }
    match spec.radix {
        Radix::Decimal => {}
        Radix::Hex => parts.push("a hexadecimal number".into()),
        Radix::HexUpper => parts.push("a hexadecimal number in upper case".into()),
        Radix::Octal => parts.push("an octal number".into()),
        Radix::Binary => parts.push("a binary number".into()),
    }
    if spec.alternate {
        parts.push("the alternate form: numbers with their prefix such as `0x`, enums with their name".into());
    }
    let list: Vec<String> = parts.iter().map(|part| format!("- {part}")).collect();
    card(&format!("**`:{}`** · *format of a hole*", spec.text()), &list.join("\n"), "", FORMATS, has_links)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hover(code: &str) -> String {
        literal_hover(code).unwrap_or_default()
    }

    #[test]
    fn texts_show_their_type_size_and_value() {
        assert_eq!(hover(r#""123""#), "```oof\n&[char; 3]\n```\n\n*string literal*, 3 bytes: `123`");
        assert_eq!(hover(r#""ä""#), "```oof\n&[char; 2]\n```\n\n*string literal*, 2 bytes, 1 character: `ä`");
        assert!(hover(r#""""#).ends_with("0 bytes: the empty text"), "{}", hover(r#""""#));
        assert!(hover(r#""a\tb\\\0""#).ends_with("5 bytes: `a⇥b\\␀`\n\n`⇥` is a tab, `␀` is a zero byte"));
        assert!(
            hover(r#""a\nb""#).ends_with(": \n\n```text\na↵\nb\n```\n\n`↵` is a line feed"),
            "{}",
            hover(r#""a\nb""#)
        );
        assert!(hover(r#""\xff""#).ends_with("1 byte: `\\xff`\n\n`\\xff` is a byte that is no UTF-8 text"));
        assert!(hover("\"a\u{200b}b\"").contains("a‹U+200B›b"));
        assert!(hover("\" a \"").contains("```text\n a \n```"), "blanks at the ends stay visible");
        assert!(hover("\"``` `\"").contains("````text\n"), "a fence longer than the ones in the text");
        let long = hover(&format!("\"{}\"", "ab".repeat(400)));
        assert!(long.contains("800 bytes (the first 300 of 800 characters)"), "{long}");
    }

    #[test]
    fn f_strings_show_their_text_with_the_holes() {
        assert_eq!(
            hover(r#"f"{{n}} is {n + 1}\t""#),
            "*f-string*, a text with the value of 1 hole: `{n} is {n + 1}⇥`\n\n`⇥` is a tab"
        );
    }

    #[test]
    fn characters_show_their_code() {
        assert_eq!(hover("'a'"), "```oof\nchar\n```\n\n*character literal*, code 97 (`0x61`, U+0061)");
        assert!(hover(r"'\n'").contains("a line feed, code 10 (`0x0A`, U+000A)"));
    }

    #[test]
    fn numbers_show_what_their_digits_do_not_say() {
        assert_eq!(hover("0xffu8"), "```oof\nu8\n```\n\n*integer literal*: 255");
        assert_eq!(hover("1_000_000"), "*integer literal*: 1000000");
        assert_eq!(hover("0b101"), "*integer literal*: 5");
        assert_eq!(hover("1e3"), "*floating point literal*: 1000");
        assert_eq!(hover("1.5f32"), "```oof\nf32\n```\n\n*floating point literal*");
        assert_eq!(hover("7u64"), "```oof\nu64\n```\n\n*integer literal*");
        for plain in ["7", "1.5", "name", "a + 1", "\"open"] {
            assert_eq!(literal_hover(plain), None, "{plain}");
        }
    }

    #[test]
    fn formats_are_explained_part_by_part() {
        let text = |spec: &str| format_text(&FormatSpec::parse(spec).unwrap(), false);
        assert!(
            text("*>8.2").contains("- at least 8 bytes wide, to the right, filled up with `*`\n- 2 digits"),
            "{}",
            text("*>8.2")
        );
        assert!(text("#x").contains("- a hexadecimal number\n- the alternate form"), "{}", text("#x"));
        assert!(text("trace").contains("error trace"));
    }
}
