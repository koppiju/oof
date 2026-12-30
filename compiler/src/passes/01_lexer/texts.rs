//! The text literals of the lexer (`docs/language-reference/src/lexical/literals.md#string-literals`): strings
//! `".."`, raw strings `r".."` and f-strings `f".."` with their holes, on one line or over several lines (`""" .. """`).

use std::borrow::Cow;
use std::ops::Range;

use super::{FHole, FPart, LexError, Lexer, TokenKind, utf8_len};
use crate::datastructures::span::Span;
use crate::utils::format_spec::FormatSpec;

/// The quotes of a text over several lines.
const TRIPLE: &str = "\"\"\"";

/// How many wrongly indented lines of a text are labelled besides the first one.
const MORE_LINES: usize = 2;

/// How the lexing of a hole of an f-string ended.
enum HoleEnd {
    Hole(FHole),
    /// a hole with an error that leaves the rest of the f-string intact (no expression)
    Invalid,
    /// a hole that is not closed: the f-string is abandoned, lexing resumes after its most likely end
    Unclosed,
}

/// What the letter before the opening quotes says about the content.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Prefix {
    /// `".."`: with escapes
    None,
    /// `r".."`: a backslash is an ordinary character
    Raw,
    /// `f".."`: with escapes and holes
    Format,
}

/// The start of a text literal.
#[derive(Clone, Copy)]
pub(super) struct TextStart {
    /// the position of its first character
    lo: usize,
    prefix: Prefix,
    /// the number of `#` before the opening and after the closing quotes (raw texts only)
    hashes: usize,
    /// whether it is a text over several lines, in `"""`
    multi_line: bool,
}

impl TextStart {
    fn quotes(&self) -> &'static str {
        if self.multi_line { TRIPLE } else { "\"" }
    }

    /// The prefix and the opening quotes.
    fn opening(&self) -> Span {
        let prefix = usize::from(self.prefix != Prefix::None) + self.hashes;
        Span::new(self.lo, self.lo + prefix + self.quotes().len())
    }

    /// What ends the text.
    fn closing(&self) -> String {
        format!("{}{}", self.quotes(), "#".repeat(self.hashes))
    }

    fn name(&self) -> &'static str {
        match self.prefix {
            Prefix::None => "string literal",
            Prefix::Raw => "raw string literal",
            Prefix::Format => "f-string",
        }
    }

    /// The label at the opening quotes for an error inside the text.
    fn label(&self) -> (Span, String) {
        (self.opening(), format!("in the {} that starts here", self.name()))
    }
}

/// The content of a text literal, as far as it is lexed.
struct Content {
    /// the parts before `text` (f-strings only)
    parts: Vec<FPart>,
    text: Vec<u8>,
    /// no error was found in the literal
    valid: bool,
}

impl Content {
    fn new() -> Content {
        Content { parts: Vec::new(), text: Vec::new(), valid: true }
    }

    /// Ends the current run of text, before a hole or at the end.
    fn end_text(&mut self) {
        if !self.text.is_empty() {
            self.parts.push(FPart::Text(std::mem::take(&mut self.text)));
        }
    }

    fn into_token(mut self, prefix: Prefix) -> TokenKind {
        if !self.valid {
            return TokenKind::Error;
        }
        if prefix != Prefix::Format {
            return TokenKind::Str(self.text);
        }
        self.end_text();
        TokenKind::FStr(self.parts)
    }
}

impl Lexer<'_> {
    /// The text literal that starts at the current position, if one does: a quote, `f` directly before a quote, or `r`
    /// directly before a quote or `#` and a quote. Everywhere else `f` and `r` start ordinary names.
    pub(super) fn text_start(&self) -> Option<TextStart> {
        let rest = &self.src[self.pos..];
        let (prefix, hashes) = match rest {
            [b'"', ..] => (Prefix::None, 0),
            [b'f', b'"', ..] => (Prefix::Format, 0),
            [b'r', after @ ..] => (Prefix::Raw, after.iter().take_while(|c| **c == b'#').count()),
            _ => return None,
        };
        let quotes = &rest[usize::from(prefix != Prefix::None) + hashes..];
        if quotes.first() != Some(&b'"') {
            return None;
        }
        // in a raw text with `#`, `"""` followed by text are quotes that belong to it: `r#"""#` is `"`
        let line_ends = |at: usize| is_blank(&self.src[at..self.line_end(at)]);
        let after_triple = self.src.len() - quotes.len() + TRIPLE.len();
        let multi_line = quotes.starts_with(TRIPLE.as_bytes()) && (hashes == 0 || line_ends(after_triple));
        Some(TextStart { lo: self.pos, prefix, hashes, multi_line })
    }

    /// Lexes the text literal `start` at the current position. A malformed one becomes a single `Error` token, so that
    /// the error is reported at the literal and the parser resumes after it: a text on one line ends on its line.
    pub(super) fn text(&mut self, start: TextStart) {
        self.pos = start.opening().hi;
        let mut content = Content::new();
        if start.multi_line {
            self.lines_of_text(&start, &mut content);
        } else {
            self.text_on_one_line(&start, &mut content);
        }
        self.push(content.into_token(start.prefix), start.lo);
    }

    /// The content of the text `start` on one line, and its closing quote.
    fn text_on_one_line(&mut self, start: &TextStart, out: &mut Content) {
        let is_closed = if start.prefix == Prefix::Raw {
            let line = &self.src[self.pos..self.line_end(self.pos)];
            let len = find(line, start.closing().as_bytes());
            out.text.extend_from_slice(&line[..len.unwrap_or(line.len())]);
            self.pos += len.unwrap_or(line.len());
            len.is_some()
        } else {
            if !self.content(start, None, out) {
                // the hole that is not closed is reported already
                return;
            }
            self.peek(0) == Some(b'"')
        };
        if is_closed {
            self.pos += start.closing().len();
            return;
        }
        out.valid = false;
        let prefix = &self.text_at(start.opening())[..start.opening().hi - start.lo - 1];
        let hint = format!(
            "close it with `{}` on the same line; a text over several lines starts with `{prefix}{TRIPLE}` at the end of \
             a line and ends with `{TRIPLE}{}` on a line of its own",
            start.closing(),
            "#".repeat(start.hashes),
        );
        let labels = self.quotes_without_hashes(start, start.opening().hi..self.pos);
        self.error_with_labels(format!("unterminated {}", start.name()), Span::new(start.lo, self.pos), hint, labels);
    }

    /// The content of the text `start` over several lines, from the line after the opening quotes to the closing quotes:
    /// the indentation of the closing quotes is removed from every line, and the lines are joined with `\n`.
    fn lines_of_text(&mut self, start: &TextStart, out: &mut Content) {
        if self.text_after_opening(start, out) {
            return;
        }
        let body = self.next_line(self.pos);
        let closing = start.closing();
        let Some(closing_lo) = self.closing_quotes(start, self.pos..self.src.len()) else {
            out.valid = false;
            self.pos = self.src.len();
            let mut labels = self.quotes_without_hashes(start, body..self.src.len());
            labels.truncate(1);
            let hint = format!("end the text with `{closing}` on a line of its own");
            self.error_with_labels(format!("unterminated {}", start.name()), start.opening(), hint, labels);
            return;
        };
        let closing_span = Span::new(closing_lo, closing_lo + closing.len());
        let last_line = self.src[..closing_lo].iter().rposition(|c| *c == b'\n').map_or(0, |i| i + 1);
        let indentation = last_line..closing_lo;
        if !is_blank(&self.src[indentation.clone()]) {
            out.valid = false;
            self.pos = closing_span.hi;
            let as_text = match start.prefix {
                Prefix::Raw => format!(
                    "write one `#` more before the opening and after the closing quotes: `r{0}{TRIPLE}` .. `{TRIPLE}{0}`",
                    "#".repeat(start.hashes + 1)
                ),
                _ => format!("write `\\{TRIPLE}`"),
            };
            let hint = format!(
                "move them to a line of their own (their indentation is removed from every line of the text); if they \
                 belong to the text, {as_text}"
            );
            let msg = "the closing quotes of a text over several lines must be the first characters of their line";
            self.error_with_labels(msg, closing_span, hint, vec![start.label()]);
            return;
        }
        let mut wrong = Vec::new();
        let mut line = body;
        while line < last_line {
            if line > body {
                out.text.push(b'\n');
            }
            let hi = self.line_end(line);
            match self.indentation_len(line..hi, indentation.clone()) {
                Ok(len) => {
                    self.pos = line + len;
                    self.content(start, Some(hi), out);
                }
                Err(e) => wrong.push(e),
            }
            line = self.next_line(hi);
        }
        self.pos = closing_span.hi;
        self.report_indentation(&wrong, closing_span, out);
    }

    /// Reports text on the line of the opening quotes of the text `start` over several lines. Returns true if the
    /// closing quotes follow on the same line; the literal then ends there.
    fn text_after_opening(&mut self, start: &TextStart, out: &mut Content) -> bool {
        let line = self.pos..self.line_end(self.pos);
        let rest = &self.src[line.clone()];
        if is_blank(rest) {
            return false;
        }
        out.valid = false;
        let blanks = blanks_len(rest);
        let closing = self.closing_quotes(start, line.clone());
        let end = closing.map_or(line.start + rest.trim_ascii_end().len(), |lo| lo + start.closing().len());
        self.pos = closing.map_or(line.end, |_| end);
        let hint = match closing {
            Some(_) => "write a text on one line with single quotes, `\"..\"`, or start it on the next line".to_string(),
            None => "move this to the next line".to_string(),
        };
        let msg = format!("a text over several lines starts on the line after its opening `{TRIPLE}`");
        let label = (start.opening(), "nothing may follow these quotes on their line".to_string());
        self.error_with_labels(msg, Span::new(line.start + blanks, end), hint, vec![label]);
        closing.is_some()
    }

    /// The position of the closing quotes of the text `start` in `range`. An escaped quote does not count.
    fn closing_quotes(&self, start: &TextStart, range: Range<usize>) -> Option<usize> {
        let text = &self.src[range.clone()];
        let closing = start.closing();
        if start.prefix == Prefix::Raw {
            return find(text, closing.as_bytes()).map(|i| range.start + i);
        }
        let mut i = 0;
        loop {
            i += text.get(i..)?.iter().position(|c| matches!(c, b'"' | b'\\'))?;
            match text[i] {
                b'\\' => i += 2,
                _ if text[i..].starts_with(closing.as_bytes()) => return Some(range.start + i),
                _ => i += 1,
            }
        }
    }

    /// The length of the indentation `expected` (that of the closing quotes) at the start of `line`; all blanks of a
    /// line without anything else, if there are fewer. `Err` with the wrong part of the line, and whether it has other
    /// blanks (rather than too few).
    fn indentation_len(&self, line: Range<usize>, expected: Range<usize>) -> Result<usize, (Span, bool)> {
        let (text, expected) = (&self.src[line.clone()], &self.src[expected]);
        if text.starts_with(expected) {
            return Ok(expected.len());
        }
        let blanks = blanks_len(text);
        if expected.starts_with(&text[..blanks]) {
            let is_empty = blanks == text.len();
            return if is_empty { Ok(blanks) } else { Err((Span::new(line.start + blanks, line.end), false)) };
        }
        Err((Span::new(line.start, line.start + blanks), true))
    }

    /// Reports the lines `wrong` (see [`Lexer::indentation_len`]) of a text with the closing quotes at `closing`.
    fn report_indentation(&mut self, wrong: &[(Span, bool)], closing: Span, out: &mut Content) {
        let Some(((first, other_blanks), more)) = wrong.split_first() else { return };
        out.valid = false;
        let (msg, hint) = if *other_blanks {
            (
                "this line is indented with other blanks than the closing quotes of the text",
                "use the same spaces and tabs, in the same order, before the closing quotes and before every line",
            )
        } else {
            (
                "this line is indented less than the closing quotes of the text",
                "indent the line at least as far as the closing quotes, or move the closing quotes to the left",
            )
        };
        let why = "the indentation of these quotes is removed from every line of the text".to_string();
        let more = more.iter().take(MORE_LINES).map(|(line, _)| (*line, "this line as well".to_string()));
        let labels = std::iter::once((closing, why)).chain(more).collect();
        self.error_with_labels(msg, *first, hint, labels);
    }

    /// The labels for the quotes in `range` that would end the raw text `start` if as many `#` followed as before its
    /// opening quotes: the first two.
    fn quotes_without_hashes(&self, start: &TextStart, range: Range<usize>) -> Vec<(Span, String)> {
        if start.hashes == 0 {
            return Vec::new();
        }
        let quotes = start.quotes();
        let is_quotes = |i: &usize| self.src[*i..].starts_with(quotes.as_bytes());
        let label = |i| (Span::new(i, i + quotes.len()), format!("the text would end here with `{}`", start.closing()));
        range.filter(is_quotes).take(2).map(label).collect()
    }

    /// Adds the content of the text `start` from the current position on to `out`: up to `line_end` in a text over
    /// several lines, otherwise (`None`) up to the closing quote or the end of the line. Returns false if a hole is not
    /// closed.
    fn content(&mut self, start: &TextStart, line_end: Option<usize>, out: &mut Content) -> bool {
        let limit = line_end.unwrap_or(self.src.len());
        let is_ordinary = |c: u8| match c {
            b'\\' => start.prefix == Prefix::Raw,
            b'{' | b'}' => start.prefix != Prefix::Format,
            b'"' | b'\n' => line_end.is_some(),
            _ => true,
        };
        while self.pos < limit {
            let run = &self.src[self.pos..limit];
            let len = run.iter().position(|c| !is_ordinary(*c)).unwrap_or(run.len());
            out.text.extend_from_slice(&run[..len]);
            self.pos += len;
            match self.peek(0).filter(|_| self.pos < limit) {
                Some(b'\\') => out.valid &= self.escape(Some(start), &mut out.text),
                Some(b'{' | b'}') => {
                    if !self.brace(start, out) {
                        return false;
                    }
                }
                _ => return true,
            }
        }
        true
    }

    /// A brace in the f-string `start`: a doubled one stands for itself, `{` starts a hole. Returns false if the hole is
    /// not closed.
    fn brace(&mut self, start: &TextStart, out: &mut Content) -> bool {
        let brace = self.src[self.pos];
        if self.peek(1) == Some(brace) {
            out.text.push(brace);
            self.pos += 2;
            return true;
        }
        if brace == b'}' {
            let hint = "write `}}` for a brace, or `{` before the value to make it a hole";
            let at = Span::new(self.pos, self.pos + 1);
            self.error_with_labels("a single `}` in an f-string must be doubled", at, hint, vec![start.label()]);
            self.pos += 1;
            out.valid = false;
            return true;
        }
        out.end_text();
        let end = self.hole(start);
        out.valid &= matches!(end, HoleEnd::Hole(_));
        let is_closed = !matches!(end, HoleEnd::Unclosed);
        if let HoleEnd::Hole(hole) = end {
            out.parts.push(FPart::Hole(hole));
        }
        is_closed
    }

    /// A hole of the f-string `start`, at its `{`: the tokens of the expression up to a `}` or `:`
    /// outside of brackets, then the format specification. The expression is ordinary code: it may contain string
    /// and char literals, f-strings and braces. A hole ends at the end of its line, and a `"` without a partner on
    /// the line is the end of the f-string. Inside a hole, `\"` stands for `"`: `\"..\"` is a string literal.
    fn hole(&mut self, start: &TextStart) -> HoleEnd {
        let lo = self.pos;
        self.pos += 1;
        let outer = std::mem::take(&mut self.tokens);
        let outer_newline = std::mem::replace(&mut self.newline, false);
        let mut depth = 0u32;
        let mut reported = false;
        let end = loop {
            if !self.skip_trivia_in_line() {
                break None;
            }
            match (self.peek(0), self.peek(1)) {
                (None | Some(b'\n'), _) => break None,
                (Some(b'\\'), Some(b'"')) => {
                    if !self.escaped_string(start) {
                        reported = true;
                        break None;
                    }
                }
                // a quote without a partner on the line ends the f-string: the hole was not closed
                (Some(b'"'), _) if !self.quote_on_line(self.pos + 1) => break None,
                (Some(b'}'), _) if depth == 0 => break Some(b'}'),
                // `::` and `:=` belong to the expression
                (Some(b':'), next) if depth == 0 && !matches!(next, Some(b':' | b'=')) => break Some(b':'),
                (Some(c), _) => {
                    if let Some(inner) = self.text_start().filter(|t| t.multi_line) {
                        let msg = "a text over several lines cannot stand in a hole of an f-string, which ends on its line";
                        let hint = "give the text a name in a line before the f-string, and write the name into the hole";
                        self.error_with_labels(msg, inner.opening(), hint, vec![start.label()]);
                        reported = true;
                        break None;
                    }
                    match c {
                        b'(' | b'[' | b'{' => depth += 1,
                        b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                        _ => {}
                    }
                    self.token(c);
                }
            }
        };
        self.push(TokenKind::Eof, self.pos);
        let mut tokens = std::mem::replace(&mut self.tokens, outer);
        self.newline = outer_newline;
        let Some(end) = end else {
            return self.unclosed_hole(start, lo, reported);
        };
        let empty = tokens.len() == 1;
        if empty {
            let hint = "write the value between the braces (`{x}`), or `{{` for a brace";
            self.error("a hole in an f-string needs an expression", lo, self.pos + 1, hint);
        }
        tokens.last_mut().expect("the hole's Eof").loc = Span::new(self.pos, self.pos);
        let mut spec = FormatSpec::default();
        if end == b':' {
            self.pos += 1;
            let spec_lo = self.pos;
            while self.peek(0).is_some_and(|c| c != b'}' && c != b'\n' && c != b'"') {
                self.pos += 1;
            }
            let text = String::from_utf8_lossy(&self.src[spec_lo..self.pos]).into_owned();
            match FormatSpec::parse(&text) {
                Ok(s) => spec = s,
                Err(msg) => {
                    let hint = "write `[[fill]align][0][width][.precision][x|X|o|b]`, e.g. `{x:>8}`, `{x:.2}` or `{x:08x}`";
                    let msg = format!("invalid format specification: {msg}");
                    self.error(msg, spec_lo, self.pos, hint);
                }
            }
            if self.peek(0) != Some(b'}') {
                return self.unclosed_hole(start, lo, false);
            }
        }
        self.pos += 1;
        if empty {
            HoleEnd::Invalid
        } else {
            HoleEnd::Hole(FHole { tokens, spec, span: Span::new(lo, self.pos) })
        }
    }

    /// Reports the hole at `hole_lo` of the f-string `start` as not closed (unless an error inside it has been
    /// `reported` already) and moves to the most likely end of the f-string: after the last `"` on the line, or to
    /// the line break. An f-string over several lines goes on after the line.
    fn unclosed_hole(&mut self, start: &TextStart, hole_lo: usize, reported: bool) -> HoleEnd {
        if !reported {
            let msg = "unterminated hole in an f-string";
            let hint = "close the hole with `}` on the same line, and close every string literal inside it with its \
                        own quote; inside a hole, a string is written as usual (`{f(\"s\")}`) or as `{f(\\\"s\\\")}`";
            self.error_with_labels(msg, Span::new(hole_lo, hole_lo + 1), hint, vec![start.label()]);
        }
        let line = &self.src[hole_lo..self.line_end(hole_lo)];
        let last_quote = line.iter().rposition(|c| *c == b'"').filter(|_| !start.multi_line);
        self.pos = hole_lo + last_quote.map_or(line.len(), |i| i + 1);
        HoleEnd::Unclosed
    }

    /// `\"..\"` inside a hole of the f-string `start`: a string literal with the quotes escaped as in the
    /// f-string's text. Returns false (with an error recorded) if it is not closed by `\"` before a plain `"` or the
    /// end of the line.
    fn escaped_string(&mut self, start: &TextStart) -> bool {
        let lo = self.pos;
        self.pos += 2;
        let mut bytes = Vec::new();
        let mut valid = true;
        loop {
            match (self.peek(0), self.peek(1)) {
                (Some(b'\\'), Some(b'"')) => break,
                (Some(b'\\'), _) => valid &= self.escape(None, &mut bytes),
                (None | Some(b'"' | b'\n'), _) => {
                    let msg = "unterminated string literal in a hole of an f-string";
                    let hint = "a string opened with `\\\"` inside a hole ends with `\\\"`; or write it with plain \
                                quotes: `{f(\"s\")}`";
                    self.error_with_labels(msg, Span::new(lo, lo + 2), hint, vec![start.label()]);
                    self.push(TokenKind::Error, lo);
                    return false;
                }
                (Some(c), _) => {
                    bytes.push(c);
                    self.pos += 1;
                }
            }
        }
        self.pos += 2;
        self.push(if valid { TokenKind::Str(bytes) } else { TokenKind::Error }, lo);
        true
    }

    /// Adds the byte that the escape at the current position stands for to `out`. Returns false for an invalid escape,
    /// which is reported, except for a backslash at the end of the line in a literal that must be closed on the line
    /// (that error follows). `text`: the text literal around it, if it is not a character or in a hole.
    pub(super) fn escape(&mut self, text: Option<&TextStart>, out: &mut Vec<u8>) -> bool {
        let lo = self.pos;
        self.pos += 1;
        let in_lines = text.filter(|t| t.multi_line);
        let labels: Vec<_> = in_lines.map(TextStart::label).into_iter().collect();
        if self.pos == self.line_end(lo) {
            if in_lines.is_some() {
                let msg = "a backslash at the end of a line is no escape: every line break belongs to the text";
                self.error_with_labels(msg, Span::new(lo, self.pos), "write `\\\\` for a backslash", labels);
            }
            return false;
        }
        let c = self.src[self.pos];
        let escaped = match c {
            b'n' => b'\n',
            b'r' => b'\r',
            b't' => b'\t',
            b'0' => 0,
            b'\\' | b'\'' | b'"' => c,
            b'x' => {
                let digit = |c: Option<u8>| c.and_then(|c| (c as char).to_digit(16));
                let (Some(high), Some(low)) = (digit(self.peek(1)), digit(self.peek(2))) else {
                    self.pos += 1;
                    let msg = "expected two hexadecimal digits after '\\x'";
                    let hint = "write two hexadecimal digits, e.g. `'\\x41'`";
                    self.error_with_labels(msg, Span::new(lo, self.pos), hint, labels);
                    return false;
                };
                self.pos += 2;
                (high * 16 + low) as u8
            }
            _ => {
                self.pos = (self.pos + utf8_len(c)).min(self.src.len());
                let span = Span::new(lo, self.pos);
                let hint = self.unknown_escape_hint(span, text);
                self.error_with_labels("unknown escape sequence", span, hint, labels);
                return false;
            }
        };
        self.pos += 1;
        out.push(escaped);
        true
    }

    /// How to write the backslash of the unknown escape at `span` in the literal `text` (see [`Lexer::escape`]).
    fn unknown_escape_hint(&self, span: Span, text: Option<&TextStart>) -> String {
        let written = self.text_at(span);
        let escapes = "the escapes are `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\'`, `\\\"` and `\\xHH`";
        match text {
            Some(TextStart { prefix: Prefix::None, multi_line, .. }) => {
                let quotes = if *multi_line { TRIPLE } else { "\"" };
                let raw = if *multi_line { format!("r{quotes}") } else { format!("r{quotes}{written}{quotes}") };
                format!(
                    "write `\\{written}` for a backslash, or a raw text, in which it is an ordinary character: `{raw}`; \
                     {escapes}"
                )
            }
            Some(_) => format!("write `\\{written}` for a backslash; {escapes}"),
            None => escapes.to_string(),
        }
    }

    /// Whether a `"` follows on the line from `at` on.
    fn quote_on_line(&self, at: usize) -> bool {
        self.src[at..self.line_end(at)].contains(&b'"')
    }

    /// Records an error at `loc` with secondary locations.
    fn error_with_labels(
        &mut self,
        msg: impl Into<String>,
        loc: Span,
        hint: impl Into<Cow<'static, str>>,
        labels: Vec<(Span, String)>,
    ) {
        self.errors.push(LexError { msg: msg.into(), loc, hint: hint.into(), labels });
    }

    /// The source text at `span`.
    fn text_at(&self, span: Span) -> String {
        String::from_utf8_lossy(&self.src[span.lo..span.hi]).into_owned()
    }

    /// The end of the line at `at`: the position of its line break (`\n` or `\r\n`), or the end of the source.
    fn line_end(&self, at: usize) -> usize {
        let rest = &self.src[at..];
        match rest.iter().position(|c| *c == b'\n') {
            Some(i) if i > 0 && rest[i - 1] == b'\r' => at + i - 1,
            Some(i) => at + i,
            None => self.src.len(),
        }
    }

    /// The start of the line after the one at `at` (the end of the source after the last line).
    fn next_line(&self, at: usize) -> usize {
        self.src[at..].iter().position(|c| *c == b'\n').map_or(self.src.len(), |i| at + i + 1)
    }
}

/// The number of spaces and tabs at the start of `text`.
fn blanks_len(text: &[u8]) -> usize {
    text.iter().take_while(|c| matches!(c, b' ' | b'\t')).count()
}

fn is_blank(text: &[u8]) -> bool {
    blanks_len(text) == text.len()
}

/// The position of `what` in `text`.
fn find(text: &[u8], what: &[u8]) -> Option<usize> {
    text.windows(what.len()).position(|w| w == what)
}
