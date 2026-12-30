//! The text literals of the lexer: strings and f-strings with their holes.

use super::{FHole, FPart, LexError, Lexer, TokenKind, utf8_len};
use crate::datastructures::span::Span;
use crate::utils::format_spec::FormatSpec;

/// How the lexing of a hole of an f-string ended.
enum HoleEnd {
    Hole(FHole),
    /// a hole with an error that leaves the rest of the f-string intact (no expression)
    Invalid,
    /// a hole that is not closed: the f-string is abandoned, lexing resumes after its most likely end
    Unclosed,
}

impl Lexer<'_> {
    pub(super) fn string(&mut self) {
        let lo = self.pos;
        self.pos += 1;
        let mut bytes = Vec::new();
        let mut valid = true;
        while let Some(c) = self.literal_char(b'"') {
            match c {
                Ok(b) => bytes.extend(b),
                Err(()) => valid = false,
            }
        }
        if self.peek(0) == Some(b'"') {
            self.pos += 1;
        } else {
            self.error("unterminated string literal", lo, self.pos, "close the string with `\"`");
            valid = false;
        }
        self.push(if valid { TokenKind::Str(bytes) } else { TokenKind::Error }, lo);
    }

    /// `f"..."`: text with the escapes of strings, `{{` and `}}` for braces, and holes `{expr}` / `{expr:spec}`.
    /// A malformed f-string becomes a single `Error` token that ends on its own line, so that the error is reported
    /// at the f-string and the parser resumes with the rest of the line.
    pub(super) fn fstring(&mut self) {
        let lo = self.pos;
        self.pos += 2;
        let mut parts = Vec::new();
        let mut text = Vec::new();
        let mut valid = true;
        loop {
            match (self.peek(0), self.peek(1)) {
                (None | Some(b'\n'), _) => {
                    self.error("unterminated f-string", lo, self.pos, "close the f-string with `\"` on the same line");
                    valid = false;
                    break;
                }
                (Some(b'"'), _) => {
                    self.pos += 1;
                    break;
                }
                (Some(b'{'), Some(b'{')) | (Some(b'}'), Some(b'}')) => {
                    text.push(self.src[self.pos]);
                    self.pos += 2;
                }
                (Some(b'}'), _) => {
                    let msg = "a single `}` in an f-string must be doubled";
                    let hint = "write `}}` for a brace, or `{` before the value to make it a hole";
                    self.error_in_fstring(msg, Span::new(self.pos, self.pos + 1), lo, hint);
                    self.pos += 1;
                    valid = false;
                }
                (Some(b'{'), _) => {
                    if !text.is_empty() {
                        parts.push(FPart::Text(std::mem::take(&mut text)));
                    }
                    match self.fstring_hole(lo) {
                        HoleEnd::Hole(hole) => parts.push(FPart::Hole(hole)),
                        HoleEnd::Invalid => valid = false,
                        HoleEnd::Unclosed => {
                            valid = false;
                            break;
                        }
                    }
                }
                _ => match self.literal_char(b'"') {
                    Some(Ok(bytes)) => text.extend(bytes),
                    Some(Err(())) => valid = false,
                    None => {}
                },
            }
        }
        if !text.is_empty() {
            parts.push(FPart::Text(text));
        }
        self.push(if valid { TokenKind::FStr(parts) } else { TokenKind::Error }, lo);
    }

    /// A hole of the f-string starting at `fstr_lo`, at its `{`: the tokens of the expression up to a `}` or `:`
    /// outside of brackets, then the format specification. The expression is ordinary code: it may contain string
    /// and char literals, f-strings and braces. A hole ends at the end of its line, and a `"` without a partner on
    /// the line is the end of the f-string. Inside a hole, `\"` stands for `"`: `\"..\"` is a string literal.
    fn fstring_hole(&mut self, fstr_lo: usize) -> HoleEnd {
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
                    if !self.escaped_string(fstr_lo) {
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
            return self.unclosed_hole(fstr_lo, lo, reported);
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
                return self.unclosed_hole(fstr_lo, lo, false);
            }
        }
        self.pos += 1;
        if empty {
            HoleEnd::Invalid
        } else {
            HoleEnd::Hole(FHole { tokens, spec, span: Span::new(lo, self.pos) })
        }
    }

    /// Reports the hole at `hole_lo` of the f-string at `fstr_lo` as not closed (unless an error inside it has been
    /// `reported` already) and moves to the most likely end of the f-string: after the last `"` on the line, or to
    /// the line break.
    fn unclosed_hole(&mut self, fstr_lo: usize, hole_lo: usize, reported: bool) -> HoleEnd {
        if !reported {
            let msg = "unterminated hole in an f-string";
            let hint = "close the hole with `}` on the same line, and close every string literal inside it with its \
                        own quote; inside a hole, a string is written as usual (`{f(\"s\")}`) or as `{f(\\\"s\\\")}`";
            self.error_in_fstring(msg, Span::new(hole_lo, hole_lo + 1), fstr_lo, hint);
        }
        let line = &self.src[hole_lo..];
        let line = &line[..line.iter().position(|c| *c == b'\n').unwrap_or(line.len())];
        self.pos = hole_lo + line.iter().rposition(|c| *c == b'"').map_or(line.len(), |i| i + 1);
        HoleEnd::Unclosed
    }

    /// `\"..\"` inside a hole of the f-string at `fstr_lo`: a string literal with the quotes escaped as in the
    /// f-string's text. Returns false (with an error recorded) if it is not closed by `\"` before a plain `"` or the
    /// end of the line.
    fn escaped_string(&mut self, fstr_lo: usize) -> bool {
        let lo = self.pos;
        self.pos += 2;
        let mut bytes = Vec::new();
        let mut valid = true;
        while (self.peek(0), self.peek(1)) != (Some(b'\\'), Some(b'"')) {
            match self.literal_char(b'"') {
                Some(Ok(b)) => bytes.extend(b),
                Some(Err(())) => valid = false,
                None => {
                    let msg = "unterminated string literal in a hole of an f-string";
                    let hint = "a string opened with `\\\"` inside a hole ends with `\\\"`; or write it with plain \
                                quotes: `{f(\"s\")}`";
                    self.error_in_fstring(msg, Span::new(lo, lo + 2), fstr_lo, hint);
                    self.push(TokenKind::Error, lo);
                    return false;
                }
            }
        }
        self.pos += 2;
        self.push(if valid { TokenKind::Str(bytes) } else { TokenKind::Error }, lo);
        true
    }

    /// Records an error at `loc` inside the f-string starting at `fstr_lo`, with the f-string's start labelled.
    fn error_in_fstring(&mut self, msg: &str, loc: Span, fstr_lo: usize, hint: &'static str) {
        let labels = vec![(Span::new(fstr_lo, fstr_lo + 2), "in the f-string that starts here".to_string())];
        self.errors.push(LexError { msg: msg.to_string(), loc, hint, labels });
    }

    /// Whether a `"` follows on the line from `at` on.
    fn quote_on_line(&self, at: usize) -> bool {
        self.src[at.min(self.src.len())..].iter().take_while(|c| **c != b'\n').any(|c| *c == b'"')
    }

    /// Reads one character of a char or string literal; returns `None` at the closing quote.
    pub(super) fn literal_char(&mut self, quote: u8) -> Option<Result<Vec<u8>, ()>> {
        let c = self.peek(0)?;
        if c == quote || c == b'\n' {
            return None;
        }
        if c != b'\\' {
            let len = utf8_len(c).min(self.src.len() - self.pos);
            let bytes = self.src[self.pos..self.pos + len].to_vec();
            self.pos += len;
            return Some(Ok(bytes));
        }

        let lo = self.pos;
        self.pos += 1;
        let escaped = match self.peek(0) {
            Some(b'n') => b'\n',
            Some(b'r') => b'\r',
            Some(b't') => b'\t',
            Some(b'0') => 0,
            Some(b'\\') => b'\\',
            Some(b'\'') => b'\'',
            Some(b'"') => b'"',
            Some(b'x') => {
                let hex = (self.peek(1), self.peek(2));
                match hex {
                    (Some(h), Some(l)) if h.is_ascii_hexdigit() && l.is_ascii_hexdigit() => {
                        self.pos += 3;
                        let value = u8::from_str_radix(std::str::from_utf8(&[h, l]).unwrap(), 16).unwrap();
                        return Some(Ok(vec![value]));
                    }
                    _ => {
                        self.pos += 1;
                        self.error(
                            "expected two hexadecimal digits after '\\x'",
                            lo,
                            self.pos,
                            "write two hexadecimal digits, e.g. `'\\x41'`",
                        );
                        return Some(Err(()));
                    }
                }
            }
            _ => {
                self.pos = (self.pos + 1).min(self.src.len());
                self.error(
                    "unknown escape sequence",
                    lo,
                    self.pos,
                    "the escapes are `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, `\\'`, `\\\"` and `\\xHH`",
                );
                return Some(Err(()));
            }
        };
        self.pos += 1;
        Some(Ok(vec![escaped]))
    }
}
