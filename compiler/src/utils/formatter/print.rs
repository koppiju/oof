//! The printer: turns a [`Doc`] into text, indenting every line by the brackets open at its start ([`print`]).
//!
//! A line is indented one level deeper than the line that opened the innermost bracket still open at its start;
//! brackets opened on the same line count once (`f(g(` indents the next line by one level). A line starting with a
//! closing bracket is indented like the line of its partner. A line that continues an expression where line breaks
//! are significant (after a trailing `=`, `=>`, `&&`, ... or before a leading `.`, `&&`, ...) is indented one more
//! level. Own-line comments are indented like the code inside the innermost bracket.

use crate::passes::lexer::Punct;

use super::Config;
use super::doc::{Doc, Tok, is_closer, is_opener};
use super::spacing::spaced;
use super::trivia::Comment;

/// The text of a document and, for each token, the index of the line it was printed on.
pub struct Printed {
    pub text: String,
    /// the line of each token (the end-of-file token: the last line)
    pub tok_lines: Vec<usize>,
    /// the width of each line, in characters
    pub widths: Vec<usize>,
}

/// An open bracket during printing.
struct Frame {
    /// the indentation level of the line that opened it
    line_level: usize,
}

/// What was printed last on the current line.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Last {
    Nothing,
    Token(usize),
    Comment { line: bool },
}

struct Printer<'d> {
    doc: &'d Doc,
    config: &'d Config,
    out: String,
    frames: Vec<Frame>,
    /// the indentation level of the current line
    level: usize,
    last: Last,
    /// the last token printed (also on an earlier line)
    last_tok: Option<usize>,
    tok_lines: Vec<usize>,
    widths: Vec<usize>,
    line_start: usize,
}

/// Prints `doc` with the indentation width of `config`.
pub fn print(doc: &Doc, config: &Config) -> Printed {
    let mut p = Printer {
        doc,
        config,
        out: String::new(),
        frames: Vec::new(),
        level: 0,
        last: Last::Nothing,
        last_tok: None,
        tok_lines: Vec::with_capacity(doc.toks.len()),
        widths: Vec::new(),
        line_start: 0,
    };
    for i in 0..doc.eof() {
        p.token(i);
    }
    for c in &doc.toks[doc.eof()].leading {
        p.leading_comment(c);
    }
    p.tok_lines.push(p.widths.len());
    if !p.at_line_start() {
        p.end_line();
    }
    Printed { text: p.out, tok_lines: p.tok_lines, widths: p.widths }
}

impl Printer<'_> {
    /// Prints the token at `i` with its comments.
    fn token(&mut self, i: usize) {
        let tok = &self.doc.toks[i];
        for c in &tok.leading {
            self.leading_comment(c);
        }
        if self.last != Last::Nothing && (tok.newlines > 0 || self.last == (Last::Comment { line: true })) {
            self.new_lines(tok.newlines.max(1));
        }
        if self.at_line_start() {
            self.level = self.line_level(i);
            self.indent(self.level);
        } else if self.space_before(i) {
            self.out.push(' ');
        }
        self.tok_lines.push(self.widths.len());
        self.text(&tok.text);
        self.enter(i, tok);
        self.last = Last::Token(i);
        self.last_tok = Some(i);
        for c in &tok.trailing {
            self.trailing_comment(c);
        }
    }

    /// Prints the text of a token. A text literal over several lines stays exactly as it is, its indentation included:
    /// the lines belong to the text.
    fn text(&mut self, text: &str) {
        let mut lines = text.split('\n');
        self.out.push_str(lines.next().unwrap_or_default());
        for line in lines {
            self.widths.push(self.out[self.line_start..].chars().count());
            self.out.push('\n');
            self.line_start = self.out.len();
            self.out.push_str(line);
        }
    }

    /// Opens or closes the bracket at `i`.
    fn enter(&mut self, i: usize, tok: &Tok) {
        match tok.punct() {
            Some(p) if is_opener(p) => self.frames.push(Frame { line_level: self.level }),
            Some(p) if is_closer(p) && self.doc.partner(i).is_some() => {
                self.frames.pop();
            }
            _ => {}
        }
    }

    /// Whether a space separates the token at `i` from what precedes it on the line.
    fn space_before(&self, i: usize) -> bool {
        match self.last {
            Last::Token(prev) => spaced(self.doc, prev, i),
            _ => self.doc.toks[i].spaced,
        }
    }

    /// A comment on the lines before a token.
    fn leading_comment(&mut self, c: &Comment) {
        if self.last != Last::Nothing && (c.newlines_before > 0 || self.last == (Last::Comment { line: true })) {
            self.new_lines(c.newlines_before.max(1));
        }
        if self.at_line_start() {
            self.indent(self.content_level());
        } else if c.spaces_before > 0 {
            self.out.push(' ');
        }
        self.out.push_str(&c.text);
        self.last = Last::Comment { line: c.is_line_comment() };
    }

    /// A comment after a token on its line: a line comment keeps its distance (aligned comments stay aligned), a
    /// block comment gets one space if it had any.
    fn trailing_comment(&mut self, c: &Comment) {
        let spaces = if c.is_line_comment() { c.spaces_before.max(1) } else { c.spaces_before.min(1) };
        self.out.extend(std::iter::repeat_n(' ', spaces));
        self.out.push_str(&c.text);
        self.last = Last::Comment { line: c.is_line_comment() };
    }

    fn at_line_start(&self) -> bool {
        self.out.len() == self.line_start
    }

    /// Ends the current line and adds `n - 1` blank lines.
    fn new_lines(&mut self, n: usize) {
        for _ in 0..n {
            self.end_line();
        }
    }

    fn end_line(&mut self) {
        let trimmed = self.out.trim_end_matches([' ', '\t']).len();
        self.out.truncate(trimmed.max(self.line_start));
        let line = &self.out[self.line_start..];
        self.widths.push(line.chars().count());
        self.out.push('\n');
        self.line_start = self.out.len();
    }

    fn indent(&mut self, level: usize) {
        self.out.extend(std::iter::repeat_n(' ', level * self.config.indent));
    }

    /// The indentation level of code inside the innermost open bracket.
    fn content_level(&self) -> usize {
        self.frames.last().map_or(0, |f| f.line_level + 1)
    }

    /// The indentation level of the line starting with the token at `i`.
    fn line_level(&self, i: usize) -> usize {
        let tok = &self.doc.toks[i];
        if tok.punct().is_some_and(is_closer) && self.doc.partner(i).is_some() {
            return self.frames.last().map_or(0, |f| f.line_level);
        }
        self.content_level() + usize::from(self.continues_expression(i))
    }

    /// Whether the line starting with the token at `i` continues an expression of the previous line where line
    /// breaks are significant.
    fn continues_expression(&self, i: usize) -> bool {
        if !self.doc.breaks_significant(i) {
            return false;
        }
        let ends_open = self.last_tok.and_then(|t| self.doc.toks[t].punct()).is_some_and(leaves_expression_open);
        ends_open || self.doc.toks[i].punct().is_some_and(continues_line)
    }
}

/// The operators that leave an expression open at the end of a line.
fn leaves_expression_open(p: Punct) -> bool {
    use Punct::*;
    matches!(
        p,
        Eq | ColonEq | PlusEq | MinusEq | StarEq | SlashEq | FatArrow | AndAnd | OrOr | QuestionQuestion | Plus
    )
}

/// The tokens that continue the expression of the previous line at the start of a line.
pub fn continues_line(p: Punct) -> bool {
    use Punct::*;
    matches!(p, Dot | QuestionDot | Arrow | QuestionArrow | AndAnd | OrOr | QuestionQuestion)
}
