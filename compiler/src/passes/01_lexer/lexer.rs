//! Hand-written lexer for oof source text (see `docs/language-reference/src/lexical`).
//!
//! The lexer turns a source string into a vector of tokens. It never fails: invalid input produces
//! `TokenKind::Error` tokens together with a diagnostic message, so that the parser can continue
//! and report further errors.

use std::sync::OnceLock;

use crate::datastructures::span::Span;
use crate::utils::format_spec::FormatSpec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntSuffix {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatSuffix {
    F32,
    F64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Keyword {
    As,
    Assume,
    Break,
    Catch,
    Class,
    Context,
    Continue,
    Discard,
    Else,
    Enum,
    Errset,
    Ext,
    Extern,
    False,
    Fn,
    For,
    If,
    Impl,
    In,
    Lock,
    Loop,
    Match,
    Mut,
    New,
    None,
    Oof,
    Override,
    Pub,
    Return,
    SelfType,
    Sizeof,
    Some,
    Static,
    Struct,
    This,
    Trait,
    True,
    Typeof,
    Unsafe,
    Use,
    While,
}

/// Every keyword with its spelling (`docs/language-reference/src/lexical/keywords.md`), in alphabetical order.
pub const KEYWORDS: &[(&str, Keyword)] = &[
    ("as", Keyword::As),
    ("assume", Keyword::Assume),
    ("break", Keyword::Break),
    ("catch", Keyword::Catch),
    ("class", Keyword::Class),
    ("context", Keyword::Context),
    ("continue", Keyword::Continue),
    ("discard", Keyword::Discard),
    ("else", Keyword::Else),
    ("enum", Keyword::Enum),
    ("errset", Keyword::Errset),
    ("ext", Keyword::Ext),
    ("extern", Keyword::Extern),
    ("false", Keyword::False),
    ("fn", Keyword::Fn),
    ("for", Keyword::For),
    ("if", Keyword::If),
    ("impl", Keyword::Impl),
    ("in", Keyword::In),
    ("lock", Keyword::Lock),
    ("loop", Keyword::Loop),
    ("match", Keyword::Match),
    ("mut", Keyword::Mut),
    ("new", Keyword::New),
    ("none", Keyword::None),
    ("oof", Keyword::Oof),
    ("override", Keyword::Override),
    ("pub", Keyword::Pub),
    ("return", Keyword::Return),
    ("Self", Keyword::SelfType),
    ("sizeof", Keyword::Sizeof),
    ("some", Keyword::Some),
    ("static", Keyword::Static),
    ("struct", Keyword::Struct),
    ("this", Keyword::This),
    ("trait", Keyword::Trait),
    ("true", Keyword::True),
    ("typeof", Keyword::Typeof),
    ("unsafe", Keyword::Unsafe),
    ("use", Keyword::Use),
    ("while", Keyword::While),
];

/// The contextual keywords: identifiers that are keywords only in certain positions (`smu` as a modifier and type
/// qualifier, `own` right after `#`, `empty` and `all` as error sets) and ordinary identifiers elsewhere.
pub const CONTEXTUAL_KEYWORDS: &[&str] = &["smu", "own", "empty", "all"];

impl Keyword {
    /// The keyword spelled `s`, if `s` is one (contextual keywords are identifiers).
    pub fn from_word(s: &str) -> Option<Keyword> {
        KEYWORDS.iter().find(|(word, _)| *word == s).map(|(_, k)| *k)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Punct {
    // three characters
    PlusPercentEq,  // +%=
    MinusPercentEq, // -%=
    StarPercentEq,  // *%=
    PlusPipeEq,     // +|=
    MinusPipeEq,    // -|=
    ShlEq,      // <<=
    ShrEq,      // >>=
    DotDotEq,   // ..=
    // two characters
    PlusPercent,  // +% (wrapping, D168)
    MinusPercent, // -%
    StarPercent,  // *%
    PlusPipe,     // +| (saturating, D168)
    MinusPipe,    // -|
    EqEq,       // ==
    NotEq,      // !=
    LtEq,       // <=
    GtEq,       // >=
    AndAnd,     // &&
    OrOr,       // ||
    Shl,        // <<
    Shr,        // >>
    PlusEq,     // +=
    MinusEq,    // -=
    StarEq,     // *=
    SlashEq,    // /=
    PercentEq,  // %=
    AndEq,      // &=
    OrEq,       // |=
    CaretEq,    // ^=
    ColonColon, // ::
    ColonEq,    // := (shorthand declaration)
    DotDot,     // ..
    FatArrow,   // =>
    Arrow,      // -> (move call, D101)
    BangBang,   // !!
    QuestionQuestion, // ??
    QuestionBang, // ?! (unwrap an optional)
    QuestionDot,   // ?. (optional chaining, D222)
    QuestionArrow, // ?-> (optional chaining of a move call, D222)
    // one character
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    And,
    Or,
    Caret,
    Tilde,
    Bang,
    Eq,
    Lt,
    Gt,
    Dot,
    Comma,
    Semi,
    Colon,
    At,
    Hash,
    Question,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
}

/// Punctuation sorted by decreasing length, so that the first match is the longest one.
const PUNCTUATION: &[(&str, Punct)] = &[
    ("+%=", Punct::PlusPercentEq),
    ("-%=", Punct::MinusPercentEq),
    ("*%=", Punct::StarPercentEq),
    ("+|=", Punct::PlusPipeEq),
    ("-|=", Punct::MinusPipeEq),
    ("<<=", Punct::ShlEq),
    (">>=", Punct::ShrEq),
    ("..=", Punct::DotDotEq),
    ("?->", Punct::QuestionArrow),
    ("+%", Punct::PlusPercent),
    ("-%", Punct::MinusPercent),
    ("*%", Punct::StarPercent),
    ("+|", Punct::PlusPipe),
    ("-|", Punct::MinusPipe),
    ("==", Punct::EqEq),
    ("!=", Punct::NotEq),
    ("<=", Punct::LtEq),
    (">=", Punct::GtEq),
    ("&&", Punct::AndAnd),
    ("||", Punct::OrOr),
    ("<<", Punct::Shl),
    (">>", Punct::Shr),
    ("+=", Punct::PlusEq),
    ("-=", Punct::MinusEq),
    ("*=", Punct::StarEq),
    ("/=", Punct::SlashEq),
    ("%=", Punct::PercentEq),
    ("&=", Punct::AndEq),
    ("|=", Punct::OrEq),
    ("^=", Punct::CaretEq),
    ("::", Punct::ColonColon),
    (":=", Punct::ColonEq),
    ("..", Punct::DotDot),
    ("=>", Punct::FatArrow),
    ("->", Punct::Arrow),
    ("!!", Punct::BangBang),
    ("??", Punct::QuestionQuestion),
    ("?!", Punct::QuestionBang),
    ("?.", Punct::QuestionDot),
    ("+", Punct::Plus),
    ("-", Punct::Minus),
    ("*", Punct::Star),
    ("/", Punct::Slash),
    ("%", Punct::Percent),
    ("&", Punct::And),
    ("|", Punct::Or),
    ("^", Punct::Caret),
    ("~", Punct::Tilde),
    ("!", Punct::Bang),
    ("=", Punct::Eq),
    ("<", Punct::Lt),
    (">", Punct::Gt),
    (".", Punct::Dot),
    (",", Punct::Comma),
    (";", Punct::Semi),
    (":", Punct::Colon),
    ("@", Punct::At),
    ("#", Punct::Hash),
    ("?", Punct::Question),
    ("(", Punct::LParen),
    (")", Punct::RParen),
    ("[", Punct::LBracket),
    ("]", Punct::RBracket),
    ("{", Punct::LBrace),
    ("}", Punct::RBrace),
];

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Ident(String),
    Keyword(Keyword),
    Int {
        value: u64,
        suffix: Option<IntSuffix>,
    },
    Float {
        value: f64,
        suffix: Option<FloatSuffix>,
    },
    Char(u8),
    /// the bytes of the string literal with escapes resolved
    Str(Vec<u8>),
    /// an f-string `f"x = {x:>8}"` (D115): text and holes, in order
    FStr(Vec<FPart>),
    Punct(Punct),
    /// invalid input; a diagnostic has been recorded
    Error,
    Eof,
}

/// A part of an f-string.
#[derive(Debug, Clone, PartialEq)]
pub enum FPart {
    /// text, with escapes and doubled braces resolved
    Text(Vec<u8>),
    Hole(FHole),
}

/// A hole `{expr}` or `{expr:spec}` of an f-string.
#[derive(Debug, Clone, PartialEq)]
pub struct FHole {
    /// the tokens of the expression, ending with `Eof` (at the `}` or `:`)
    pub tokens: Vec<Token>,
    pub spec: FormatSpec,
    /// the whole hole, braces included
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub loc: Span,
    /// a line break occurs between the previous token and this one (also inside skipped comments)
    pub newline_before: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LexError {
    pub msg: String,
    pub loc: Span,
    /// how to fix it
    pub hint: &'static str,
    /// secondary locations with their messages
    pub labels: Vec<(Span, String)>,
}

/// How the lexing of a hole of an f-string ended.
enum HoleEnd {
    Hole(FHole),
    /// a hole with an error that leaves the rest of the f-string intact (no expression)
    Invalid,
    /// a hole that is not closed: the f-string is abandoned, lexing resumes after its most likely end
    Unclosed,
}

pub struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
    tokens: Vec<Token>,
    errors: Vec<LexError>,
    /// a line break was skipped since the last token
    newline: bool,
}

/// The indices into [`PUNCTUATION`] of the tokens that start with the byte `c`, in table order.
fn punctuation_starting_with(c: u8) -> &'static [usize] {
    static BY_FIRST_BYTE: OnceLock<Vec<Vec<usize>>> = OnceLock::new();
    let table = BY_FIRST_BYTE.get_or_init(|| {
        let mut table = vec![Vec::new(); 256];
        for (i, (text, _)) in PUNCTUATION.iter().enumerate() {
            table[text.as_bytes()[0] as usize].push(i);
        }
        table
    });
    &table[c as usize]
}

/// Splits `src` into tokens. The result always ends with an `Eof` token.
pub fn lex(src: &str) -> (Vec<Token>, Vec<LexError>) {
    let mut lexer = Lexer {
        src: src.as_bytes(),
        pos: 0,
        tokens: Vec::new(),
        errors: Vec::new(),
        newline: false,
    };
    lexer.run();
    (lexer.tokens, lexer.errors)
}

impl<'a> Lexer<'a> {
    fn peek(&self, offset: usize) -> Option<u8> {
        self.src.get(self.pos + offset).copied()
    }

    fn error(&mut self, msg: impl Into<String>, lo: usize, hi: usize, hint: &'static str) {
        self.errors.push(LexError { msg: msg.into(), loc: Span { lo, hi }, hint, labels: Vec::new() });
    }

    fn push(&mut self, kind: TokenKind, lo: usize) {
        self.tokens.push(Token {
            kind,
            loc: Span { lo, hi: self.pos },
            newline_before: self.newline,
        });
        self.newline = false;
    }

    fn run(&mut self) {
        loop {
            self.skip_trivia_and_lines();
            let Some(c) = self.peek(0) else {
                self.push(TokenKind::Eof, self.pos);
                return;
            };
            self.token(c);
        }
    }

    /// Skips whitespace and comments, noting whether a line break was among them.
    fn skip_trivia_and_lines(&mut self) {
        let trivia_lo = self.pos;
        self.skip_trivia();
        if self.src[trivia_lo..self.pos].contains(&b'\n') {
            self.newline = true;
        }
    }

    /// Lexes the token starting with the character `c` at the current position.
    fn token(&mut self, c: u8) {
        let lo = self.pos;
        if c == b'f' && self.peek(1) == Some(b'"') {
            self.fstring();
        } else if c.is_ascii_alphabetic() || c == b'_' {
            self.ident_or_keyword();
        } else if c.is_ascii_digit() {
            self.number();
        } else if c == b'\'' {
            self.char_literal();
        } else if c == b'"' {
            self.string();
        } else if let Some((text, punct)) = self.punctuation(c) {
            self.pos += text.len();
            self.push(TokenKind::Punct(*punct), lo);
        } else {
            // skip one (possibly multi-byte) character
            let len = utf8_len(c);
            self.pos = (self.pos + len).min(self.src.len());
            self.error(
                "unexpected character",
                lo,
                self.pos,
                "remove it; outside of strings and comments, oof uses ASCII letters, digits, `_` and operators",
            );
            self.push(TokenKind::Error, lo);
        }
    }

    /// The punctuation token at the current position, starting with `c`: the longest that matches among the
    /// tokens starting with `c` (the table lists longer tokens first).
    fn punctuation(&self, c: u8) -> Option<&'static (&'static str, Punct)> {
        let rest = &self.src[self.pos..];
        let candidates = punctuation_starting_with(c).iter().map(|i| &PUNCTUATION[*i]);
        // `e?..b` is a range from `e?`: `?.` is no token before a second `.`
        let chain_before_range = |text: &str| text == "?." && rest.starts_with(b"?..");
        candidates.into_iter().find(|(text, _)| rest.starts_with(text.as_bytes()) && !chain_before_range(text))
    }

    /// `f"..."`: text with the escapes of strings, `{{` and `}}` for braces, and holes `{expr}` / `{expr:spec}`.
    /// A malformed f-string becomes a single `Error` token that ends on its own line, so that the error is reported
    /// at the f-string and the parser resumes with the rest of the line.
    fn fstring(&mut self) {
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

    /// Skips whitespace and comments up to the end of the line. Returns false if the line ends there; the position
    /// is then at the line break.
    fn skip_trivia_in_line(&mut self) -> bool {
        let lo = self.pos;
        self.skip_trivia();
        match self.src[lo..self.pos].iter().position(|c| *c == b'\n') {
            Some(i) => {
                self.pos = lo + i;
                false
            }
            None => true,
        }
    }

    /// Skips whitespace and comments (block comments nest).
    fn skip_trivia(&mut self) {
        loop {
            match (self.peek(0), self.peek(1)) {
                (Some(b' ' | b'\t' | b'\r' | b'\n'), _) => self.pos += 1,
                (Some(b'/'), Some(b'/')) => {
                    while let Some(c) = self.peek(0) {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                (Some(b'/'), Some(b'*')) => {
                    let lo = self.pos;
                    self.pos += 2;
                    let mut depth = 1;
                    while depth > 0 {
                        match (self.peek(0), self.peek(1)) {
                            (Some(b'/'), Some(b'*')) => {
                                depth += 1;
                                self.pos += 2;
                            }
                            (Some(b'*'), Some(b'/')) => {
                                depth -= 1;
                                self.pos += 2;
                            }
                            (Some(_), _) => self.pos += 1,
                            (None, _) => {
                                self.error("unterminated block comment", lo, lo + 2, "close the comment with `*/`");
                                return;
                            }
                        }
                    }
                }
                _ => return,
            }
        }
    }

    fn ident_text(&mut self) -> &'a str {
        let lo = self.pos;
        while let Some(c) = self.peek(0) {
            if c.is_ascii_alphanumeric() || c == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        // only ASCII was consumed
        std::str::from_utf8(&self.src[lo..self.pos]).unwrap()
    }

    fn ident_or_keyword(&mut self) {
        let lo = self.pos;
        let text = self.ident_text();
        let kind = match Keyword::from_word(text) {
            Some(keyword) => TokenKind::Keyword(keyword),
            None => TokenKind::Ident(text.to_string()),
        };
        self.push(kind, lo);
    }

    fn number(&mut self) {
        let lo = self.pos;
        if self.after_dot() {
            self.element_index(lo);
            return;
        }
        let radix = match (self.peek(0), self.peek(1)) {
            (Some(b'0'), Some(b'x')) => 16,
            (Some(b'0'), Some(b'b')) => 2,
            (Some(b'0'), Some(b'o')) => 8,
            _ => 10,
        };
        if radix != 10 {
            self.pos += 2;
        }

        let digits = self.digits(radix);
        let mut is_float = false;
        let mut text = digits.clone();

        if radix == 10 {
            // fraction: only if a digit follows the dot (so that `0..10` and `x.0.f` work)
            if self.peek(0) == Some(b'.') && self.peek(1).is_some_and(|c| c.is_ascii_digit()) {
                self.pos += 1;
                is_float = true;
                text.push('.');
                text.push_str(&self.digits(10));
            }
            // exponent
            if matches!(self.peek(0), Some(b'e' | b'E')) {
                let sign = matches!(self.peek(1), Some(b'+' | b'-'));
                let digit_at = if sign { 2 } else { 1 };
                if self.peek(digit_at).is_some_and(|c| c.is_ascii_digit()) {
                    is_float = true;
                    text.push('e');
                    if sign {
                        text.push(self.peek(1).unwrap() as char);
                    }
                    self.pos += digit_at;
                    text.push_str(&self.digits(10));
                }
            }
        }

        if digits.is_empty() {
            self.error(
                "expected digits after the radix prefix",
                lo,
                self.pos,
                "write digits after `0x`, `0o` or `0b`, e.g. `0xff`",
            );
            self.push(TokenKind::Error, lo);
            return;
        }

        let suffix_lo = self.pos;
        let suffix = if self.peek(0).is_some_and(|c| c.is_ascii_alphabetic() || c == b'_') {
            Some(self.ident_text())
        } else {
            None
        };

        let float_suffix = match suffix {
            Some("f32") => Some(Some(FloatSuffix::F32)),
            Some("f64") => Some(Some(FloatSuffix::F64)),
            _ => None,
        };

        if is_float || (float_suffix.is_some() && radix == 10) {
            let suffix = match (suffix, float_suffix) {
                (None, _) => None,
                (Some(_), Some(s)) => s,
                (Some(s), None) => {
                    self.error(
                        format!("invalid suffix '{}' for a floating point literal", s),
                        suffix_lo,
                        self.pos,
                        "use the suffix `f32` or `f64`",
                    );
                    self.push(TokenKind::Error, lo);
                    return;
                }
            };
            let value = text.parse::<f64>().unwrap_or(f64::INFINITY);
            self.push(TokenKind::Float { value, suffix }, lo);
            return;
        }

        let suffix = match suffix {
            None => None,
            Some(s) => match int_suffix(s) {
                Some(s) => Some(s),
                None => {
                    self.error(
                        format!("invalid suffix '{}' for an integer literal", s),
                        suffix_lo,
                        self.pos,
                        "use an integer type as suffix, e.g. `u8`, `i32` or `usize`",
                    );
                    self.push(TokenKind::Error, lo);
                    return;
                }
            },
        };

        match u64::from_str_radix(&digits, radix) {
            Ok(value) => self.push(TokenKind::Int { value, suffix }, lo),
            Err(_) => {
                self.error(
                    "integer literal is too large",
                    lo,
                    self.pos,
                    "integer literals are at most 2^64 - 1 (`u64::MAX`)",
                );
                self.push(TokenKind::Error, lo);
            }
        }
    }

    /// Whether the previous token is `.`: a number there is the index of a tuple element (`t.0`, D153).
    fn after_dot(&self) -> bool {
        matches!(self.tokens.last(), Some(Token { kind: TokenKind::Punct(Punct::Dot), .. }))
    }

    /// The index of a tuple element after `.`: decimal digits only, so that `t.0.1` is `t . 0 . 1` (not `t . 0.1`).
    fn element_index(&mut self, lo: usize) {
        while self.peek(0).is_some_and(|c| c.is_ascii_digit()) {
            self.pos += 1;
        }
        let text = std::str::from_utf8(&self.src[lo..self.pos]).unwrap_or("0");
        match text.parse::<u64>() {
            Ok(value) => self.push(TokenKind::Int { value, suffix: None }, lo),
            Err(_) => {
                self.error("element index is too large", lo, self.pos, "a tuple has at most a few elements: `t.0`, `t.1`");
                self.push(TokenKind::Error, lo);
            }
        }
    }

    /// Consumes digits of the given radix and `_` separators; returns the digits without separators.
    fn digits(&mut self, radix: u32) -> String {
        let mut out = String::new();
        while let Some(c) = self.peek(0) {
            if c == b'_' {
                self.pos += 1;
            } else if (c as char).is_digit(radix) {
                out.push(c as char);
                self.pos += 1;
            } else {
                break;
            }
        }
        out
    }

    /// Reads one character of a char or string literal; returns `None` at the closing quote.
    fn literal_char(&mut self, quote: u8) -> Option<Result<Vec<u8>, ()>> {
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

    fn char_literal(&mut self) {
        let lo = self.pos;
        // `'` followed by an identifier that is not closed after one character
        if self.peek(1).is_some_and(|c| c.is_ascii_alphabetic() || c == b'_') && self.peek(2) != Some(b'\'') {
            self.pos += 1;
            self.ident_text();
            if self.peek(0) == Some(b'\'') {
                self.pos += 1;
                self.error(
                    "a character literal must denote a single byte",
                    lo,
                    self.pos,
                    "use a string for several bytes (`\"..\"`), or an escape such as `'\\n'`",
                );
            } else {
                // `'outer`: loop labels are not part of oof (D66)
                self.error(
                    "oof has no loop labels; `break` and `continue` apply to the innermost loop",
                    lo,
                    self.pos,
                    "move the inner loop into a function and leave it with `return`",
                );
            }
            self.push(TokenKind::Error, lo);
            return;
        }

        self.pos += 1;
        let content = match self.literal_char(b'\'') {
            Some(Ok(bytes)) => Some(bytes),
            Some(Err(())) => None,
            None => {
                self.error(
                    "empty character literal",
                    lo,
                    self.pos,
                    "write one character between the quotes, e.g. `'a'`",
                );
                None
            }
        };

        if self.peek(0) == Some(b'\'') {
            self.pos += 1;
        } else {
            self.error("unterminated character literal", lo, self.pos, "close the literal with `'`");
            self.push(TokenKind::Error, lo);
            return;
        }

        match content {
            Some(bytes) if bytes.len() == 1 => self.push(TokenKind::Char(bytes[0]), lo),
            Some(_) => {
                self.error(
                    "a character literal must denote a single byte",
                    lo,
                    self.pos,
                    "use a string for several bytes (`\"..\"`), or an escape such as `'\\n'`",
                );
                self.push(TokenKind::Error, lo);
            }
            None => self.push(TokenKind::Error, lo),
        }
    }

    fn string(&mut self) {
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
}

fn int_suffix(s: &str) -> Option<IntSuffix> {
    Some(match s {
        "u8" => IntSuffix::U8,
        "u16" => IntSuffix::U16,
        "u32" => IntSuffix::U32,
        "u64" => IntSuffix::U64,
        "usize" => IntSuffix::Usize,
        "i8" => IntSuffix::I8,
        "i16" => IntSuffix::I16,
        "i32" => IntSuffix::I32,
        "i64" => IntSuffix::I64,
        "isize" => IntSuffix::Isize,
        _ => return None,
    })
}

fn utf8_len(first_byte: u8) -> usize {
    match first_byte {
        0x00..=0x7f => 1,
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf7 => 4,
        _ => 1,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        let (tokens, errors) = lex(src);
        assert!(errors.is_empty(), "unexpected errors: {:?}", errors);
        tokens.into_iter().map(|t| t.kind).filter(|k| *k != TokenKind::Eof).collect()
    }

    fn errors(src: &str) -> Vec<String> {
        lex(src).1.into_iter().map(|e| e.msg).collect()
    }

    fn int(value: u64) -> TokenKind {
        TokenKind::Int { value, suffix: None }
    }

    #[test]
    fn identifiers_and_keywords() {
        assert_eq!(
            kinds("mut var x_1 Self self"),
            vec![
                TokenKind::Keyword(Keyword::Mut),
                TokenKind::Ident("var".into()),
                TokenKind::Ident("x_1".into()),
                TokenKind::Keyword(Keyword::SelfType),
                TokenKind::Ident("self".into()),
            ]
        );
    }

    #[test]
    fn longest_match_punctuation() {
        assert_eq!(
            kinds("a!!b ?? c?! <<= ..= .. :: => -> ?. ?-> ?.."),
            vec![
                TokenKind::Ident("a".into()),
                TokenKind::Punct(Punct::BangBang),
                TokenKind::Ident("b".into()),
                TokenKind::Punct(Punct::QuestionQuestion),
                TokenKind::Ident("c".into()),
                TokenKind::Punct(Punct::QuestionBang),
                TokenKind::Punct(Punct::ShlEq),
                TokenKind::Punct(Punct::DotDotEq),
                TokenKind::Punct(Punct::DotDot),
                TokenKind::Punct(Punct::ColonColon),
                TokenKind::Punct(Punct::FatArrow),
                TokenKind::Punct(Punct::Arrow),
                TokenKind::Punct(Punct::QuestionDot),
                TokenKind::Punct(Punct::QuestionArrow),
                TokenKind::Punct(Punct::Question),
                TokenKind::Punct(Punct::DotDot),
            ]
        );
    }

    #[test]
    fn nested_block_comments() {
        assert_eq!(kinds("1 /* a /* b */ c */ 2 // rest\n3"), vec![int(1), int(2), int(3)]);
        assert_eq!(errors("/* /* */"), vec!["unterminated block comment".to_string()]);
    }

    #[test]
    fn integer_literals() {
        assert_eq!(
            kinds("0 1_000 0xff 0b1010 0o17 7u8 18446744073709551615"),
            vec![
                int(0),
                int(1000),
                int(255),
                int(10),
                int(15),
                TokenKind::Int { value: 7, suffix: Some(IntSuffix::U8) },
                int(u64::MAX),
            ]
        );
        assert_eq!(errors("18446744073709551616"), vec!["integer literal is too large".to_string()]);
        assert_eq!(errors("7u7"), vec!["invalid suffix 'u7' for an integer literal".to_string()]);
    }

    #[test]
    fn float_literals() {
        assert_eq!(
            kinds("1.5 2e3 1.0e-2 3f32"),
            vec![
                TokenKind::Float { value: 1.5, suffix: None },
                TokenKind::Float { value: 2000.0, suffix: None },
                TokenKind::Float { value: 0.01, suffix: None },
                TokenKind::Float { value: 3.0, suffix: Some(FloatSuffix::F32) },
            ]
        );
    }

    #[test]
    fn ranges_and_field_access_are_not_floats() {
        assert_eq!(
            kinds("0..10 t.0"),
            vec![
                int(0),
                TokenKind::Punct(Punct::DotDot),
                int(10),
                TokenKind::Ident("t".into()),
                TokenKind::Punct(Punct::Dot),
                int(0),
            ]
        );
    }

    #[test]
    fn element_indexes_after_a_dot_are_integers() {
        let dot = TokenKind::Punct(Punct::Dot);
        let t = TokenKind::Ident("t".into());
        assert_eq!(kinds("t.0.1"), vec![t.clone(), dot.clone(), int(0), dot.clone(), int(1)]);
        assert_eq!(kinds("t.1.0.2"), vec![t, dot.clone(), int(1), dot.clone(), int(0), dot, int(2)]);
        assert_eq!(kinds("x = 0.5"), vec![TokenKind::Ident("x".into()), TokenKind::Punct(Punct::Eq), TokenKind::Float { value: 0.5, suffix: None }]);
    }

    #[test]
    fn char_literals() {
        assert_eq!(
            kinds(r"'a' '\n' '\x41' '\''"),
            vec![TokenKind::Char(b'a'), TokenKind::Char(b'\n'), TokenKind::Char(0x41), TokenKind::Char(b'\'')]
        );
        assert_eq!(errors("'ab'").len(), 1);
        assert_eq!(
            errors("'outer: loop {}"),
            vec!["oof has no loop labels; `break` and `continue` apply to the innermost loop".to_string()]
        );
        assert_eq!(errors(r"'\q'"), vec!["unknown escape sequence".to_string()]);
    }

    #[test]
    fn string_literals() {
        assert_eq!(kinds(r#""hi\t\"x\"""#), vec![TokenKind::Str(b"hi\t\"x\"".to_vec())]);
        assert_eq!(kinds("\"äö\""), vec![TokenKind::Str("äö".as_bytes().to_vec())]);
        assert_eq!(errors("\"open"), vec!["unterminated string literal".to_string()]);
    }

    /// The tokens of the holes of the single f-string in `src`, rendered as their kinds.
    fn hole_tokens(src: &str) -> Vec<Vec<TokenKind>> {
        let tokens = kinds(src);
        let [TokenKind::FStr(parts)] = tokens.as_slice() else { panic!("not a single f-string: {src}") };
        let holes = parts.iter().filter_map(|p| match p {
            FPart::Hole(h) => Some(h.tokens.iter().map(|t| t.kind.clone()).filter(|k| *k != TokenKind::Eof).collect()),
            FPart::Text(_) => None,
        });
        holes.collect()
    }

    #[test]
    fn fstring_holes_contain_ordinary_literals() {
        let call = |arg: &[u8]| {
            let ident = |s: &str| TokenKind::Ident(s.to_string());
            let punct = TokenKind::Punct;
            vec![ident("f"), punct(Punct::LParen), TokenKind::Str(arg.to_vec()), punct(Punct::RParen)]
        };
        assert_eq!(hole_tokens(r#"f"{f("17")}""#), vec![call(b"17")]);
        // `\"` inside a hole stands for `"`
        assert_eq!(hole_tokens(r#"f"{f(\"17\")}""#), vec![call(b"17")]);
        // braces and quotes inside literals, escapes resolved as in any string
        assert_eq!(hole_tokens(r#"f"{f("}{\"")} {f(\"a\n\")}""#), vec![call(b"}{\""), call(b"a\n")]);
        assert_eq!(hole_tokens(r#"f"{'"'}""#), vec![vec![TokenKind::Char(b'"')]]);
        let [inner] = &hole_tokens(r#"f"{f"<{x}>"}""#)[..] else { panic!() };
        assert!(matches!(inner[..], [TokenKind::FStr(_)]));
        assert_eq!(hole_tokens("f\"{ {x} }\"")[0].len(), 3);
    }

    /// The errors of `src` with the source text they point at and the texts of their labels.
    fn located_errors(src: &str) -> Vec<(String, &str, Vec<&str>)> {
        let text = |s: Span| &src[s.lo..s.hi];
        let errors = lex(src).1.into_iter();
        errors.map(|e| (e.msg, text(e.loc), e.labels.iter().map(|(s, _)| text(*s)).collect())).collect()
    }

    #[test]
    fn malformed_fstrings_are_reported_at_the_fstring() {
        let expected = (String::from("unterminated hole in an f-string"), "{", vec!["f\""]);
        let unclosed_hole = |src| expected == located_errors(src)[0];
        // the hole would have to continue on the next line
        assert!(unclosed_hole("p(f\"{x\")\nq()\n"));
        assert!(unclosed_hole("p(f\"{x:>4\")\nq()\n"));
        // the string inside the hole swallows the f-string's closing quote
        assert!(unclosed_hole("p(f\"{g(\"a)}\")\nq()\n"));
        for src in ["p(f\"{x\")\nq()\n", "p(f\"{g(\"a)}\")\nq()\n", "p(f\"{a(\\\"x)}\")\nq()\n"] {
            assert_eq!(lex(src).1.len(), 1, "{src}");
            // lexing resumes after the f-string on its line
            let (tokens, _) = lex(src);
            let kinds: Vec<_> = tokens.into_iter().map(|t| t.kind).collect();
            let rest = &kinds[kinds.iter().position(|k| *k == TokenKind::Error).unwrap() + 1..];
            assert_eq!(rest[0], TokenKind::Punct(Punct::RParen), "{src}");
            assert_eq!(rest[1], TokenKind::Ident("q".to_string()), "{src}");
        }
        let escaped = located_errors("p(f\"{a(\\\"x)}\")\n");
        assert_eq!(escaped[0].0, "unterminated string literal in a hole of an f-string");
        assert_eq!(escaped[0].1, "\\\"");
        let stray = located_errors("f\"a}b\"");
        assert_eq!(stray, vec![("a single `}` in an f-string must be doubled".to_string(), "}", vec!["f\""])]);
        assert_eq!(located_errors("f\"ab\n")[0].1, "f\"ab");
        assert_eq!(kinds("f\"{{a}}\""), vec![TokenKind::FStr(vec![FPart::Text(b"{a}".to_vec())])]);
    }

    #[test]
    fn newline_before() {
        let (tokens, _) = lex("a b\nc /* x\n */ d // e\n f");
        let flags: Vec<bool> = tokens.iter().map(|t| t.newline_before).collect();
        assert_eq!(flags, vec![false, false, true, true, true, false]);
    }

    #[test]
    fn locations() {
        let (tokens, _) = lex("ab  12");
        assert_eq!(tokens[0].loc, Span { lo: 0, hi: 2 });
        assert_eq!(tokens[1].loc, Span { lo: 4, hi: 6 });
        assert_eq!(tokens[2].kind, TokenKind::Eof);
    }

    #[test]
    fn invalid_characters_are_reported_and_skipped() {
        let (tokens, errors) = lex("a $ b");
        assert_eq!(errors.len(), 1);
        assert_eq!(tokens.len(), 4); // a, error, b, eof
    }
}
