//! The document the formatter works on ([`Doc`]): the tokens of a module with their comments and line breaks, and
//! the bracket structure. The layout passes change only the line breaks (and the rules insert or reorder tokens);
//! the printer ([`super::print`]) turns the document into text.

use crate::passes::lexer::{Punct, Token, TokenKind};

use super::trivia::{Comment, scan_gap};

/// The most line breaks kept before a token or comment: one blank line.
pub const MAX_NEWLINES: usize = 2;

/// A token with its trivia.
#[derive(Debug, Clone)]
pub struct Tok {
    pub kind: TokenKind,
    /// the source text of the token (empty for the end of the file)
    pub text: String,
    /// the line breaks before the token, after its leading comments: 0 on the same line, 1 on the next line, 2 after
    /// a blank line (more only where a rule asks for them)
    pub newlines: usize,
    /// whether whitespace separates the token from what precedes it on its line in the source
    pub spaced: bool,
    /// the comments on the lines before the token
    pub leading: Vec<Comment>,
    /// the comments after the token on its line
    pub trailing: Vec<Comment>,
}

impl Tok {
    /// A token inserted by a rule (no trivia, on the line of the previous token).
    pub fn inserted(kind: TokenKind, text: &str) -> Tok {
        Tok { kind, text: text.to_string(), newlines: 0, spaced: false, leading: Vec::new(), trailing: Vec::new() }
    }

    /// The punctuation the token is, if it is one.
    pub fn punct(&self) -> Option<Punct> {
        match self.kind {
            TokenKind::Punct(p) => Some(p),
            _ => None,
        }
    }

    pub fn is(&self, p: Punct) -> bool {
        self.punct() == Some(p)
    }

    /// Whether the token starts a line (after a line break or a comment on the lines before it).
    pub fn starts_line(&self) -> bool {
        self.newlines > 0 || !self.leading.is_empty()
    }
}

/// Whether `p` opens a bracket.
pub fn is_opener(p: Punct) -> bool {
    matches!(p, Punct::LParen | Punct::LBracket | Punct::LBrace)
}

/// Whether `p` closes a bracket.
pub fn is_closer(p: Punct) -> bool {
    matches!(p, Punct::RParen | Punct::RBracket | Punct::RBrace)
}

/// The tokens of a module, ending with the end-of-file token, and their bracket structure.
#[derive(Debug, Clone)]
pub struct Doc {
    pub toks: Vec<Tok>,
    /// for each bracket, the index of its partner (`usize::MAX` for other tokens)
    partner: Vec<usize>,
    /// for each token, the index of the innermost open bracket around it
    parent: Vec<Option<usize>>,
}

impl Doc {
    /// The document of `src`, lexed into `tokens` without errors and with balanced brackets (the module parses).
    pub fn new(src: &str, tokens: &[Token]) -> Doc {
        let mut toks: Vec<Tok> = Vec::with_capacity(tokens.len());
        let mut prev_hi = 0;
        for t in tokens {
            let gap = scan_gap(&src[prev_hi..t.loc.lo]);
            let mut comments = gap.comments.into_iter().peekable();
            if let Some(prev) = toks.last_mut() {
                while let Some(c) = comments.next_if(|c| c.newlines_before == 0) {
                    prev.trailing.push(c);
                }
            }
            let mut leading: Vec<Comment> = comments.collect();
            for c in &mut leading {
                c.newlines_before = c.newlines_before.min(MAX_NEWLINES);
            }
            if toks.is_empty()
                && let Some(first) = leading.first_mut()
            {
                first.newlines_before = 0;
            }
            let newlines = if toks.is_empty() && leading.is_empty() { 0 } else { gap.newlines_after.min(MAX_NEWLINES) };
            let text = src[t.loc.lo..t.loc.hi].to_string();
            toks.push(Tok { kind: t.kind.clone(), text, newlines, spaced: gap.spaces_after > 0, leading, trailing: Vec::new() });
            prev_hi = t.loc.hi;
        }
        Doc::from_toks(toks)
    }

    /// The document of `toks` (balanced brackets, ending with the end-of-file token), with its structure computed.
    pub fn from_toks(toks: Vec<Tok>) -> Doc {
        let mut doc = Doc { toks, partner: Vec::new(), parent: Vec::new() };
        doc.restructure();
        doc
    }

    /// Recomputes the bracket structure after tokens were inserted, removed or moved.
    pub fn restructure(&mut self) {
        let n = self.toks.len();
        self.partner = vec![usize::MAX; n];
        self.parent = vec![None; n];
        let mut open: Vec<usize> = Vec::new();
        for i in 0..n {
            let p = self.toks[i].punct();
            if p.is_some_and(is_closer)
                && let Some(o) = open.pop()
            {
                self.partner[o] = i;
                self.partner[i] = o;
            }
            self.parent[i] = open.last().copied();
            if p.is_some_and(is_opener) {
                open.push(i);
            }
        }
    }

    /// The partner of the bracket at `i`.
    pub fn partner(&self, i: usize) -> Option<usize> {
        Some(self.partner[i]).filter(|p| *p != usize::MAX)
    }

    /// The innermost open bracket around the token at `i` (for a closer: around its bracket pair).
    pub fn parent(&self, i: usize) -> Option<usize> {
        self.parent[i]
    }

    /// Whether a line break before the token at `i` is significant to the parser: outside of brackets and directly
    /// inside braces (blocks), but not inside parentheses and square brackets.
    pub fn breaks_significant(&self, i: usize) -> bool {
        self.parent(i).is_none_or(|o| self.toks[o].is(Punct::LBrace))
    }

    /// The tokens directly inside the bracket pair opened at `open` (not inside nested pairs), in order.
    pub fn children(&self, open: usize) -> impl Iterator<Item = usize> + '_ {
        let close = self.partner(open).unwrap_or(open);
        (open + 1..close).filter(move |i| self.parent[*i] == Some(open))
    }

    /// The number of bracket pairs around the token at `i`.
    pub fn depth(&self, i: usize) -> usize {
        std::iter::successors(self.parent(i), |o| self.parent(*o)).count()
    }

    /// Whether the brace at `open` starts an import list (`use m::{a, b}`).
    pub fn is_import_list(&self, open: usize) -> bool {
        open > 0 && self.toks[open].is(Punct::LBrace) && self.toks[open - 1].is(Punct::ColonColon)
    }

    /// The index of the end-of-file token.
    pub fn eof(&self) -> usize {
        self.toks.len() - 1
    }
}
