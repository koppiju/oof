//! The declarations of the library as the book shows them: the public declarations of a module's source, those of an
//! `oof,item` block, and when the second kind is a correct copy of the first.

use oof::passes::lexer::{Token, TokenKind, lex};

/// Attributes a page may leave out of a signature: capabilities, which some pages state once for a whole module, and
/// those that only matter to the compiler.
const OPTIONAL_ATTRIBUTES: [&str; 9] =
    ["@nowait", "@nopanic", "@noalloc", "@pure", "@readonly", "@halts", "@intrinsic", "@allow", "@tls"];

/// A declaration without the body of its functions: `@copy pub struct Point(pub u32 x)`, `pub T .abs()`.
#[derive(Debug, Clone, PartialEq)]
pub struct Declaration {
    /// the attributes with their arguments: `@impl(Clone)`
    attributes: Vec<String>,
    /// the other tokens, without the comma after the last item of a list
    words: Vec<String>,
}

impl Declaration {
    /// Whether this declaration, taken from the book, shows the declaration `source` of the library. The book may leave
    /// out the fields of a struct with a private one, the value of a constant and the `OPTIONAL_ATTRIBUTES`.
    pub fn shows(&self, source: &Declaration) -> bool {
        let words = self.words == source.words
            || (source.has_private_field() && Some(&self.words[..]) == source.before("("))
            || Some(&self.words[..]) == source.before("=");
        let known = self.attributes.iter().all(|a| source.attributes.contains(a));
        let complete = source.attributes.iter().all(|a| self.attributes.contains(a) || is_optional(a));
        words && known && complete
    }

    /// Whether the declaration is `pub`, not the function of a trait's implementation.
    pub fn is_public(&self) -> bool {
        self.words.first().is_some_and(|w| w == "pub")
    }

    /// Whether `word` is one of the tokens.
    pub fn mentions(&self, word: &str) -> bool {
        self.words.iter().any(|w| w == word)
    }

    /// The tokens before the first `end`, `None` if there is no such token.
    fn before(&self, end: &str) -> Option<&[String]> {
        self.words.iter().position(|w| w == end).map(|i| &self.words[..i])
    }

    /// Whether this is a struct with a field that is not `pub`.
    fn has_private_field(&self) -> bool {
        let Some(open) = self.words.iter().position(|w| w == "(").filter(|_| self.mentions("struct")) else {
            return false;
        };
        let mut depth = 0;
        let mut field_starts = false;
        for word in &self.words[open..] {
            if field_starts && depth == 1 && word != "pub" && word != ")" {
                return true;
            }
            depth += nesting(word);
            field_starts = depth == 1 && (word == "(" || word == ",");
        }
        false
    }
}

impl std::fmt::Display for Declaration {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", [&self.attributes[..], &self.words[..]].concat().join(" "))
    }
}

/// Whether a page may leave the attribute out.
fn is_optional(attribute: &str) -> bool {
    OPTIONAL_ATTRIBUTES.contains(&attribute.split('(').next().unwrap_or(attribute))
}

/// How a token changes the nesting depth: 1 for an opening bracket, -1 for a closing one, otherwise 0.
fn nesting(word: &str) -> i32 {
    match word {
        "(" | "[" | "{" => 1,
        ")" | "]" | "}" => -1,
        _ => 0,
    }
}

/// The public declarations of the module `source`, and the functions of its implementations of traits.
pub fn library_declarations(source: &str) -> Vec<Declaration> {
    let mut reader = Reader::new(source);
    let mut found = Vec::new();
    // the implementation around the current declaration, and whether it implements a trait
    let mut implements_trait = None;
    while let Some(word) = reader.peek() {
        match word {
            "}" => {
                implements_trait = None;
                reader.next();
            }
            "use" => drop(reader.declaration()),
            "impl" => {
                implements_trait = Some(reader.header().contains(&"for".to_string()));
                reader.next();
            }
            _ => {
                let declaration = reader.declaration();
                if declaration.is_public() && !declaration.mentions("use") || implements_trait == Some(true) {
                    found.push(declaration);
                }
            }
        }
    }
    found
}

/// The declarations in the `oof,item` block `block`.
pub fn shown_declarations(block: &str) -> Vec<Declaration> {
    let mut reader = Reader::new(block);
    let mut found = Vec::new();
    while reader.peek().is_some() {
        found.push(reader.declaration());
    }
    found
}

/// Reads declarations from source text.
struct Reader<'a> {
    source: &'a str,
    tokens: Vec<Token>,
    next: usize,
}

impl<'a> Reader<'a> {
    fn new(source: &'a str) -> Reader<'a> {
        let (tokens, _) = lex(source);
        Reader { source, tokens, next: 0 }
    }

    /// The text of the next token, `None` at the end of the source.
    fn peek(&self) -> Option<&'a str> {
        let token = &self.tokens[self.next];
        (token.kind != TokenKind::Eof).then(|| &self.source[token.loc.lo..token.loc.hi])
    }

    /// The text of the next token, which is passed over.
    fn next(&mut self) -> Option<&'a str> {
        let word = self.peek()?;
        self.next += 1;
        Some(word)
    }

    /// Whether the next token is the first of its line.
    fn at_new_line(&self) -> bool {
        self.tokens[self.next].newline_before
    }

    /// Reads one declaration and passes over the body of a function.
    fn declaration(&mut self) -> Declaration {
        let mut attributes = Vec::new();
        while self.peek().is_some_and(|w| w.starts_with('@')) {
            attributes.push(self.attribute());
        }
        let words = self.header();
        let words = if words.iter().any(|w| w == "trait") { [words, self.trait_body()].concat() } else { words };
        self.skip_body();
        Declaration { attributes, words: without_trailing_commas(words) }
    }

    /// Reads an attribute with its arguments.
    fn attribute(&mut self) -> String {
        let mut text = self.next().unwrap_or_default().to_string();
        while matches!(text.as_str(), "@" | "@!") {
            text += self.next().unwrap_or_default();
        }
        if self.peek() == Some("(") && !self.at_new_line() {
            let mut depth = 0;
            while let Some(word) = self.next() {
                text += word;
                depth += nesting(word);
                if depth == 0 {
                    break;
                }
            }
        }
        text
    }

    /// Reads up to a body (`{` or `=>`) or the end of the line outside of brackets.
    fn header(&mut self) -> Vec<String> {
        let mut words: Vec<String> = Vec::new();
        let mut depth = 0;
        while let Some(word) = self.peek() {
            if depth == 0 && (word == "{" || word == "=>" || (self.at_new_line() && !words.is_empty())) {
                break;
            }
            depth += nesting(word);
            words.push(word.to_string());
            self.next += 1;
        }
        words
    }

    /// Reads the members of a trait, each without the body of its default.
    fn trait_body(&mut self) -> Vec<String> {
        let mut words = Vec::new();
        if self.peek() != Some("{") {
            return words;
        }
        words.extend(self.next().map(String::from));
        while self.peek().is_some_and(|w| w != "}") {
            let member = self.declaration();
            words.extend(member.attributes.into_iter().filter(|a| !is_optional(a)));
            words.extend(member.words);
        }
        words.extend(self.next().map(String::from));
        words
    }

    /// Passes over `{ .. }` or `=> ..`, if the next token starts one of them.
    fn skip_body(&mut self) {
        if !matches!(self.peek(), Some("{" | "=>")) || (self.peek() == Some("=>") && self.at_new_line()) {
            return;
        }
        let mut depth = 0;
        loop {
            depth += nesting(self.next().unwrap_or_default());
            if self.peek().is_none() || (depth == 0 && self.at_new_line()) {
                break;
            }
        }
    }
}

/// `words` without the commas directly before a closing bracket.
fn without_trailing_commas(words: Vec<String>) -> Vec<String> {
    let closes = |i: usize| words.get(i + 1).is_some_and(|w| nesting(w) < 0);
    words.iter().enumerate().filter(|(i, w)| *w != "," || !closes(*i)).map(|(_, w)| w.clone()).collect()
}
