//! The source formatter of oof (`poof fmt`, D-2026-12-11a): [`format`] lays out a module from its tokens and the
//! comments between them. The core layout always applies: indentation by brackets, spacing around operators and
//! after commas, one statement per line, braces of multi-line blocks on their own lines ([`BraceStyle`] says where the
//! `{` stands), at most one blank line in a row, and over-long lines broken inside parentheses and square brackets. The
//! line structure of the source is kept otherwise, so comments and intentional blank lines survive. Optional [`rules`]
//! (selected by name in the configuration) add trailing commas, put attributes and the bodies of statements on lines of
//! their own, sort `use` statements, and so on.
//!
//! Formatting never changes the meaning, and the tokens only as a rule says: [`check::verify`] lexes and parses the
//! result and compares it with the input before it is handed out.

mod breaking;
mod check;
mod doc;
mod layout;
mod print;
mod roles;
pub mod rules;
mod spacing;
#[cfg(test)]
mod tests;
mod trivia;

use crate::datastructures::span::Span;
use crate::passes::lexer::lex;
use crate::passes::parser::parse_module;

use doc::Doc;
use roles::Outline;
use rules::{Phase, RuleConfig};

/// The layout options of the formatter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config {
    /// the length lines are broken at, in characters
    pub line_length: usize,
    /// the spaces per indentation level
    pub indent: usize,
    /// where the `{` of a body of several lines stands
    pub brace_style: BraceStyle,
    /// the optional rules that apply, with their options
    pub rules: Vec<RuleConfig>,
}

/// Where the `{` of a function, an `impl`, an `if`, a loop, a `match`, ... with a body of several lines stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum BraceStyle {
    /// at the end of the line of the head; an `else` follows the `}` before it
    #[default]
    SameLine,
    /// on a line of its own; an `else` starts a line as well
    NextLine,
}

impl Default for Config {
    fn default() -> Config {
        Config { line_length: 120, indent: 4, brace_style: BraceStyle::default(), rules: rules::default_rules() }
    }
}

/// Why a module was not formatted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormatError {
    /// the module has a syntax error (the first one), which must be fixed first
    Syntax { msg: String, span: Span },
    /// the formatter would have changed the meaning of the module (a bug of the formatter); the message says how
    Internal(String),
}

/// The module `src` formatted according to `config`.
pub fn format(src: &str, config: &Config) -> Result<String, FormatError> {
    let (tokens, lex_errors) = lex(src);
    if let Some(e) = lex_errors.first() {
        return Err(FormatError::Syntax { msg: e.msg.clone(), span: e.loc });
    }
    let (module, errors) = parse_module(src);
    if let Some(e) = errors.into_iter().next() {
        return Err(FormatError::Syntax { msg: e.msg, span: e.span });
    }
    let outline = Outline::new(&module, &tokens);
    let mut doc = Doc::new(src, &tokens, &outline.roles);
    layout::normalize(&mut doc);
    rules::apply(&mut doc, config, Phase::Source);
    let text = laid_out(&mut doc, config);
    check::verify(src, &outline, &text, &doc).map_err(FormatError::Internal)?;
    Ok(text)
}

/// The declaration `src` with its over-long lines broken as [`format`] would, for showing it: it need not be a whole
/// item (`u32 f(u32 x)` without a body). Unchanged if every line fits.
pub fn break_declaration(src: &str, config: &Config) -> String {
    let (tokens, errors) = lex(src);
    if !errors.is_empty() || src.lines().all(|l| l.chars().count() <= config.line_length) {
        return src.to_string();
    }
    let mut doc = Doc::new(src, &tokens, &vec![None; tokens.len()]);
    layout::normalize(&mut doc);
    laid_out(&mut doc, config).trim_end().to_string()
}

/// The text of `doc` after its over-long lines are broken and the rules about the layout applied.
fn laid_out(doc: &mut Doc, config: &Config) -> String {
    loop {
        layout::place_braces(doc, config.brace_style);
        breaking::break_long_lines(doc, config);
        // breaking a long line can open the body of a block that stood on it
        layout::place_braces(doc, config.brace_style);
        if !rules::apply(doc, config, Phase::Layout) {
            return print::print(doc, config).text;
        }
    }
}
