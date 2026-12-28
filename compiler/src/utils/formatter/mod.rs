//! The source formatter of oof (`poof fmt`, D-2026-12-11a): [`format`] lays out a module from its tokens and the
//! comments between them. The core layout always applies: indentation by brackets, spacing around operators and
//! after commas, one statement per line, braces of multi-line blocks on their own lines, at most one blank line in
//! a row, and over-long lines broken inside parentheses and square brackets. The line structure of the source is
//! kept otherwise (single-line blocks stay single-line), so comments and intentional blank lines survive. Optional
//! [`rules`] (selected by name in the configuration) add trailing commas, sort `use` statements, and so on.
//!
//! Formatting never changes the tokens: [`check::verify`] lexes and parses the result and compares it with the
//! input before it is handed out.

mod breaking;
mod check;
mod doc;
mod layout;
mod print;
pub mod rules;
mod spacing;
#[cfg(test)]
mod tests;
mod trivia;

use crate::datastructures::span::Span;
use crate::passes::lexer::lex;
use crate::passes::parser::parse_module;

use doc::Doc;
use rules::{Phase, RuleConfig};

/// The layout options of the formatter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config {
    /// the length lines are broken at, in characters
    pub line_length: usize,
    /// the spaces per indentation level
    pub indent: usize,
    /// the optional rules that apply, with their options
    pub rules: Vec<RuleConfig>,
}

impl Default for Config {
    fn default() -> Config {
        Config { line_length: 120, indent: 4, rules: rules::default_rules() }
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
    if let Some(e) = parse_module(src).1.into_iter().next() {
        return Err(FormatError::Syntax { msg: e.msg, span: e.span });
    }
    let mut doc = Doc::new(src, &tokens);
    layout::normalize(&mut doc);
    rules::apply(&mut doc, &config.rules, Phase::Source);
    loop {
        breaking::break_long_lines(&mut doc, config);
        if !rules::apply(&mut doc, &config.rules, Phase::Layout) {
            break;
        }
    }
    let text = print::print(&doc, config).text;
    check::verify(src, &tokens, &text, &doc).map_err(FormatError::Internal)?;
    Ok(text)
}
