//! `f-string-spacing`: the same spaces in the braces of every f-string, also of the f-strings inside such braces: none
//! (`f"{x}"`), or with the option `spaces` one on each side (`f"{ x }"`). With `spaces`, braces with a format
//! (`{x:>6}`) are kept, because nothing may follow the format.

use crate::passes::lexer::{FHole, FPart, TokenKind, lex};

use super::super::doc::Doc;
use super::{OptionKind, OptionValue, Options, Phase, Rule, RuleOption};

pub const RULE: Rule = Rule {
    name: "f-string-spacing",
    about: "removes the spaces inside the braces of f-strings, or puts one on each side",
    default_on: true,
    options: &[RuleOption {
        name: "spaces",
        about: "whether one space stands on each side of the expression",
        kind: OptionKind::Bool,
        default: OptionValue::Bool(false),
    }],
    phase: Phase::Source,
    apply,
};

fn apply(doc: &mut Doc, options: &Options) -> bool {
    let spaces = options.bool("spaces");
    let mut changed = false;
    for tok in doc.toks.iter_mut().filter(|t| matches!(t.kind, TokenKind::FStr(_))) {
        // lexed again on its own, so that the positions of the holes are positions in the text of the token
        let (tokens, _) = lex(&tok.text);
        let TokenKind::FStr(parts) = &tokens[0].kind else { unreachable!("the text of an f-string") };
        let uniform = uniform_holes(&tok.text, 0, tok.text.len(), parts, spaces);
        changed |= uniform != tok.text;
        tok.text = uniform;
    }
    changed
}

/// The part from `lo` to `hi` of `text`, an f-string with the parts `parts`, with uniform spaces in its holes.
fn uniform_holes(text: &str, lo: usize, hi: usize, parts: &[FPart], spaces: bool) -> String {
    let mut out = String::new();
    let mut pos = lo;
    for part in parts {
        let FPart::Hole(hole) = part else { continue };
        out.push_str(&text[pos..hole.span.lo]);
        out.push_str(&uniform_hole(text, hole, spaces));
        pos = hole.span.hi;
    }
    out.push_str(&text[pos..hi]);
    out
}

/// The hole `hole` of `text` with uniform spaces, also in the f-strings of its expression.
fn uniform_hole(text: &str, hole: &FHole, spaces: bool) -> String {
    let (lo, hi) = (hole.span.lo + 1, hole.span.hi - 1);
    // the expression ends at the `}` or at the `:` of the format
    let end = hole.tokens.last().map_or(hi, |eof| eof.loc.lo);
    let mut expr = String::new();
    let mut pos = lo;
    for t in &hole.tokens {
        if let TokenKind::FStr(parts) = &t.kind {
            expr.push_str(&text[pos..t.loc.lo]);
            expr.push_str(&uniform_holes(text, t.loc.lo, t.loc.hi, parts, spaces));
            pos = t.loc.hi;
        }
    }
    expr.push_str(&text[pos..end]);
    let (trimmed, format) = (expr.trim(), &text[end..hi]);
    match spaces {
        true if format.is_empty() => format!("{{ {trimmed} }}"),
        true => format!("{{{expr}{format}}}"),
        // `{{` would be a plain brace
        false if trimmed.starts_with('{') => format!("{{ {trimmed}{format}}}"),
        false => format!("{{{trimmed}{format}}}"),
    }
}
