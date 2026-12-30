//! Doc comments: the `///` lines before a declaration (hover and completion show them, generators get them).

use crate::datastructures::ir::ast::Attribute;

/// The doc comment of the declaration at byte `start` of `source` with the attributes `attrs`: the `///` lines directly
/// before it, in front of the attributes or after them, without the markers (and one space after them). `None` if
/// there are none.
pub fn doc_comment(source: &str, attrs: &[Attribute], start: usize) -> Option<String> {
    let (Some(first), Some(last)) = (attrs.first(), attrs.last()) else { return lines_before(source, start) };
    let after_attributes = || lines_before(source, code_after(source, last.span.hi));
    lines_before(source, first.span.lo.min(start)).or_else(after_attributes)
}

/// The start of the first code after the line comments that follow `offset` in `source`.
fn code_after(source: &str, offset: usize) -> usize {
    let mut rest = source.get(offset..).unwrap_or_default().trim_start();
    while rest.starts_with("//") {
        rest = rest.find('\n').map_or("", |end| rest[end..].trim_start());
    }
    source.len() - rest.len()
}

/// The `///` lines directly before the line that starts with the code at byte `start` of `source`.
fn lines_before(source: &str, start: usize) -> Option<String> {
    let before = source.get(..start)?;
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    if !before[line_start..].trim().is_empty() {
        // the declaration does not start its line (`u32 x, u32 y`)
        return None;
    }
    let mut lines: Vec<&str> = before[..line_start]
        .lines()
        .rev()
        .map(str::trim)
        .take_while(|l| l.starts_with("///"))
        .map(|l| l.trim_start_matches("///"))
        .map(|l| l.strip_prefix(' ').unwrap_or(l))
        .collect();
    lines.reverse();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::ast::Ident;
    use crate::datastructures::span::Span;

    /// The doc comment of the declaration `decl` in `src`, whose attributes are `attrs`.
    fn docs(src: &str, attrs: &[&str], decl: &str) -> Option<String> {
        let attribute = |text: &&str| {
            let lo = src.find(*text).unwrap();
            let span = Span::new(lo, lo + text.len());
            Attribute { name: Ident { name: text.to_string(), span }, args: Vec::new(), span }
        };
        let attrs: Vec<Attribute> = attrs.iter().map(attribute).collect();
        doc_comment(src, &attrs, src.find(decl).unwrap())
    }

    #[test]
    fn doc_comments_are_the_triple_slash_lines_before_a_declaration() {
        let src = "// plain\n/// Adds.\n///\n///  Twice.\nu32 add() {}\n\n/// gap\n\nu0 f() {}\nu32 x, /// no\nu32 y";
        assert_eq!(docs(src, &[], "u32 add"), Some("Adds.\n\n Twice.".into()));
        assert_eq!(docs(src, &[], "u0 f"), None);
        assert_eq!(docs(src, &[], "// plain"), None);
        assert_eq!(docs(src, &[], "u32 y"), None, "the line before is not a doc comment");
        assert_eq!(docs("  /// x\n  u0 g()", &[], "u0 g"), Some("x".into()));
    }

    #[test]
    fn attributes_may_stand_before_and_after_a_doc_comment() {
        assert_eq!(docs("/// x\n@a @b u32 n", &["@a", "@b"], "u32"), Some("x".into()));
        assert_eq!(docs("/// x\n@a\n@b\nu32 n", &["@a", "@b"], "u32"), Some("x".into()));
        assert_eq!(docs("@a // why\n/// x\nu32 n", &["@a"], "u32"), Some("x".into()));
        assert_eq!(docs("u32 m, @a u32 n", &["@a"], "u32 n"), None);
        assert_eq!(docs("@a u32 n", &["@a"], "u32 n"), None);
    }
}
