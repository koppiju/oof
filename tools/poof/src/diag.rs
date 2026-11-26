//! Errors in a `poof.toml`: diagnostics of the compiler ([`Diag`]) about the single file
//! [`SingleFile::MODULE`], rendered with its renderer ([`oof::utils::diag::pretty::Renderer`]).

use std::ops::Range;

use oof::datastructures::span::Span;
use oof::utils::diag::Diag;
use oof::utils::diag::pretty::SingleFile;

/// The error `msg` at the byte range `span` of the `poof.toml`, labelled `label` there.
pub fn error(span: Range<usize>, msg: impl Into<String>, label: impl Into<String>) -> Diag {
    let span = Span::new(span.start, span.end);
    Diag::error(SingleFile::MODULE, span, msg).local_label(span, label)
}

/// `items` as a list of code spans for messages: "`a`, `b` or `c`".
pub fn one_of<'a>(items: impl IntoIterator<Item = &'a str>) -> String {
    let items: Vec<String> = items.into_iter().map(|i| format!("`{i}`")).collect();
    match items.split_last() {
        None => String::new(),
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
    }
}

#[cfg(test)]
mod tests {
    use oof::utils::diag::pretty::Renderer;

    use super::*;

    #[test]
    fn errors_render_with_the_excerpt_of_poof_toml() {
        let file = SingleFile { name: "poof.toml", text: "[settings]\nhcb = \"full\"\n" };
        let d = error(11..14, "unknown key `hcb` in `[settings]`", "not a setting")
            .local_label(Span::new(0, 10), "in this table")
            .note("a misspelt key would otherwise be ignored")
            .hint("did you mean `hbc`?");
        let out = Renderer::new(&file, false).render(&d);
        assert!(out.starts_with("Error: unknown key `hcb` in `[settings]`\n"), "{out}");
        assert!(out.contains("poof.toml:2:1"), "{out}");
        assert!(out.contains("not a setting") && out.contains("in this table"), "{out}");
        assert!(out.contains("Note: a misspelt key") && out.contains("Help: did you mean `hbc`?"), "{out}");
    }

    #[test]
    fn lists_alternatives() {
        assert_eq!(one_of(["a"]), "`a`");
        assert_eq!(one_of(["a", "b", "c"]), "`a`, `b` or `c`");
    }
}
