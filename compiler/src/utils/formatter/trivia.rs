//! The trivia between two tokens: comments and line breaks. The lexer skips them for the compiler; the formatter
//! scans the gaps between the tokens again ([`scan_gap`]), so that normal compilation pays nothing for them.

use crate::passes::lexer::comment_len;

/// A comment in the gap between two tokens.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comment {
    /// the text of the comment, from `//` or `/*` on (without the line break ending a line comment)
    pub text: String,
    /// the line breaks between the previous token (or comment) and the comment
    pub newlines_before: usize,
    /// the spaces and tabs before the comment on its line
    pub spaces_before: usize,
}

impl Comment {
    /// Whether it is a line comment (`//`), which the next token must follow on a new line.
    pub fn is_line_comment(&self) -> bool {
        self.text.starts_with("//")
    }

    /// The width of the comment after a token on its line, with the spaces before it.
    pub fn width(&self) -> usize {
        self.spaces_before.max(1) + self.text.chars().count()
    }
}

/// The trivia of a gap between two tokens.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Gap {
    /// the comments, in order
    pub comments: Vec<Comment>,
    /// the line breaks between the last comment (or the previous token) and the next token
    pub newlines_after: usize,
    /// the spaces and tabs before the next token on its line
    pub spaces_after: usize,
}

/// The trivia of `gap`, the source text between two tokens. `gap` holds only whitespace and complete comments (the
/// lexer reported no error for it).
pub fn scan_gap(gap: &str) -> Gap {
    let bytes = gap.as_bytes();
    let (mut pos, mut newlines, mut spaces) = (0, 0, 0);
    let mut comments = Vec::new();
    while pos < bytes.len() {
        match bytes[pos] {
            b'\n' => (newlines, spaces) = (newlines + 1, 0),
            b' ' | b'\t' => spaces += 1,
            b'\r' => {}
            _ => {
                let len = match comment_len(&bytes[pos..]) {
                    Some(Ok(len) | Err(len)) => len,
                    None => unreachable!("only whitespace and comments lie between tokens"),
                };
                let text = gap[pos..pos + len].trim_end_matches('\r').to_string();
                comments.push(Comment { text, newlines_before: newlines, spaces_before: spaces });
                (newlines, spaces) = (0, 0);
                pos += len;
                continue;
            }
        }
        pos += 1;
    }
    Gap { comments, newlines_after: newlines, spaces_after: spaces }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn comment(text: &str, newlines_before: usize, spaces_before: usize) -> Comment {
        Comment { text: text.to_string(), newlines_before, spaces_before }
    }

    #[test]
    fn whitespace_only() {
        assert_eq!(scan_gap(""), Gap::default());
        assert_eq!(scan_gap("  \n\n    "), Gap { comments: vec![], newlines_after: 2, spaces_after: 4 });
        assert_eq!(scan_gap("\r\n\t"), Gap { comments: vec![], newlines_after: 1, spaces_after: 1 });
    }

    #[test]
    fn line_and_block_comments_with_their_positions() {
        let gap = scan_gap("  // trailing\r\n\n    /* a /* nested */ b */ /* c */\n  ");
        let expected = vec![
            comment("// trailing", 0, 2),
            comment("/* a /* nested */ b */", 2, 4),
            comment("/* c */", 0, 1),
        ];
        assert_eq!(gap, Gap { comments: expected, newlines_after: 1, spaces_after: 2 });
        assert!(gap.comments[0].is_line_comment() && !gap.comments[1].is_line_comment());
    }

    #[test]
    fn multi_line_block_comments_keep_their_text() {
        let gap = scan_gap(" /* one\n   two */\n");
        assert_eq!(gap.comments, vec![comment("/* one\n   two */", 0, 1)]);
        assert_eq!(gap.newlines_after, 1);
    }
}
