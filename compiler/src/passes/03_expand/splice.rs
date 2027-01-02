//! The text of the `Code` a generator returned (`std.meta::Code::text`): the code with the parts that came from the
//! user's declaration marked (`\x01`..`\x02`, a default value `\x01\x01`..`\x02`), or an error the generator reported (`\x03n:message\x03`).

use crate::datastructures::span::Span;

/// What a generator produced.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Output {
    /// the code, and the parts of it that came from the user's declaration
    Code { text: String, user: Vec<UserPart> },
    /// `meta::error(at, message)`: the location's number in the description, and the message
    Error { at: usize, message: String },
}

/// A part of the code that came from the user's declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct UserPart {
    /// the range, relative to the start of the code
    pub(super) span: Span,
    /// it is an expression that stands for itself (`Origin::UserExpr`)
    pub(super) is_expr: bool,
    /// where the user wrote it, if it is found there (`parts::locate`)
    pub(super) written: Option<Span>,
    /// the user wrote it as code (a type, a default value, a condition), not as the content of a text
    pub(super) is_code: bool,
}

const USER_START: char = '\x01';
const USER_END: char = '\x02';
const ERROR: char = '\x03';

/// Reads the rendered text `rendered` (see the module documentation). The first error wins over any code.
pub(super) fn read(rendered: &str) -> Output {
    if let Some(start) = rendered.find(ERROR) {
        let rest = &rendered[start + 1..];
        let body = rest.split(ERROR).next().unwrap_or_default();
        let (at, message) = body.split_once(':').unwrap_or(("0", body));
        return Output::Error { at: at.parse().unwrap_or(0), message: message.to_string() };
    }
    let mut text = String::with_capacity(rendered.len());
    let mut user = Vec::new();
    // the start of the part being read, and whether it is an expression
    let mut open: Option<(usize, bool)> = None;
    for c in rendered.chars() {
        match c {
            USER_START => open = Some((text.len(), open.is_some())),
            USER_END => {
                if let Some((lo, is_expr)) = open.take() {
                    user.push(UserPart { span: Span::new(lo, text.len()), is_expr, written: None, is_code: false });
                }
            }
            _ => text.push(c),
        }
    }
    Output::Code { text, user }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn user_code_is_unmarked_and_located() {
        let out = read("impl P for \x01Opts\x02 { x := \x01\x01a\x02 }");
        let text = "impl P for Opts { x := a }".to_string();
        let part = |lo, hi, is_expr| UserPart { span: Span::new(lo, hi), is_expr, written: None, is_code: false };
        assert_eq!(out, Output::Code { text, user: vec![part(11, 15, false), part(23, 24, true)] });
    }

    #[test]
    fn an_error_discards_the_code() {
        let out = read("impl P { \x032:every field needs `@arg`\x03 }");
        assert_eq!(out, Output::Error { at: 2, message: "every field needs `@arg`".into() });
    }
}
