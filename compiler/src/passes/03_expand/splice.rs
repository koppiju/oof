//! The text of the `Code` a generator returned (`std.meta::Code::text`): the code with the parts that came from the
//! user's declaration marked (`\x01`..`\x02`), or an error the generator reported (`\x03n:message\x03`).

use crate::datastructures::span::Span;

/// What a generator produced.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Output {
    /// the code, and the ranges of it (relative to its start) that came from the user's declaration
    Code { text: String, user: Vec<Span> },
    /// `meta::error(at, message)`: the location's number in the description, and the message
    Error { at: usize, message: String },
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
    let mut open: Option<usize> = None;
    for c in rendered.chars() {
        match c {
            USER_START => open = Some(text.len()),
            USER_END => {
                if let Some(lo) = open.take() {
                    user.push(Span::new(lo, text.len()));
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
        let out = read("impl P for \x01Opts\x02 { x := \x01a\x02 }");
        let text = "impl P for Opts { x := a }".to_string();
        assert_eq!(out, Output::Code { text, user: vec![Span::new(11, 15), Span::new(23, 24)] });
    }

    #[test]
    fn an_error_discards_the_code() {
        let out = read("impl P { \x032:every field needs `@arg`\x03 }");
        assert_eq!(out, Output::Error { at: 2, message: "every field needs `@arg`".into() });
    }
}
