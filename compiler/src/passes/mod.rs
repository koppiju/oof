//! Compiler passes of the oof pipeline, in pipeline order, plus the legacy mini-oof passes in [`legacy`].

#[path = "01_lexer/lexer.rs"]
pub mod lexer;

pub mod legacy;
