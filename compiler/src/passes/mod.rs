//! Compiler passes of the oof pipeline, in pipeline order, plus the legacy mini-oof passes in [`legacy`].

#[path = "01_lexer/lexer.rs"]
pub mod lexer;

#[path = "02_parser/parser.rs"]
pub mod parser;

#[path = "03_resolver/resolver.rs"]
pub mod resolver;

pub mod legacy;
