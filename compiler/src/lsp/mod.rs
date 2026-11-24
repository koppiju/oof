//! The language server (`oofc lsp`): speaks the language server protocol on stdin/stdout and shows the diagnostics
//! of the open documents, including every runtime check that hybrid borrow checking could not remove
//! (book: `tooling/editors.md`).
//!
//! - [`transport`]: the base protocol (JSON-RPC messages with `Content-Length` headers)
//! - [`convert`]: compiler diagnostics and byte offsets to LSP diagnostics and positions

pub mod convert;
pub mod transport;
