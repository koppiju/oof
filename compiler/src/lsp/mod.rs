//! The language server (`oofc lsp`): speaks the language server protocol on stdin/stdout and shows the diagnostics
//! of the open documents, including every runtime check that hybrid borrow checking could not remove
//! (compiler reference: `docs/compiler-reference/src/editors.md`).
//!
//! The server is not a pass: on every change it reruns the pipeline over the edited programs, through hybrid
//! borrow checking, with the unsaved contents of the open documents ([`crate::passes::resolver::Overlay`]).
//!
//! - [`transport`]: the base protocol (JSON-RPC messages with `Content-Length` headers)
//! - [`server`]: the lifecycle and the document notifications
//! - [`analysis`]: running the pipeline and collecting the diagnostics of every file
//! - [`convert`]: compiler diagnostics and byte offsets to LSP diagnostics and positions

mod analysis;
mod convert;
mod server;
mod transport;

use std::io;

/// Runs the language server on stdin/stdout until the client exits; returns the process exit code.
pub fn main() -> i32 {
    let mut conn = transport::Connection::new(io::stdin(), io::stdout().lock());
    match server::Server::default().serve(&mut conn) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("oofc lsp: {e}");
            1
        }
    }
}
