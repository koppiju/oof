//! The language server (`oofc lsp`): speaks the language server protocol on stdin/stdout and shows the diagnostics
//! of the open documents, including every runtime check that hybrid borrow checking could not remove, and answers
//! hover, go to definition, find references and document symbol requests (compiler reference:
//! `docs/compiler-reference/src/editors.md`).
//!
//! The server is not a pass: on every change it reruns the pipeline over the edited programs, through hybrid
//! borrow checking, with the unsaved contents of the open documents ([`crate::passes::resolver::Overlay`]); the
//! requests are answered from the symbol tables of the last run.
//!
//! - [`transport`]: the base protocol (JSON-RPC messages with `Content-Length` headers)
//! - [`server`]: the lifecycle, the document notifications and the dispatch of the requests
//! - [`analysis`]: running the pipeline, collecting the diagnostics of every file and keeping the symbol tables
//! - [`features`]: hover, go to definition, find references and document symbols
//! - [`convert`]: compiler diagnostics and byte offsets to LSP diagnostics and positions

mod analysis;
mod convert;
mod features;
mod server;
mod transport;

use std::io;

/// Runs the language server on stdin/stdout until the client exits; returns the process exit code.
pub fn main() -> i32 {
    let mut out = transport::Sender::new(io::stdout().lock());
    match server::Server::default().serve(transport::Receiver::new(io::stdin()), &mut out) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("oofc lsp: {e}");
            1
        }
    }
}
