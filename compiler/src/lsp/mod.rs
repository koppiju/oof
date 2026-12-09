//! The language server (`oofc lsp`): speaks the language server protocol on stdin/stdout and shows the diagnostics
//! of the open documents, including every runtime check that hybrid borrow checking could not remove, and answers
//! the navigation and editing requests about them (compiler reference: `docs/compiler-reference/src/editors.md`).
//!
//! The server is not a pass: on every change it reruns the pipeline over the edited programs with the unsaved
//! contents of the open documents ([`crate::passes::resolver::Overlay`]). Requests are answered from the front end
//! (through type checking and the symbol tables); the passes up to hybrid borrow checking run in the background once
//! the edits pause and publish the diagnostics. A run for texts that changed since is cancelled.
//!
//! - [`transport`]: the base protocol (JSON-RPC messages with `Content-Length` headers)
//! - [`server`]: the lifecycle, the document notifications and the scheduling of the analysis
//! - [`background`]: the runs of the front end and the back end in the background, which can be cancelled
//! - [`stale`]: which requests the analysis of older texts may answer
//! - [`requests`]: the capabilities and the dispatch of the document requests
//! - [`analysis`]: running the pipeline, collecting the diagnostics of every file and keeping the front end output
//! - [`features`]: the answers to the document requests
//! - [`convert`]: compiler diagnostics and byte offsets to LSP diagnostics and positions
//! - [`library`]: read-only copies of the embedded library sources, so that navigation can open them
//! - [`settings`]: the settings the client gives (e.g. which inlay hints to show)

mod analysis;
mod background;
mod convert;
mod features;
mod library;
mod requests;
mod server;
mod settings;
mod stale;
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
