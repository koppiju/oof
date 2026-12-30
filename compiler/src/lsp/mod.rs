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
//! - [`session`]: the server without threads and streams, for a program that calls it; [`exports`]: the functions
//!   through which the host of the WebAssembly build does so
//! - [`stale`]: which requests the analysis of older texts may answer
//! - [`requests`]: the capabilities and the dispatch of the document requests
//! - [`analysis`]: running the pipeline, collecting the diagnostics of every file and keeping the front end output
//! - [`features`]: the answers to the document requests
//! - [`convert`]: compiler diagnostics and byte offsets to LSP diagnostics and positions
//! - [`library`]: read-only copies of the embedded library sources, so that navigation can open them
//! - [`settings`]: the settings the client gives (e.g. which inlay hints to show)

mod analysis;
// (the WebAssembly build has no use for the threads and streams of the server)
#[cfg_attr(target_family = "wasm", allow(dead_code))]
mod background;
mod convert;
#[cfg(target_family = "wasm")]
mod exports;
mod features;
mod library;
mod library_sources;
mod requests;
#[cfg_attr(target_family = "wasm", allow(dead_code))]
mod server;
mod session;
mod settings;
mod stale;
#[cfg_attr(target_family = "wasm", allow(dead_code))]
mod transport;

pub use features::hover::{literal_hover, word_hovers};
pub use session::Session;

#[cfg(not(target_family = "wasm"))]
use std::io;
use std::ops::Range;

/// What the language server says about a keyword, an attribute or a sigil.
pub struct SyntaxExplanation {
    /// the key of its entry (`catch`, `&mut`, `e else f`), the name of an attribute
    pub key: &'static str,
    /// the bytes that it covers: a sigil with its modifier, an attribute with its arguments
    pub range: Range<usize>,
    /// the hover text, with links to the reference
    pub text: String,
}

/// Explains the keyword, attribute or sigil at the byte `offset` of `source`. It needs the tokens only, so it also
/// explains code that is no program.
pub fn explain_syntax(source: &str, offset: usize) -> Option<SyntaxExplanation> {
    let (hover, span) = features::hover::syntax_at(source, offset)?;
    Some(SyntaxExplanation { key: hover.key(), range: span.lo..span.hi, text: hover.markdown(true) })
}

/// Prepares the language server for the calls of the host ([`exports`]): the WebAssembly build has no threads and
/// cannot wait for input. Returns the exit code 0; the instance stays usable.
#[cfg(target_family = "wasm")]
pub fn main() -> i32 {
    0
}

/// Runs the language server on stdin/stdout until the client exits; returns the process exit code.
#[cfg(not(target_family = "wasm"))]
pub fn main() -> i32 {
    let mut out = transport::Sender::new(io::stdout().lock());
    match server::Server::new(background::Place::Thread).serve(transport::Receiver::new(io::stdin()), &mut out) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("oofc lsp: {e}");
            1
        }
    }
}
