//! The state of the language server and the handling of the messages it understands.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;

use lsp_types::{
    DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams, DocumentSymbolParams,
    DocumentSymbolResponse, GotoDefinitionParams, GotoDefinitionResponse, HoverParams, HoverProviderCapability,
    InitializeResult, Location, LogMessageParams, MessageType, OneOf, PublishDiagnosticsParams, ReferenceParams,
    SaveOptions, ServerCapabilities, ServerInfo, TextDocumentSyncCapability, TextDocumentSyncKind,
    TextDocumentSyncOptions, TextDocumentSyncSaveOptions, Url,
};
use serde::de::DeserializeOwned;
use serde_json::Value;

use crate::passes::resolver::Overlay;

use super::analysis::{self, Analysis, FileDiagnostics};
use super::features::FileView;
use super::transport::{
    Connection, INTERNAL_ERROR, INVALID_PARAMS, INVALID_REQUEST, METHOD_NOT_FOUND, Message, SERVER_NOT_INITIALIZED,
};

/// The requests about a document that the server answers (besides the lifecycle requests).
const DOCUMENT_REQUESTS: [&str; 4] =
    ["textDocument/hover", "textDocument/definition", "textDocument/references", "textDocument/documentSymbol"];

/// Where the server is in the lifecycle of the protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    /// waiting for `initialize`
    Uninitialized,
    Running,
    /// `shutdown` was received; only `exit` follows
    ShutDown,
}

/// The language server: the open documents and the diagnostics published for them.
pub struct Server {
    state: State,
    /// the contents of the open documents, which the pipeline reads instead of the files on disk
    overlay: Overlay,
    /// the open documents, by path
    open: BTreeMap<PathBuf, Url>,
    /// the files that currently have diagnostics in the editor
    published: BTreeSet<Url>,
    /// the last analysis of the open documents, which answers the requests
    analysis: Analysis,
    /// whether the documents changed since the last analysis
    dirty: bool,
}

impl Default for Server {
    fn default() -> Self {
        Server {
            state: State::Uninitialized,
            overlay: Overlay::default(),
            open: BTreeMap::new(),
            published: BTreeSet::new(),
            analysis: Analysis::default(),
            dirty: false,
        }
    }
}

impl Server {
    /// Serves the client on `conn` until `exit` or the end of the input; returns the process exit code (0 after an
    /// orderly `shutdown`/`exit`, 1 otherwise).
    pub fn serve<R: Read, W: Write>(mut self, conn: &mut Connection<R, W>) -> io::Result<i32> {
        while let Some(message) = conn.receive()? {
            match message {
                Message::Request { id, method, params } => self.request(conn, id, &method, params)?,
                Message::Notification { method, .. } if method == "exit" => {
                    return Ok(if self.state == State::ShutDown { 0 } else { 1 });
                }
                Message::Notification { method, params } => self.notification(&method, params),
                Message::Response => {}
            }
            // analyse once a burst of edits has been read, not after every keystroke
            if self.dirty && !conn.has_buffered_input() {
                self.dirty = false;
                self.publish_diagnostics(conn)?;
            }
        }
        Ok(1)
    }

    fn request<R: Read, W: Write>(
        &mut self,
        conn: &mut Connection<R, W>,
        id: Value,
        method: &str,
        params: Value,
    ) -> io::Result<()> {
        match (self.state, method) {
            (State::Uninitialized, "initialize") => {
                self.state = State::Running;
                conn.respond(id, to_value(initialize_result()))
            }
            (State::Uninitialized, _) => {
                conn.respond_error(id, SERVER_NOT_INITIALIZED, "the server is not initialized")
            }
            (State::ShutDown, _) => conn.respond_error(id, INVALID_REQUEST, "the server is shut down"),
            (State::Running, "shutdown") => {
                self.state = State::ShutDown;
                conn.respond(id, Value::Null)
            }
            (State::Running, "initialize") => {
                conn.respond_error(id, INVALID_REQUEST, "the server is already initialized")
            }
            (State::Running, _) if DOCUMENT_REQUESTS.contains(&method) => self.document_request(conn, id, method, params),
            (State::Running, _) => conn.respond_error(id, METHOD_NOT_FOUND, &format!("unsupported request `{method}`")),
        }
    }

    /// Answers a request about a document from the analysis of the current contents of the open documents (which
    /// is brought up to date first). If the server fails on the request, an error is returned.
    fn document_request<R: Read, W: Write>(
        &mut self,
        conn: &mut Connection<R, W>,
        id: Value,
        method: &str,
        params: Value,
    ) -> io::Result<()> {
        if self.dirty {
            self.dirty = false;
            self.publish_diagnostics(conn)?;
        }
        match panic::catch_unwind(AssertUnwindSafe(|| self.answer(method, params))) {
            Ok(Ok(result)) => conn.respond(id, result),
            Ok(Err(message)) => conn.respond_error(id, INVALID_PARAMS, &message),
            Err(_) => conn.respond_error(id, INTERNAL_ERROR, &format!("the server failed on the request `{method}`")),
        }
    }

    /// The result of the document request `method` (one of [`DOCUMENT_REQUESTS`]); an error message if the
    /// parameters are malformed. Requests about files that no analysed program contains have the result `null`.
    fn answer(&self, method: &str, params: Value) -> Result<Value, String> {
        let result = match method {
            "textDocument/hover" => {
                let p: HoverParams = request_params(params)?;
                let at = p.text_document_position_params;
                to_value(self.with_file(&at.text_document.uri, |file| file.hover(at.position)).flatten())
            }
            "textDocument/definition" => {
                let p: GotoDefinitionParams = request_params(params)?;
                let at = p.text_document_position_params;
                let location = self.with_file(&at.text_document.uri, |file| file.definition(at.position)).flatten();
                to_value(location.map(|l| GotoDefinitionResponse::Scalar(self.client_location(l))))
            }
            "textDocument/references" => {
                let p: ReferenceParams = request_params(params)?;
                let at = p.text_document_position;
                let include_declaration = p.context.include_declaration;
                let locations = self.with_file(&at.text_document.uri, |file| file.references(at.position, include_declaration));
                to_value(locations.map(|ls| ls.into_iter().map(|l| self.client_location(l)).collect::<Vec<_>>()))
            }
            "textDocument/documentSymbol" => {
                let p: DocumentSymbolParams = request_params(params)?;
                to_value(self.with_file(&p.text_document.uri, |file| DocumentSymbolResponse::Nested(file.document_symbols())))
            }
            _ => unreachable!("`{method}` is not a document request"),
        };
        Ok(result)
    }

    /// Runs `f` on the file `uri` of the program that owns it; `None` if no analysed program contains the file.
    fn with_file<T>(&self, uri: &Url, f: impl FnOnce(&FileView) -> T) -> Option<T> {
        let path = uri.to_file_path().ok()?;
        let (program, module) = self.analysis.file(&path)?;
        Some(f(&FileView::new(program, module)))
    }

    /// `location` with the URI spelled as the client spelled it (see [`Server::client_uri`]).
    fn client_location(&self, location: Location) -> Location {
        Location { uri: self.client_uri(location.uri), range: location.range }
    }

    /// Handles a notification; unknown notifications and notifications before `initialize` are ignored.
    fn notification(&mut self, method: &str, params: Value) {
        if self.state != State::Running {
            return;
        }
        match method {
            "textDocument/didOpen" => {
                if let Some(p) = parse::<DidOpenTextDocumentParams>(params) {
                    self.set_document(p.text_document.uri, p.text_document.text);
                }
            }
            "textDocument/didChange" => {
                // full synchronization: the last change holds the whole text
                if let Some(p) = parse::<DidChangeTextDocumentParams>(params)
                    && let Some(change) = p.content_changes.into_iter().last()
                {
                    self.set_document(p.text_document.uri, change.text);
                }
            }
            "textDocument/didClose" => {
                if let Some(p) = parse::<DidCloseTextDocumentParams>(params) {
                    self.close_document(&p.text_document.uri);
                }
            }
            // other modules of the program may have changed on disk
            "textDocument/didSave" => self.dirty = true,
            _ => {}
        }
    }

    fn set_document(&mut self, uri: Url, text: String) {
        let Ok(path) = uri.to_file_path() else { return };
        self.overlay.set(path.clone(), text);
        self.open.insert(path, uri);
        self.dirty = true;
    }

    fn close_document(&mut self, uri: &Url) {
        let Ok(path) = uri.to_file_path() else { return };
        self.overlay.remove(&path);
        self.open.remove(&path);
        self.dirty = true;
    }

    /// Analyses the open documents and publishes the diagnostics of every open document and of every other file that
    /// has diagnostics now or had some before (which clears them). If the compiler fails on the input, the
    /// diagnostics shown stay as they are and the failure is logged.
    fn publish_diagnostics<R: Read, W: Write>(&mut self, conn: &mut Connection<R, W>) -> io::Result<()> {
        let roots = self.open.keys().map(PathBuf::as_path);
        let result = panic::catch_unwind(AssertUnwindSafe(|| analysis::analyse(roots, &self.overlay)));
        let Ok(mut analysis) = result else {
            let message = "the compiler failed on the open documents; the diagnostics are not up to date".to_string();
            let params = LogMessageParams { typ: MessageType::ERROR, message };
            return conn.notify("window/logMessage", to_value(params));
        };
        let files = std::mem::take(&mut analysis.diagnostics);
        self.analysis = analysis;
        let mut files: FileDiagnostics = files.into_iter().map(|(uri, d)| (self.client_uri(uri), d)).collect();
        let previous = std::mem::take(&mut self.published);
        for uri in &previous {
            files.entry(uri.clone()).or_default();
        }
        for (uri, diagnostics) in files {
            let is_open = uri.to_file_path().is_ok_and(|path| self.open.contains_key(&path));
            if diagnostics.is_empty() && !previous.contains(&uri) && !is_open {
                continue;
            }
            if !diagnostics.is_empty() {
                self.published.insert(uri.clone());
            }
            let params = PublishDiagnosticsParams { uri, diagnostics, version: None };
            conn.notify("textDocument/publishDiagnostics", to_value(params))?;
        }
        Ok(())
    }

    /// The URI of a file as the client spelled it when it opened the file (clients may escape characters
    /// differently), or `uri` itself for files that are not open.
    fn client_uri(&self, uri: Url) -> Url {
        let open = uri.to_file_path().ok().and_then(|path| self.open.get(&path));
        open.cloned().unwrap_or(uri)
    }
}

/// The capabilities of the server: full document synchronization (diagnostics are pushed), hover, go to
/// definition, find references and document symbols.
fn initialize_result() -> InitializeResult {
    let sync = TextDocumentSyncOptions {
        open_close: Some(true),
        change: Some(TextDocumentSyncKind::FULL),
        save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions { include_text: Some(false) })),
        ..TextDocumentSyncOptions::default()
    };
    InitializeResult {
        capabilities: ServerCapabilities {
            text_document_sync: Some(TextDocumentSyncCapability::Options(sync)),
            hover_provider: Some(HoverProviderCapability::Simple(true)),
            definition_provider: Some(OneOf::Left(true)),
            references_provider: Some(OneOf::Left(true)),
            document_symbol_provider: Some(OneOf::Left(true)),
            ..ServerCapabilities::default()
        },
        server_info: Some(ServerInfo { name: "oofc".into(), version: Some(env!("CARGO_PKG_VERSION").into()) }),
    }
}

/// The parameters of a notification, or `None` if they are malformed (notifications cannot be answered with an
/// error).
fn parse<T: DeserializeOwned>(params: Value) -> Option<T> {
    serde_json::from_value(params).ok()
}

/// The parameters of a request, or the message of the error response if they are malformed.
fn request_params<T: DeserializeOwned>(params: Value) -> Result<T, String> {
    serde_json::from_value(params).map_err(|e| format!("invalid parameters: {e}"))
}

fn to_value(value: impl serde::Serialize) -> Value {
    serde_json::to_value(value).expect("LSP types serialize to JSON")
}
