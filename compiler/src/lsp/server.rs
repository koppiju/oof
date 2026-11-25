//! The state of the language server and the handling of the messages it understands.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;

use lsp_types::{
    DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams, InitializeResult,
    LogMessageParams, MessageType, PublishDiagnosticsParams, SaveOptions, ServerCapabilities, ServerInfo,
    TextDocumentSyncCapability, TextDocumentSyncKind, TextDocumentSyncOptions, TextDocumentSyncSaveOptions, Url,
};
use serde::de::DeserializeOwned;
use serde_json::Value;

use crate::passes::resolver::Overlay;

use super::analysis::{self, FileDiagnostics};
use super::transport::{Connection, INVALID_REQUEST, METHOD_NOT_FOUND, Message, SERVER_NOT_INITIALIZED};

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
        _params: Value,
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
            (State::Running, _) => conn.respond_error(id, METHOD_NOT_FOUND, &format!("unsupported request `{method}`")),
        }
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
        let Ok(files) = result else {
            let message = "the compiler failed on the open documents; the diagnostics are not up to date".to_string();
            let params = LogMessageParams { typ: MessageType::ERROR, message };
            return conn.notify("window/logMessage", to_value(params));
        };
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

/// The capabilities of the server: full document synchronization (diagnostics are pushed).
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

fn to_value(value: impl serde::Serialize) -> Value {
    serde_json::to_value(value).expect("LSP types serialize to JSON")
}
