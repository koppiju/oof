//! The state of the language server and the handling of the messages it understands.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{self, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::sync::mpsc;
use std::thread;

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

use super::analysis::{self, Analysis, BackEndResults, FileDiagnostics};
use super::features::FileView;
use super::transport::{
    INTERNAL_ERROR, INVALID_PARAMS, INVALID_REQUEST, METHOD_NOT_FOUND, Message, Receiver, SERVER_NOT_INITIALIZED,
    Sender,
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

/// What the main loop of the server waits for.
enum Event {
    /// the next message of the client (`None` at the end of the input)
    Message(io::Result<Option<Message>>),
    /// the back end of the analysis `generation` finished (`None` if the compiler failed on it)
    Checked { generation: u64, results: Option<BackEndResults> },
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
    /// whether the documents changed since the last analysis (its front end is out of date)
    dirty: bool,
    /// counts the analyses, so that the results of a back end that finished after the next analysis are dropped
    generation: u64,
    /// whether a back end runs in the background
    checking: bool,
    /// whether the diagnostics of the last analysis are yet to be published
    unpublished: bool,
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
            generation: 0,
            checking: false,
            unpublished: false,
        }
    }
}

impl Server {
    /// Serves the client (messages from `input`, answers to `out`) until `exit` or the end of the input; returns the
    /// process exit code (0 after an orderly `shutdown`/`exit`, 1 otherwise).
    ///
    /// The messages are read by a thread of their own, and the back end runs in the background, so that requests are
    /// answered while hybrid borrow checking runs. A complete check starts once a burst of edits and requests has
    /// been handled, not after every keystroke.
    pub fn serve<R: Read + Send + 'static, W: Write>(mut self, input: Receiver<R>, out: &mut Sender<W>) -> io::Result<i32> {
        let (events, inbox) = mpsc::channel();
        spawn_reader(input, events.clone());
        let mut queue = VecDeque::new();
        loop {
            queue.extend(inbox.try_iter());
            if queue.is_empty() {
                self.check_in_background(out, &events)?;
                queue.push_back(inbox.recv().expect("the server holds a sender of its events"));
            }
            match queue.pop_front().expect("an event is queued") {
                Event::Message(message) => match message? {
                    None => return Ok(1),
                    Some(message) => {
                        if let Some(code) = self.message(out, message)? {
                            return Ok(code);
                        }
                    }
                },
                Event::Checked { generation, results } => self.checked(out, generation, results)?,
            }
        }
    }

    /// Handles a message; returns the exit code once the client exits.
    fn message<W: Write>(&mut self, out: &mut Sender<W>, message: Message) -> io::Result<Option<i32>> {
        match message {
            Message::Request { id, method, params } => self.request(out, id, &method, params)?,
            Message::Notification { method, .. } if method == "exit" => {
                return Ok(Some(if self.state == State::ShutDown { 0 } else { 1 }));
            }
            Message::Notification { method, params } => self.notification(&method, params),
            Message::Response => {}
        }
        Ok(None)
    }

    fn request<W: Write>(
        &mut self,
        out: &mut Sender<W>,
        id: Value,
        method: &str,
        params: Value,
    ) -> io::Result<()> {
        match (self.state, method) {
            (State::Uninitialized, "initialize") => {
                self.state = State::Running;
                out.respond(id, to_value(initialize_result()))
            }
            (State::Uninitialized, _) => {
                out.respond_error(id, SERVER_NOT_INITIALIZED, "the server is not initialized")
            }
            (State::ShutDown, _) => out.respond_error(id, INVALID_REQUEST, "the server is shut down"),
            (State::Running, "shutdown") => {
                self.state = State::ShutDown;
                out.respond(id, Value::Null)
            }
            (State::Running, "initialize") => {
                out.respond_error(id, INVALID_REQUEST, "the server is already initialized")
            }
            (State::Running, _) if DOCUMENT_REQUESTS.contains(&method) => self.document_request(out, id, method, params),
            (State::Running, _) => out.respond_error(id, METHOD_NOT_FOUND, &format!("unsupported request `{method}`")),
        }
    }

    /// Answers a request about a document from the front end analysis of the current contents of the open documents
    /// (which is brought up to date first; hybrid borrow checking runs later). If the server fails on the request, an
    /// error is returned.
    fn document_request<W: Write>(
        &mut self,
        out: &mut Sender<W>,
        id: Value,
        method: &str,
        params: Value,
    ) -> io::Result<()> {
        self.refresh(out)?;
        match panic::catch_unwind(AssertUnwindSafe(|| self.answer(method, params))) {
            Ok(Ok(result)) => out.respond(id, result),
            Ok(Err(message)) => out.respond_error(id, INVALID_PARAMS, &message),
            Err(_) => out.respond_error(id, INTERNAL_ERROR, &format!("the server failed on the request `{method}`")),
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

    /// Runs the front end on the open documents if they changed since the last analysis. If the compiler fails on the
    /// input, the last analysis stays and the failure is logged.
    fn refresh<W: Write>(&mut self, out: &mut Sender<W>) -> io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        self.dirty = false;
        let roots = self.open.keys().map(PathBuf::as_path);
        match panic::catch_unwind(AssertUnwindSafe(|| analysis::analyse(roots, &self.overlay))) {
            Ok(analysis) => {
                self.analysis = analysis;
                self.generation += 1;
                self.unpublished = true;
                Ok(())
            }
            Err(_) => log_error(out, "the compiler failed on the open documents; the analysis is not up to date"),
        }
    }

    /// Brings the analysis up to date and starts its back end in a thread (unless one is running), or publishes the
    /// diagnostics of the analysis if it needs no back end.
    fn check_in_background<W: Write>(&mut self, out: &mut Sender<W>, events: &mpsc::Sender<Event>) -> io::Result<()> {
        if self.checking {
            return Ok(());
        }
        self.refresh(out)?;
        match self.analysis.back_end_job() {
            Some(job) => {
                self.checking = true;
                let (generation, events) = (self.generation, events.clone());
                thread::spawn(move || {
                    let results = panic::catch_unwind(AssertUnwindSafe(|| job.run())).ok();
                    // the server stops listening when it exits
                    let _ = events.send(Event::Checked { generation, results });
                });
                Ok(())
            }
            None if self.unpublished => self.publish_diagnostics(out),
            None => Ok(()),
        }
    }

    /// Takes over the results of a back end and publishes the diagnostics, unless the documents were analysed again
    /// meanwhile.
    fn checked<W: Write>(&mut self, out: &mut Sender<W>, generation: u64, results: Option<BackEndResults>) -> io::Result<()> {
        self.checking = false;
        if generation != self.generation {
            return Ok(());
        }
        match results {
            Some(results) => self.analysis.apply(results),
            None => log_error(out, "the compiler failed on the open documents; the diagnostics are not complete")?,
        }
        self.publish_diagnostics(out)
    }

    /// Publishes the diagnostics of every open document and of every other file that has diagnostics now or had some
    /// before (which clears them).
    fn publish_diagnostics<W: Write>(&mut self, out: &mut Sender<W>) -> io::Result<()> {
        self.unpublished = false;
        let files = self.analysis.diagnostics();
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
            out.notify("textDocument/publishDiagnostics", to_value(params))?;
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

/// Reads the messages of `input` in a thread of its own and sends them to the main loop, up to the end of the input
/// or the first error.
fn spawn_reader<R: Read + Send + 'static>(mut input: Receiver<R>, events: mpsc::Sender<Event>) {
    thread::spawn(move || {
        loop {
            let message = input.receive();
            let last = !matches!(message, Ok(Some(_)));
            if events.send(Event::Message(message)).is_err() || last {
                break;
            }
        }
    });
}

/// Logs `message` as an error in the client.
fn log_error<W: Write>(out: &mut Sender<W>, message: &str) -> io::Result<()> {
    let params = LogMessageParams { typ: MessageType::ERROR, message: message.to_string() };
    out.notify("window/logMessage", to_value(params))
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
