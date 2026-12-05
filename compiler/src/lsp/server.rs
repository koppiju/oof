//! The state of the language server and the handling of the messages it understands.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{self, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::sync::mpsc;
use std::thread;

use lsp_types::{
    DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams, InitializeResult,
    LogMessageParams, MessageType, PublishDiagnosticsParams, ServerInfo, Url,
};
use serde::de::DeserializeOwned;
use serde_json::Value;

use crate::passes::resolver::Overlay;

use super::analysis::{self, Analysis, BackEndResults, FileDiagnostics};
use super::requests::{self, Documents, RequestError, to_value};
use super::settings::Settings;
use super::transport::{
    INTERNAL_ERROR, INVALID_PARAMS, INVALID_REQUEST, METHOD_NOT_FOUND, Message, REQUEST_FAILED, Receiver,
    SERVER_NOT_INITIALIZED, Sender,
};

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
    /// the settings given by the client
    settings: Settings,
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
            settings: Settings::default(),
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
                if let Some(options) = params.get("initializationOptions") {
                    self.settings.update(options);
                }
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
            (State::Running, _) if requests::is_document_request(method) => self.document_request(out, id, method, params),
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
        let documents =
            Documents { analysis: &self.analysis, open: &self.open, sources: &self.overlay, settings: self.settings };
        match panic::catch_unwind(AssertUnwindSafe(|| documents.answer(method, params))) {
            Ok(Ok(result)) => out.respond(id, result),
            Ok(Err(RequestError::InvalidParams(message))) => out.respond_error(id, INVALID_PARAMS, &message),
            Ok(Err(RequestError::Failed(message))) => out.respond_error(id, REQUEST_FAILED, &message),
            Err(_) => out.respond_error(id, INTERNAL_ERROR, &format!("the server failed on the request `{method}`")),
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
            "workspace/didChangeConfiguration" => {
                if let Some(options) = params.pointer("/settings/oof") {
                    self.settings.update(options);
                }
            }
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
        requests::client_uri(&self.open, uri)
    }
}

/// The answer to `initialize`: the capabilities and the name and version of the server.
fn initialize_result() -> InitializeResult {
    InitializeResult {
        capabilities: requests::capabilities(),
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
