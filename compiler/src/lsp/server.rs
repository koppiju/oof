//! The state of the language server, the handling of the messages it understands and the scheduling of the
//! analysis.

use std::collections::{BTreeMap, VecDeque};
use std::io::{self, Read, Write};
use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use lsp_types::{
    Diagnostic, DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams, InitializeResult,
    LogMessageParams, MessageType, PublishDiagnosticsParams, ServerInfo, TextDocumentItem, Url,
    VersionedTextDocumentIdentifier,
};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

use crate::passes::resolver::Overlay;

use super::analysis::{FileDiagnostics, Snapshot};
use super::background::{Kind, Outcome, Place, Run};
use super::requests::{self, Documents, RequestError, to_value};
use super::settings::Settings;
use super::stale::Change;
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

/// What the client supports beyond the requests every client must handle (from the capabilities it gives in
/// `initialize`).
#[derive(Debug, Clone, Copy, Default)]
struct ClientSupport {
    /// the client asks for the inlay hints again when the server sends `workspace/inlayHint/refresh`
    inlay_hint_refresh: bool,
    /// the client asks for the code lenses again when the server sends `workspace/codeLens/refresh`
    code_lens_refresh: bool,
}

impl ClientSupport {
    /// The support the client announces in the parameters of `initialize`.
    fn of(params: &Value) -> Self {
        let flag = |pointer: &str| params.pointer(pointer).and_then(Value::as_bool).unwrap_or(false);
        ClientSupport {
            inlay_hint_refresh: flag("/capabilities/workspace/inlayHint/refreshSupport"),
            code_lens_refresh: flag("/capabilities/workspace/codeLens/refreshSupport"),
        }
    }
}

/// What the server reacts to.
pub enum Event {
    /// the next message of the client (`None` at the end of the input)
    Message(io::Result<Option<Message>>),
    /// the run in the background for the texts of the generation `generation` ended
    Finished { generation: u64, outcome: Outcome },
}

/// The events of the server: the channel the reader thread and the runs send them to, and the events taken from
/// it but not handled yet.
pub struct Mailbox {
    sender: mpsc::Sender<Event>,
    inbox: mpsc::Receiver<Event>,
    queue: VecDeque<Event>,
}

impl Mailbox {
    pub fn new() -> Self {
        let (sender, inbox) = mpsc::channel();
        Mailbox { sender, inbox, queue: VecDeque::new() }
    }

    /// The next event that has arrived already, if any.
    pub fn arrived(&mut self) -> Option<Event> {
        self.queue.extend(self.inbox.try_iter());
        self.queue.pop_front()
    }

    /// Waits for the next event, at most until `deadline` (`None` once it passed).
    fn wait(&mut self, deadline: Option<Instant>) -> Option<Event> {
        match deadline {
            // the mailbox holds a sender, so the channel stays connected
            Some(deadline) => self.inbox.recv_timeout(deadline.saturating_duration_since(Instant::now())).ok(),
            None => Some(self.inbox.recv().expect("the server holds a sender of its events")),
        }
    }

    /// Waits for the end of the run in the background; the messages that arrive meanwhile stay queued.
    fn wait_for_run(&mut self) -> (u64, Outcome) {
        loop {
            let position = self.queue.iter().position(|e| matches!(e, Event::Finished { .. }));
            if let Some(Event::Finished { generation, outcome }) = position.and_then(|i| self.queue.remove(i)) {
                return (generation, outcome);
            }
            let event = self.inbox.recv().expect("the server holds a sender of its events");
            self.queue.push_back(event);
        }
    }

    /// The callback that reports the outcome of a run for the texts of `generation` to the main loop.
    fn notifier(&self, generation: u64) -> impl FnOnce(Outcome) + Send + 'static {
        let sender = self.sender.clone();
        // the server stops listening when it exits
        move |outcome| drop(sender.send(Event::Finished { generation, outcome }))
    }
}

/// The files whose diagnostics are published.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Scope {
    All,
    /// only those whose diagnostics differ from what the editor shows
    Changed,
}

/// The language server: the open documents, their last analysis and the diagnostics published for them.
///
/// Every edit counts as a new generation of the texts. The front end of the newest generation runs in the background
/// right away; requests are answered from the last analysis, or wait for the newest one where an older one could
/// answer wrongly ([`stale`]). The back end, which yields the diagnostics, starts once the texts stayed unchanged for
/// the delay of the settings; an edit cancels the run of an older generation.
pub struct Server {
    state: State,
    /// the contents of the open documents, which the pipeline reads instead of the files on disk
    overlay: Overlay,
    /// the open documents, by path: the URI and the version of the text that the client gave
    open: BTreeMap<PathBuf, VersionedTextDocumentIdentifier>,
    /// the diagnostics in the editor, for the files that have some
    published: BTreeMap<Url, Vec<Diagnostic>>,
    /// the last front end analysis, which answers the requests
    current: Snapshot,
    /// the generation of the texts in `overlay`: counts the changes of the documents
    edits: u64,
    /// the newest generation whose front end failed (it is not tried again)
    failed: Option<u64>,
    /// when the diagnostics of the newest texts are due (`None` once their check started)
    due: Option<Instant>,
    /// the run in the background, if any
    run: Option<Run>,
    /// where the runs work
    place: Place,
    /// the document edited last, whose diagnostics are published first
    last_edited: Option<PathBuf>,
    /// the settings given by the client
    settings: Settings,
    /// what the client supports
    client: ClientSupport,
    /// how many requests the server sent to the client (their ids count them)
    requests_sent: u64,
}

impl Server {
    /// A server whose runs work at `place`, before the client initializes it.
    pub fn new(place: Place) -> Self {
        Server {
            state: State::Uninitialized,
            overlay: Overlay::default(),
            open: BTreeMap::new(),
            published: BTreeMap::new(),
            current: Snapshot::default(),
            edits: 0,
            failed: None,
            due: None,
            run: None,
            place,
            last_edited: None,
            settings: Settings::default(),
            client: ClientSupport::default(),
            requests_sent: 0,
        }
    }

    /// Serves the client (messages from `input`, answers to `out`) until `exit` or the end of the input; returns the
    /// process exit code (0 after an orderly `shutdown`/`exit`, 1 otherwise).
    ///
    /// The messages are read by a thread of their own, and the analysis runs in the background, so that requests
    /// are answered while the program is checked.
    pub fn serve<R: Read + Send + 'static, W: Write>(mut self, input: Receiver<R>, out: &mut Sender<W>) -> io::Result<i32> {
        let mut mailbox = Mailbox::new();
        spawn_reader(input, mailbox.sender.clone());
        loop {
            let event = match mailbox.arrived() {
                Some(event) => event,
                None => {
                    self.schedule(out, &mailbox)?;
                    match mailbox.wait(self.wake_up()) {
                        Some(event) => event,
                        None => continue,
                    }
                }
            };
            if let Some(code) = self.handle(out, &mut mailbox, event)? {
                return Ok(code);
            }
        }
    }

    /// Handles an event; returns the exit code once the client exits or the input ends.
    pub fn handle<W: Write>(
        &mut self,
        out: &mut Sender<W>,
        mailbox: &mut Mailbox,
        event: Event,
    ) -> io::Result<Option<i32>> {
        match event {
            Event::Message(message) => match message? {
                None => Ok(Some(1)),
                Some(message) => self.message(out, mailbox, message),
            },
            Event::Finished { generation, outcome } => self.finished(out, generation, outcome).map(|()| None),
        }
    }

    /// Handles a message; returns the exit code once the client exits.
    fn message<W: Write>(&mut self, out: &mut Sender<W>, mailbox: &mut Mailbox, message: Message) -> io::Result<Option<i32>> {
        match message {
            Message::Request { id, method, params } => self.request(out, mailbox, id, &method, params)?,
            Message::Notification { method, .. } if method == "exit" => {
                return Ok(Some(if self.state == State::ShutDown { 0 } else { 1 }));
            }
            Message::Notification { method, params } => self.notification(out, &method, params)?,
            Message::Response => {}
        }
        Ok(None)
    }

    fn request<W: Write>(
        &mut self,
        out: &mut Sender<W>,
        mailbox: &mut Mailbox,
        id: Value,
        method: &str,
        params: Value,
    ) -> io::Result<()> {
        match (self.state, method) {
            (State::Uninitialized, "initialize") => {
                self.state = State::Running;
                self.client = ClientSupport::of(&params);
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
            (State::Running, "workspace/executeCommand") => match requests::command_edit(params) {
                Ok(edit) => {
                    self.send_request(out, "workspace/applyEdit", to_value(edit))?;
                    out.respond(id, Value::Null)
                }
                Err(error) => respond(out, id, method, Ok(Err(error))),
            },
            (State::Running, _) if requests::is_document_request(method) => {
                self.document_request(out, mailbox, id, method, params)
            }
            (State::Running, _) => out.respond_error(id, METHOD_NOT_FOUND, &format!("unsupported request `{method}`")),
        }
    }

    /// Answers a request about a document from the front end analysis: from the last one if it may answer the
    /// request although the texts changed since ([`stale`]), otherwise from the analysis of the newest texts (which
    /// is brought up to date first; hybrid borrow checking runs later). If the server fails on the request, an error
    /// is returned.
    fn document_request<W: Write>(
        &mut self,
        out: &mut Sender<W>,
        mailbox: &mut Mailbox,
        id: Value,
        method: &str,
        params: Value,
    ) -> io::Result<()> {
        if self.current.generation != self.edits {
            let change = Change::between(&self.current.sources, &self.overlay);
            let uri = params.pointer("/textDocument/uri").and_then(Value::as_str).unwrap_or_default();
            if change.may_answer(method, &params) {
                let answer = self.answer(method, params.clone());
                if let Ok(Ok(result)) = &answer
                    && change.keeps(uri, result)
                {
                    return respond(out, id, method, answer);
                }
            }
        }
        self.refresh(out, mailbox)?;
        let answer = self.answer(method, params);
        respond(out, id, method, answer)
    }

    /// The answer to the document request `method` from the current analysis (`Err` if the server failed on it).
    fn answer(&self, method: &str, params: Value) -> thread::Result<Result<Value, RequestError>> {
        let documents = Documents {
            analysis: &self.current.analysis,
            open: &self.open,
            sources: &self.current.sources,
            settings: self.settings,
        };
        panic::catch_unwind(AssertUnwindSafe(|| documents.answer(method, params)))
    }

    /// Handles a notification; unknown notifications and notifications before `initialize` are ignored.
    fn notification<W: Write>(&mut self, out: &mut Sender<W>, method: &str, params: Value) -> io::Result<()> {
        if self.state != State::Running {
            return Ok(());
        }
        match method {
            "textDocument/didOpen" => {
                if let Some(p) = parse::<DidOpenTextDocumentParams>(params) {
                    let TextDocumentItem { uri, version, text, .. } = p.text_document;
                    self.set_document(VersionedTextDocumentIdentifier { uri, version }, text, Duration::ZERO);
                }
            }
            "textDocument/didChange" => {
                // full synchronization: the last change holds the whole text
                if let Some(p) = parse::<DidChangeTextDocumentParams>(params)
                    && let Some(change) = p.content_changes.into_iter().last()
                {
                    self.set_document(p.text_document, change.text, self.settings.diagnostics_delay);
                }
            }
            "textDocument/didClose" => {
                if let Some(p) = parse::<DidCloseTextDocumentParams>(params) {
                    self.close_document(&p.text_document.uri);
                }
            }
            // other modules of the program may have changed on disk
            "textDocument/didSave" => self.changed(None, Duration::ZERO),
            "workspace/didChangeConfiguration" => {
                if let Some(options) = params.pointer("/settings/oof") {
                    let before = self.settings;
                    self.settings.update(options);
                    if self.settings.checks_differ(&before) {
                        self.changed(None, Duration::ZERO);
                    }
                    // the settings decide which hints and lenses show
                    self.refresh_views(out)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Takes over the text of a document; its diagnostics are due after `delay`.
    fn set_document(&mut self, document: VersionedTextDocumentIdentifier, text: String, delay: Duration) {
        let Ok(path) = document.uri.to_file_path() else { return };
        self.overlay.set(path.clone(), text);
        self.open.insert(path.clone(), document);
        self.changed(Some(path), delay);
    }

    fn close_document(&mut self, uri: &Url) {
        let Ok(path) = uri.to_file_path() else { return };
        self.overlay.remove(&path);
        self.open.remove(&path);
        self.changed(None, Duration::ZERO);
    }

    /// Starts a new generation of the texts (after an edit of the document `edited`, if known): the run of the
    /// older texts is cancelled, and the diagnostics are due after `delay`.
    fn changed(&mut self, edited: Option<PathBuf>, delay: Duration) {
        self.edits += 1;
        self.due = Some(Instant::now() + delay);
        if let Some(run) = &self.run {
            run.cancel();
        }
        if edited.is_some() {
            self.last_edited = edited;
        }
    }

    /// The open documents, the roots of the analysed programs: the roots of the complete programs of the last
    /// analysis first, so that the documents they contain are not checked on their own again (a module checked before
    /// the program that contains it is checked in vain: the program takes over its diagnostics and requests).
    fn roots(&self) -> Vec<PathBuf> {
        let is_complete = |path: &PathBuf| self.current.analysis.is_complete_root(path);
        let (mut roots, others): (Vec<PathBuf>, Vec<PathBuf>) = self.open.keys().cloned().partition(is_complete);
        roots.extend(others);
        roots
    }

    /// Brings the analysis up to the newest texts for a request: waits for the front end of the newest texts if it
    /// runs in the background, otherwise runs it here. If the compiler fails on the input, the last analysis stays
    /// and the failure is logged.
    fn refresh<W: Write>(&mut self, out: &mut Sender<W>, mailbox: &mut Mailbox) -> io::Result<()> {
        let edits = self.edits;
        let newest = |run: &Run| run.kind == Kind::FrontEnd && run.generation == edits;
        while self.current.generation != self.edits && self.run.as_ref().is_some_and(newest) {
            let (generation, outcome) = mailbox.wait_for_run();
            self.finished(out, generation, outcome)?;
        }
        if self.current.generation == self.edits || self.failed == Some(self.edits) {
            return Ok(());
        }
        let (generation, roots, sources) = (self.edits, self.roots(), self.overlay.clone());
        match panic::catch_unwind(AssertUnwindSafe(|| Snapshot::analyse(generation, &roots, sources))) {
            Ok(snapshot) => self.take_over(snapshot),
            Err(_) => self.front_end_failed(out, generation)?,
        }
        Ok(())
    }

    /// Starts the next run in the background, unless one is running: the front end of the newest texts if the
    /// analysis is older, otherwise the back end once the diagnostics are due (or publishes the diagnostics if the
    /// analysis needs no back end). Once the errors of a program are published, the run that finds what holds despite
    /// them follows.
    pub fn schedule<W: Write>(&mut self, out: &mut Sender<W>, mailbox: &Mailbox) -> io::Result<()> {
        if self.run.is_some() {
            return Ok(());
        }
        if self.current.generation != self.edits && self.failed != Some(self.edits) {
            let notify = mailbox.notifier(self.edits);
            self.run = Some(Run::analyse(self.place, self.edits, self.roots(), self.overlay.clone(), notify));
            return Ok(());
        }
        if self.due.is_some_and(|due| due > Instant::now()) {
            return Ok(());
        }
        if self.due.is_none() {
            self.start_rest(mailbox);
            return Ok(());
        }
        self.due = None;
        if self.current.generation != self.edits {
            // the front end failed on the newest texts
            return Ok(());
        }
        match self.current.analysis.back_end_job(self.settings.options()) {
            Some(job) => self.run = Some(Run::check(self.place, self.edits, job, mailbox.notifier(self.edits))),
            None => {
                self.publish_diagnostics(out)?;
                self.start_rest(mailbox);
            }
        }
        Ok(())
    }

    /// Starts the search for what holds in the programs with errors despite them, if it has not run yet. The
    /// diagnostics of the current analysis are published.
    fn start_rest(&mut self, mailbox: &Mailbox) {
        if self.current.generation == self.edits
            && let Some(job) = self.current.analysis.rest_job(self.settings.options())
        {
            self.run = Some(Run::check_rest(self.place, self.edits, job, mailbox.notifier(self.edits)));
        }
    }

    /// When the main loop has to wake up without an event: when the diagnostics are due while nothing runs.
    pub fn wake_up(&self) -> Option<Instant> {
        self.due.filter(|_| self.run.is_none())
    }

    /// Takes over the outcome of the run in the background (for the texts of `generation`): a newer analysis, or
    /// the results of the back end of the newest texts, whose diagnostics are published.
    fn finished<W: Write>(&mut self, out: &mut Sender<W>, generation: u64, outcome: Outcome) -> io::Result<()> {
        self.run = None;
        let newest = generation == self.edits && generation == self.current.generation;
        match outcome {
            Outcome::Analysed(snapshot) if snapshot.generation > self.current.generation => self.take_over(*snapshot),
            Outcome::Analysed(_) | Outcome::Cancelled => {}
            Outcome::Checked(results) if newest => {
                self.current.analysis.apply(results);
                self.publish_diagnostics(out)?;
                // the client asked for the hints and lenses before the back end inferred what they show
                self.refresh_views(out)?;
            }
            Outcome::CheckedRest(results) if newest && !results.is_empty() => {
                self.current.analysis.apply_rest(results);
                self.publish(out, Scope::Changed)?;
                self.refresh_views(out)?;
            }
            Outcome::Checked(_) | Outcome::CheckedRest(_) => {}
            Outcome::Failed(Kind::FrontEnd) => self.front_end_failed(out, generation)?,
            Outcome::Failed(Kind::Rest) => {
                log_error(out, "the compiler failed on the functions without errors; their advice is missing")?;
            }
            Outcome::Failed(Kind::BackEnd) => {
                log_error(out, "the compiler failed on the open documents; the diagnostics are not complete")?;
                if newest {
                    self.publish_diagnostics(out)?;
                }
            }
        }
        Ok(())
    }

    /// Makes `snapshot`, a front end analysis of newer texts, the current analysis; until its back end runs, it keeps
    /// what the back end inferred about the functions it shares with the current one ([`Analysis::keep_inferred`]).
    ///
    /// [`Analysis::keep_inferred`]: super::analysis::Analysis::keep_inferred
    fn take_over(&mut self, mut snapshot: Snapshot) {
        snapshot.analysis.keep_inferred(&self.current.analysis);
        self.current = snapshot;
    }

    /// Asks the client to request the inlay hints and code lenses again, if it supports that: they show what the
    /// back end inferred and what the settings select.
    fn refresh_views<W: Write>(&mut self, out: &mut Sender<W>) -> io::Result<()> {
        if self.client.inlay_hint_refresh {
            self.send_request(out, "workspace/inlayHint/refresh", Value::Null)?;
        }
        if self.client.code_lens_refresh {
            self.send_request(out, "workspace/codeLens/refresh", Value::Null)?;
        }
        Ok(())
    }

    /// Sends the request `method` to the client; its response is ignored.
    fn send_request<W: Write>(&mut self, out: &mut Sender<W>, method: &str, params: Value) -> io::Result<()> {
        self.requests_sent += 1;
        out.request(json!(format!("oofc-{}", self.requests_sent)), method, params)
    }

    /// Notes that the compiler failed on the texts of `generation` (so that their front end is not run again) and
    /// logs the failure.
    fn front_end_failed<W: Write>(&mut self, out: &mut Sender<W>, generation: u64) -> io::Result<()> {
        self.failed = Some(generation);
        log_error(out, "the compiler failed on the open documents; the analysis is not up to date")
    }

    /// Publishes the diagnostics of every open document and of every other file that has diagnostics now or had some
    /// before (which clears them): the document edited last first, then the other open documents. The version of an open
    /// document tells the client which text its diagnostics are about.
    fn publish_diagnostics<W: Write>(&mut self, out: &mut Sender<W>) -> io::Result<()> {
        self.publish(out, Scope::All)
    }

    /// Like [`Server::publish_diagnostics`], for the files that `scope` selects.
    fn publish<W: Write>(&mut self, out: &mut Sender<W>, scope: Scope) -> io::Result<()> {
        let files = self.current.analysis.diagnostics();
        let mut files: FileDiagnostics = files.into_iter().map(|(uri, d)| (self.client_uri(uri), d)).collect();
        let previous = std::mem::take(&mut self.published);
        for uri in previous.keys() {
            files.entry(uri.clone()).or_default();
        }
        let mut files: Vec<(Option<PathBuf>, Url, Vec<Diagnostic>)> =
            files.into_iter().map(|(uri, diagnostics)| (uri.to_file_path().ok(), uri, diagnostics)).collect();
        let is_open = |path: &Option<PathBuf>| path.as_ref().is_some_and(|path| self.open.contains_key(path));
        files.sort_by_key(|(path, ..)| (*path != self.last_edited, !is_open(path)));
        for (path, uri, diagnostics) in files {
            let shown = previous.get(&uri);
            if !diagnostics.is_empty() {
                self.published.insert(uri.clone(), diagnostics.clone());
            }
            let is_unchanged = shown.map_or(&[][..], Vec::as_slice) == diagnostics;
            if is_unchanged && (scope == Scope::Changed || (diagnostics.is_empty() && !is_open(&path))) {
                continue;
            }
            let version = path.and_then(|path| self.open.get(&path)).map(|document| document.version);
            let params = PublishDiagnosticsParams { uri, diagnostics, version };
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

/// Responds to the document request `method` with its `answer` (see [`Server::answer`]).
fn respond<W: Write>(
    out: &mut Sender<W>,
    id: Value,
    method: &str,
    answer: thread::Result<Result<Value, RequestError>>,
) -> io::Result<()> {
    match answer {
        Ok(Ok(result)) => out.respond(id, result),
        Ok(Err(RequestError::InvalidParams(message))) => out.respond_error(id, INVALID_PARAMS, &message),
        Ok(Err(RequestError::Failed(message))) => out.respond_error(id, REQUEST_FAILED, &message),
        Err(_) => out.respond_error(id, INTERNAL_ERROR, &format!("the server failed on the request `{method}`")),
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
