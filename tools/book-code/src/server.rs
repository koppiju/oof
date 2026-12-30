//! A language server that is asked about files that exist only in memory.

use std::collections::HashMap;

use oof::lsp::Session;
use serde_json::{Value, json};

/// The directory of the files, which exists nowhere.
const DIR: &str = "file:///book/";

pub struct Server {
    session: Session,
}

impl Server {
    /// A server that compiles with the options `flags` of `oofc`.
    pub fn new(flags: &[&str]) -> Self {
        let mut server = Server { session: Session::default() };
        let settings = json!({ "flags": flags, "referenceLinks": true, "diagnostics": { "delay": 0 } });
        server.send(&json!({ "id": 0, "method": "initialize",
                             "params": { "capabilities": {}, "initializationOptions": settings } }));
        server
    }

    pub fn open(&mut self, path: &str, text: &str) {
        let document = json!({ "uri": uri(path), "languageId": "oof", "version": 1, "text": text });
        self.send(&json!({ "method": "textDocument/didOpen", "params": { "textDocument": document } }));
    }

    pub fn change(&mut self, path: &str, version: usize, text: &str) {
        let document = json!({ "uri": uri(path), "version": version });
        self.send(&json!({ "method": "textDocument/didChange",
                           "params": { "textDocument": document, "contentChanges": [{ "text": text }] } }));
    }

    /// What the server says about a position: a line (from 0) and a UTF-16 code unit in it.
    pub fn hover(&mut self, path: &str, line: usize, character: usize) -> Option<String> {
        self.send(&json!({ "id": 1, "method": "textDocument/hover",
                           "params": { "textDocument": { "uri": uri(path) },
                                       "position": { "line": line, "character": character } } }));
        let answer = self.messages().into_iter().find(|m| m["id"] == json!(1))?;
        answer["result"]["contents"]["value"].as_str().map(str::to_string)
    }

    /// Lets the server finish its work; returns the last diagnostics of each file.
    pub fn diagnostics(&mut self) -> Diagnostics {
        while self.session.poll().expect("messages are written to memory").is_some() {}
        let published = self.messages().into_iter().filter(|m| m["method"] == json!("textDocument/publishDiagnostics"));
        let of_files = published.filter_map(|mut m| {
            let Value::Array(diagnostics) = m["params"]["diagnostics"].take() else {
                return None;
            };
            Some((m["params"]["uri"].as_str()?.to_string(), diagnostics))
        });
        Diagnostics(of_files.collect())
    }

    fn send(&mut self, message: &Value) {
        self.session.receive(message.to_string().as_bytes()).expect("a message of the protocol");
    }

    fn messages(&mut self) -> Vec<Value> {
        let text = String::from_utf8(self.session.take_messages()).expect("JSON is UTF-8");
        text.lines().map(|line| serde_json::from_str(line).expect("a JSON object per line")).collect()
    }
}

/// The diagnostics of files.
pub struct Diagnostics(HashMap<String, Vec<Value>>);

impl Diagnostics {
    /// Takes those of the file `path`.
    pub fn take(&mut self, path: &str) -> Vec<Value> {
        self.0.remove(&uri(path)).unwrap_or_default()
    }
}

fn uri(path: &str) -> String {
    format!("{DIR}{path}")
}
