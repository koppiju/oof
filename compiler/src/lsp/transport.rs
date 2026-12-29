//! The base protocol of the language server protocol: JSON-RPC 2.0 messages, each preceded by a `Content-Length`
//! header, on a byte stream (stdin/stdout of `oofc lsp`).

use std::io::{self, BufRead, BufReader, Read, Write};

use serde::Deserialize;
use serde_json::{Value, json};

/// JSON-RPC error code: the request is not valid in the current state (e.g. after `shutdown`).
pub const INVALID_REQUEST: i64 = -32600;
/// JSON-RPC error code: the method is not supported by the server.
pub const METHOD_NOT_FOUND: i64 = -32601;
/// JSON-RPC error code: the parameters of the request are malformed.
pub const INVALID_PARAMS: i64 = -32602;
/// JSON-RPC error code: the server failed on the request.
pub const INTERNAL_ERROR: i64 = -32603;
/// LSP error code: the request is valid but cannot be carried out (e.g. a rename of a name of the standard library).
pub const REQUEST_FAILED: i64 = -32803;
/// LSP error code: a request other than `initialize` arrived before `initialize`.
pub const SERVER_NOT_INITIALIZED: i64 = -32002;

/// An incoming message.
#[derive(Debug, Clone, PartialEq)]
pub enum Message {
    /// a request: the client waits for a response with the same `id`
    Request { id: Value, method: String, params: Value },
    /// a notification: no response
    Notification { method: String, params: Value },
    /// a response to a request of the server (the server needs none of their results, so they are ignored)
    Response,
}

/// The fields of a JSON-RPC message that decide its kind.
#[derive(Deserialize)]
struct RawMessage {
    id: Option<Value>,
    method: Option<String>,
    #[serde(default)]
    params: Value,
}

impl Message {
    /// The message of the JSON text `body`.
    pub fn parse(body: &[u8]) -> io::Result<Message> {
        let raw: RawMessage = serde_json::from_slice(body).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        Ok(Message::from_raw(raw))
    }

    fn from_raw(raw: RawMessage) -> Message {
        match (raw.id, raw.method) {
            (Some(id), Some(method)) => Message::Request { id, method, params: raw.params },
            (None, Some(method)) => Message::Notification { method, params: raw.params },
            (_, None) => Message::Response,
        }
    }
}

/// The incoming half of the connection to the client: reads messages from `input`.
pub struct Receiver<R> {
    input: BufReader<R>,
}

impl<R: Read> Receiver<R> {
    pub fn new(input: R) -> Self {
        Receiver { input: BufReader::new(input) }
    }

    /// The next message, or `None` at the end of the input.
    pub fn receive(&mut self) -> io::Result<Option<Message>> {
        let Some(length) = self.read_headers()? else { return Ok(None) };
        let mut body = vec![0; length];
        self.input.read_exact(&mut body)?;
        Message::parse(&body).map(Some)
    }

    /// Reads the header part of a message and returns its `Content-Length`, or `None` at the end of the input.
    fn read_headers(&mut self) -> io::Result<Option<usize>> {
        let mut length = None;
        let mut line = String::new();
        loop {
            line.clear();
            if self.input.read_line(&mut line)? == 0 {
                return match length {
                    None => Ok(None),
                    Some(_) => Err(io::Error::new(io::ErrorKind::UnexpectedEof, "end of input inside a header")),
                };
            }
            let line = line.trim_end_matches(['\r', '\n']);
            if line.is_empty() {
                return length
                    .map(Some)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "message without Content-Length"));
            }
            if let Some((name, value)) = line.split_once(':')
                && name.trim().eq_ignore_ascii_case("content-length")
            {
                let value = value.trim().parse().map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
                length = Some(value);
            }
        }
    }
}

/// How the messages to the client are told apart on their stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Framing {
    /// a `Content-Length` header before each, as the protocol asks
    Header,
    /// a line for each (the JSON text of a message has no line breaks), for a client that calls the server in its own
    /// process ([`super::session`])
    Lines,
}

/// The outgoing half of the connection to the client: writes messages to `output`.
pub struct Sender<W> {
    output: W,
    framing: Framing,
}

impl Sender<Vec<u8>> {
    /// Collects the messages, one per line, until the client [takes](Sender::take) them.
    pub fn collecting() -> Self {
        Sender { output: Vec::new(), framing: Framing::Lines }
    }

    /// The messages sent since the last call.
    pub fn take(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.output)
    }
}

impl<W: Write> Sender<W> {
    pub fn new(output: W) -> Self {
        Sender { output, framing: Framing::Header }
    }

    /// Sends the successful response to the request `id`.
    pub fn respond(&mut self, id: Value, result: Value) -> io::Result<()> {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "result": result }))
    }

    /// Sends an error response to the request `id`.
    pub fn respond_error(&mut self, id: Value, code: i64, message: &str) -> io::Result<()> {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } }))
    }

    /// Sends the request `method` with the id `id`.
    pub fn request(&mut self, id: Value, method: &str, params: Value) -> io::Result<()> {
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }))
    }

    /// Sends a notification.
    pub fn notify(&mut self, method: &str, params: Value) -> io::Result<()> {
        self.send(&json!({ "jsonrpc": "2.0", "method": method, "params": params }))
    }

    fn send(&mut self, message: &Value) -> io::Result<()> {
        let body = message.to_string();
        match self.framing {
            Framing::Header => write!(self.output, "Content-Length: {}\r\n\r\n{body}", body.len())?,
            Framing::Lines => writeln!(self.output, "{body}")?,
        }
        self.output.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(body: &str) -> String {
        format!("Content-Length: {}\r\n\r\n{body}", body.len())
    }

    fn receiver(input: &str) -> Receiver<&[u8]> {
        Receiver::new(input.as_bytes())
    }

    #[test]
    fn receives_requests_notifications_and_responses() {
        let input = [
            frame(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"x":1}}"#),
            // header names are case-insensitive, other headers are ignored
            "content-length: 37\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n".to_string()
                + r#"{"jsonrpc":"2.0","method":"exit"}    "#,
            frame(r#"{"jsonrpc":"2.0","id":7,"result":null}"#),
        ]
        .concat();
        let mut c = receiver(&input);
        assert_eq!(
            c.receive().unwrap(),
            Some(Message::Request { id: json!(1), method: "initialize".into(), params: json!({"x": 1}) })
        );
        assert_eq!(c.receive().unwrap(), Some(Message::Notification { method: "exit".into(), params: Value::Null }));
        assert_eq!(c.receive().unwrap(), Some(Message::Response));
        assert_eq!(c.receive().unwrap(), None);
    }

    #[test]
    fn rejects_malformed_frames() {
        assert!(receiver("Content-Type: x\r\n\r\n{}").receive().is_err());
        assert!(receiver("Content-Length: 10\r\n").receive().is_err());
        assert!(receiver("Content-Length: 99\r\n\r\n{}").receive().is_err());
        assert!(receiver(&frame("not json")).receive().is_err());
    }

    #[test]
    fn sends_framed_messages() {
        let mut c = Sender::new(Vec::new());
        c.respond(json!(3), json!(null)).unwrap();
        c.notify("n", json!({"a": "ü"})).unwrap();
        let out = String::from_utf8(c.output).unwrap();
        let first = r#"{"id":3,"jsonrpc":"2.0","result":null}"#;
        let second = r#"{"jsonrpc":"2.0","method":"n","params":{"a":"ü"}}"#;
        // the length counts bytes, not characters
        assert_eq!(out, format!("{}{}", frame(first), frame(second)));
        assert_eq!(frame(second).split("\r\n").next(), Some("Content-Length: 50"));
    }
}
