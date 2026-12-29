//! The language server for a program that calls it, without threads and streams: the server of `oofc lsp` with its
//! runs on the thread of the caller. The website runs it in the browser ([`super::exports`]).
//!
//! The caller hands over each message of the client with [`Session::receive`] and lets the server work with
//! [`Session::poll`], one run of the pipeline at a time. Between two runs it can hand over newer messages: a run for
//! texts that changed since is then not started. The messages of the server collect until [`Session::take_messages`].

use std::io;
use std::time::{Duration, Instant};

use super::background::Place;
use super::server::{Event, Mailbox, Server};
use super::transport::{Message, Sender};

/// A language server and what it has to do and to say.
pub struct Session {
    server: Server,
    mailbox: Mailbox,
    out: Sender<Vec<u8>>,
}

impl Default for Session {
    fn default() -> Self {
        Session { server: Server::new(Place::Here), mailbox: Mailbox::new(), out: Sender::collecting() }
    }
}

impl Session {
    /// Handles the message `body` of the client, the JSON text without a header. Requests are answered at once.
    ///
    /// # Errors
    /// The message is no JSON-RPC message.
    pub fn receive(&mut self, body: &[u8]) -> io::Result<()> {
        let message = Message::parse(body)?;
        self.handle(Event::Message(Ok(Some(message))))
    }

    /// Does the next run of the pipeline if one is due. Returns after which time to call again: at once
    /// ([`Duration::ZERO`]) after a run, since another one may follow, or `None` if nothing is left to do until the
    /// next message.
    ///
    /// # Errors
    /// None in practice: the messages are written to memory.
    pub fn poll(&mut self) -> io::Result<Option<Duration>> {
        self.server.schedule(&mut self.out, &self.mailbox)?;
        let mut worked = false;
        while let Some(event) = self.mailbox.arrived() {
            worked = true;
            self.handle(event)?;
        }
        let until = |due: Instant| due.saturating_duration_since(Instant::now());
        Ok(if worked { Some(Duration::ZERO) } else { self.server.wake_up().map(until) })
    }

    /// The messages of the server since the last call, one per line.
    pub fn take_messages(&mut self) -> Vec<u8> {
        self.out.take()
    }

    fn handle(&mut self, event: Event) -> io::Result<()> {
        // (after `exit` the server ignores what follows: the caller drops the session)
        self.server.handle(&mut self.out, &mut self.mailbox, event).map(drop)
    }
}
