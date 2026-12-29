//! The functions through which the host of the WebAssembly build talks to the language server (the compiler reference,
//! "The WebAssembly build"). The host runs `oofc lsp`, which returns at once, and keeps the instance; then it
//!
//! 1. writes each message (JSON in UTF-8) to memory from [`oofc_lsp_buffer`] and hands it over with
//!    [`oofc_lsp_receive`],
//! 2. calls [`oofc_lsp_poll`] until nothing is left to do, and
//! 3. takes what the server says with [`oofc_lsp_take`] and reads it at [`oofc_lsp_messages`].

use std::cell::RefCell;
use std::time::Duration;

use super::session::Session;

/// The server of the instance and the memory it shares with the host.
#[derive(Default)]
struct Host {
    session: Session,
    /// the message the host writes
    input: Vec<u8>,
    /// the messages the host reads
    output: Vec<u8>,
}

thread_local! {
    static HOST: RefCell<Host> = RefCell::default();
}

/// Memory for a message of `len` bytes, valid until the next call of [`oofc_lsp_receive`].
#[unsafe(no_mangle)]
pub extern "C" fn oofc_lsp_buffer(len: usize) -> *mut u8 {
    HOST.with_borrow_mut(|host| {
        host.input = vec![0; len];
        host.input.as_mut_ptr()
    })
}

/// Handles the message in the buffer; returns 1, or 0 if it is no JSON-RPC message.
#[unsafe(no_mangle)]
pub extern "C" fn oofc_lsp_receive() -> i32 {
    HOST.with_borrow_mut(|host| {
        let message = std::mem::take(&mut host.input);
        i32::from(host.session.receive(&message).is_ok())
    })
}

/// Does the next piece of work, if one is due. Returns after how many milliseconds to call again (0 while there is
/// more to do), or -1 if nothing is left to do until the next message.
#[unsafe(no_mangle)]
pub extern "C" fn oofc_lsp_poll() -> i32 {
    // (rounded up: a call before the time would find nothing to do)
    let wait = |d: Duration| i32::try_from(d.as_nanos().div_ceil(1_000_000)).unwrap_or(i32::MAX);
    HOST.with_borrow_mut(|host| host.session.poll().ok().flatten().map_or(-1, wait))
}

/// Takes the messages of the server since the last call, one per line, and returns how many bytes they have; they are
/// at [`oofc_lsp_messages`].
#[unsafe(no_mangle)]
pub extern "C" fn oofc_lsp_take() -> usize {
    HOST.with_borrow_mut(|host| {
        host.output = host.session.take_messages();
        host.output.len()
    })
}

/// Where the messages of the last [`oofc_lsp_take`] are, valid until the next one.
#[unsafe(no_mangle)]
pub extern "C" fn oofc_lsp_messages() -> *const u8 {
    HOST.with_borrow(|host| host.output.as_ptr())
}
