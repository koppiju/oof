//! Helpers shared by the integration tests; a test file includes them with `mod common;`.

// every test file uses only some of the helpers
#![allow(dead_code)]

use std::io::{ErrorKind, Write as _};
use std::process::Child;

/// Writes `input` to the piped standard input of `child` and closes it.
///
/// A program that does not read all of its input may have ended before the write, which then fails with a broken
/// pipe (more often on a loaded machine). That is no error here: the caller still checks the exit status and the
/// output of the program, so a program that failed is noticed by them. Every other error is returned.
pub fn write_input(child: &mut Child, input: &[u8]) -> std::io::Result<()> {
    let mut stdin = child.stdin.take().expect("the standard input is piped");
    match stdin.write_all(input) {
        Err(e) if e.kind() == ErrorKind::BrokenPipe => Ok(()),
        written => written,
    }
}
