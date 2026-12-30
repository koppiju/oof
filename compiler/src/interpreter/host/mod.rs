//! The host layer: what an interpreted program sees of the system, in place of the C runtime's ports and liboof's
//! system abstraction layer (`oofsal_*`, `oofrt_*`, `oofport_*` externs, `externs.rs`).
//!
//! It offers the console (standard input, output and error; the input can come from a buffer, [`Captured`]), the
//! command-line arguments, the heap of the port (`oofport_alloc`, ...) and text buffers of formatted output
//! (`externs.rs`), and a deterministic system (`system.rs`): an in-memory file system (`files.rs`), an empty
//! environment, a virtual clock and seeded random bytes; the terminal is never one. A program's own `extern "C"`
//! functions may call a part of the C library (`libc.rs`). Every other extern (of liboof: processes, the network,
//! links between files; or foreign code) panics as one that "cannot run in the interpreter", with the reason.
//!
//! Code that runs while a program is compiled ([`Sandbox`]) has none of this system: only the externs that compute
//! with the program's own memory (`externs.rs`, `call_computation`) are available to it.

mod externs;
pub(crate) mod files;
mod libc;
mod system;

pub(crate) use self::libc::Streams;
pub(crate) use self::system::System;

use std::io::Write as _;

use crate::utils::fx_hash::FxHashMap;

/// An output stream of the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stream {
    Stdout,
    Stderr,
}

/// Where an interpreted program's output goes.
pub trait Host {
    /// Writes `bytes` to the stream. Output errors are ignored, as the runtime's `print` ignores them.
    fn write(&mut self, stream: Stream, bytes: &[u8]);

    /// Reads up to `buf.len()` bytes of standard input into `buf`; the number read, 0 at its end.
    fn read(&mut self, buf: &mut [u8]) -> usize;

    /// Whether the code runs while a program is compiled. It then stops with [`Stop::OnlyAtRunTime`] before it
    /// learns anything that only a run of the program has (its arguments, the environment, files, the clock, random
    /// bytes, addresses): the value computed would be another one than in the program's run.
    ///
    /// [`Stop::OnlyAtRunTime`]: super::Stop::OnlyAtRunTime
    fn is_compile_time(&self) -> bool {
        false
    }
}

/// The process's own console: standard output is buffered and flushed before anything goes to standard error, so
/// the two keep their order as in a native build (whose runtime flushes the same way).
pub struct Console {
    stdout: std::io::BufWriter<std::io::Stdout>,
}

impl Default for Console {
    fn default() -> Self {
        Console { stdout: std::io::BufWriter::new(std::io::stdout()) }
    }
}

impl Console {
    /// Writes what is buffered for standard output.
    pub fn flush(&mut self) {
        let _ = self.stdout.flush();
    }
}

impl Host for Console {
    fn write(&mut self, stream: Stream, bytes: &[u8]) {
        match stream {
            Stream::Stdout => {
                let _ = self.stdout.write_all(bytes);
            }
            Stream::Stderr => {
                self.flush();
                let _ = std::io::stderr().write_all(bytes);
            }
        }
    }

    fn read(&mut self, buf: &mut [u8]) -> usize {
        self.read_stdin(buf)
    }
}

impl Console {
    fn read_stdin(&mut self, buf: &mut [u8]) -> usize {
        use std::io::Read as _;
        // a program that asks for input shows its prompt first, as C's stdio does
        self.flush();
        std::io::stdin().read(buf).unwrap_or(0)
    }
}

impl Drop for Console {
    fn drop(&mut self) {
        self.flush();
    }
}

/// Input given and output kept in memory (tests, the playground).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Captured {
    /// the standard input not read yet
    pub stdin: Vec<u8>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl Host for Captured {
    fn write(&mut self, stream: Stream, bytes: &[u8]) {
        match stream {
            Stream::Stdout => self.stdout.extend_from_slice(bytes),
            Stream::Stderr => self.stderr.extend_from_slice(bytes),
        }
    }

    fn read(&mut self, buf: &mut [u8]) -> usize {
        let n = buf.len().min(self.stdin.len());
        buf[..n].copy_from_slice(&self.stdin[..n]);
        self.stdin.drain(..n);
        n
    }
}

/// The host of compile-time evaluation: no input and no output, nor anything else of the program's surroundings
/// ([`Host::is_compile_time`]). The first attempt at input or output is recorded; the caller of [`super::evaluate`]
/// reports it as the reason the evaluation failed.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Sandbox {
    /// what the evaluation tried first ("writing to standard output"), if anything
    pub io: Option<&'static str>,
}

impl Host for Sandbox {
    fn write(&mut self, stream: Stream, _bytes: &[u8]) {
        let what = match stream {
            Stream::Stdout => "writing to standard output",
            Stream::Stderr => "writing to standard error",
        };
        self.io.get_or_insert(what);
    }

    fn read(&mut self, _buf: &mut [u8]) -> usize {
        self.io.get_or_insert("reading standard input");
        0
    }

    fn is_compile_time(&self) -> bool {
        true
    }
}

/// The text buffers of formatted output (`oofrt_text_new`, the sink of `.to_str()`), by the address of their handle.
#[derive(Debug, Default)]
pub(crate) struct TextBuffers {
    texts: FxHashMap<u64, Text>,
}

/// One text buffer: the text, and the copy of it handed out by `oofrt_text_data` (freed with the buffer).
#[derive(Debug, Default)]
struct Text {
    bytes: Vec<u8>,
    data: Option<u64>,
}

impl TextBuffers {
    /// The text of the buffer with the handle `handle`, to append to.
    pub(crate) fn get_mut(&mut self, handle: u64) -> Option<&mut Vec<u8>> {
        self.texts.get_mut(&handle).map(|t| &mut t.bytes)
    }
}
