//! Helpers for the sources of unit tests.

/// `src` with `use std.thread` at its end if it spawns threads (`thread::..`) without importing the module, so that
/// the tests of concurrency can stay short (at the end, the lines of the source keep their numbers).
pub(crate) fn with_thread_import(src: &str) -> String {
    if src.contains("thread::") && !src.contains("use std.thread") {
        format!("{src}\nuse std.thread\n")
    } else {
        src.to_string()
    }
}
