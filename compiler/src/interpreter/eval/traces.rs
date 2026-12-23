//! Error traces (D227, book: `errors.md#error-traces`): with them (the default, `--no-error-traces` turns them
//! off), every site where an error leaves a function records itself in the trace of the running task, as the C
//! runtime does (`oofrt.h`, "error traces"): the first site and a ring of the latest ones. A panic of an unhandled
//! error prints the trace, and `e.trace()` copies it (`oofrt_trace_copy`, `oofrt_trace_fmt`).
//!
//! The sites are numbered when they are first recorded (natively, in the order code generation meets them); the
//! numbers only index the table of their locations.

use super::{Machine, OrFault};
use crate::datastructures::ir::mir::ErrorExit;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::interpreter::values::Val;
use crate::utils::items;

/// The number of sites a trace keeps (`OOFRT_TRACE_CAP`).
pub(crate) const TRACE_CAP: usize = 32;

/// The key of every error carried as a value (`OOFRT_TRACE_VALUE`).
pub(crate) const TRACE_VALUE: u32 = u32::MAX;

/// What a copied trace holds (`OOFRT_TRACE_*`).
const TRACE_OFF: u8 = 0;
const TRACE_COMPLETE: u8 = 1;
const TRACE_PARTIAL: u8 = 2;
const TRACE_OTHER: u8 = 3;

/// The error trace of a task (`oofrt_trace`).
#[derive(Debug, Clone)]
pub(crate) struct Trace {
    /// the key of the error: its variant id, or [`TRACE_VALUE`] (0: no error yet)
    error: u32,
    /// the number of sites recorded, which may exceed [`TRACE_CAP`]
    len: u32,
    /// the trace does not start where the error was raised
    partial: bool,
    /// the site numbers: `sites[0]` is the first site, the others a ring of the latest ones
    sites: [u32; TRACE_CAP],
}

impl Default for Trace {
    fn default() -> Self {
        Trace { error: 0, len: 0, partial: false, sites: [0; TRACE_CAP] }
    }
}

impl Trace {
    fn record(&mut self, site: u32) {
        let n = self.len as usize;
        self.len += 1;
        let slot = if n < TRACE_CAP { n } else { 1 + (n - 1) % (TRACE_CAP - 1) };
        self.sites[slot] = site;
    }

    /// The trace after the error `error` left a function at `site` in the way `exit` (`oofrt_trace_raise`,
    /// `oofrt_trace_pass`, `oofrt_trace_convert`).
    fn exit(&mut self, exit: ErrorExit, error: u32, site: u32) {
        match exit {
            ErrorExit::Raise => {
                self.error = error;
                self.len = 0;
                self.partial = false;
            }
            ErrorExit::Rethrow | ErrorExit::Forward => {
                if self.error != error || self.len == 0 {
                    self.error = error;
                    self.len = 0;
                    self.partial = true;
                }
            }
            ErrorExit::Convert => {
                if self.len == 0 {
                    self.partial = true;
                }
                self.error = error;
            }
        }
        self.record(site);
    }

    /// The trace of the error `error`, oldest site first, the number of sites recorded and what the copy holds
    /// (`oofrt_trace_copy`).
    fn copy(&self, error: u32, enabled: bool) -> (Vec<u32>, u32, u8) {
        if !enabled {
            return (Vec::new(), 0, TRACE_OFF);
        }
        if self.len == 0 || self.error != error {
            return (Vec::new(), 0, TRACE_OTHER);
        }
        let state = if self.partial { TRACE_PARTIAL } else { TRACE_COMPLETE };
        let len = self.len as usize;
        let kept = len.min(TRACE_CAP);
        let sites = (0..kept)
            .map(|i| {
                let slot = if i == 0 || len <= TRACE_CAP { i } else { 1 + (len - 1 + i - 1) % (TRACE_CAP - 1) };
                self.sites[slot]
            })
            .collect();
        (sites, self.len, state)
    }
}

/// A site of the table (`oofrt_trace_site`): its location, its function and how the error leaves there.
#[derive(Debug, Clone)]
pub(crate) struct TraceSite {
    location: String,
    item: String,
    exit: ErrorExit,
}

impl<'a> Machine<'a> {
    /// Records that the error with the key `error` leaves the current function at the current statement in the way
    /// `exit` (nothing without error traces).
    pub(crate) fn trace_exit(&mut self, exit: ErrorExit, error: u32) {
        if !self.error_traces {
            return;
        }
        let f = self.frame();
        let key = (f.body.owner, self.span.lo, exit as u8);
        let number = match self.trace_numbers.get(&key) {
            Some(n) => *n,
            None => {
                let (file, line, col) = items::location(self.program, f.module, self.span.lo);
                let item = items::item_path(self.program, f.body.owner);
                self.trace_sites.push(TraceSite { location: format!("{file}:{line}:{col}"), item, exit });
                let n = self.trace_sites.len() as u32 - 1;
                self.trace_numbers.insert(key, n);
                n
            }
        };
        self.task_mut().trace.exit(exit, error, number);
    }

    /// The lines of the trace of the error `error` the panic of an unhandled error prints (`oofrt_panic_error_text`).
    pub(crate) fn panic_trace(&self, error: u32) -> String {
        let (sites, len, state) = self.task().trace.copy(error, self.error_traces);
        if state == TRACE_OTHER {
            return String::new();
        }
        format!("  error trace (oldest first):\n{}\n", self.trace_lines(&sites, len, state, "    "))
    }

    /// `oofrt_trace_copy(error, sites, cap, state)`: copies the running task's trace of the error into `sites`.
    pub(crate) fn trace_copy(&mut self, error: u32, sites: Addr, cap: u64, state: Addr) -> Run<Val> {
        let (copied, len, s) = self.task().trace.copy(error, self.error_traces);
        for (i, site) in copied.iter().take(cap as usize).enumerate() {
            self.mem.write_uint(sites.offset_by(4 * i as u64), 4, u64::from(*site)).or_fault(self)?;
        }
        self.mem.write_uint(state, 1, u64::from(s)).or_fault(self)?;
        Ok(Val::Scalar(u64::from(len)))
    }

    /// `oofrt_trace_fmt(sink, sites, len, state)`: writes a copied trace to the sink, one site per line.
    pub(crate) fn trace_fmt(&mut self, sink: u64, sites: Addr, len: u64, state: u8) -> Run<Val> {
        let kept = (len as usize).min(TRACE_CAP);
        let mut numbers = Vec::with_capacity(kept);
        for i in 0..kept {
            numbers.push(self.mem.read_uint(sites.offset_by(4 * i as u64), 4).or_fault(self)? as u32);
        }
        let text = self.trace_lines(&numbers, len as u32, state, "");
        self.out(sink, text.as_bytes())?;
        Ok(Val::Zst)
    }

    /// The lines of a copied trace, each after `indent`, without a final line break (`oofrt_trace_lines`).
    fn trace_lines(&self, sites: &[u32], len: u32, state: u8, indent: &str) -> String {
        let mut lines = Vec::new();
        match state {
            TRACE_OFF => return format!("{indent}(no error trace: this build records none, see `--error-traces`)"),
            TRACE_OTHER => return format!("{indent}(no error trace: a later error replaced it)"),
            TRACE_PARTIAL => lines.push(format!("{indent}(the start of the trace is unknown: another error replaced it)")),
            _ => {}
        }
        for (i, number) in sites.iter().enumerate() {
            if i == 1 && len as usize > TRACE_CAP {
                lines.push(format!("{indent}... {} more ...", len as usize - TRACE_CAP));
            }
            lines.push(match self.trace_sites.get(*number as usize) {
                Some(s) => {
                    let verb = match s.exit {
                        ErrorExit::Raise => "raised",
                        ErrorExit::Rethrow => "rethrown",
                        ErrorExit::Forward | ErrorExit::Convert => "forwarded",
                    };
                    format!("{indent}{verb} at {} in {}", s.location, s.item)
                }
                None => format!("{indent}(unknown site {number})"),
            });
        }
        lines.join("\n")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_trace_keeps_the_first_site_and_the_latest_ones() {
        let mut t = Trace::default();
        t.exit(ErrorExit::Raise, 5, 0);
        for site in 1..40 {
            t.exit(ErrorExit::Forward, 5, site);
        }
        let (sites, len, state) = t.copy(5, true);
        assert_eq!((len, state, sites.len()), (40, TRACE_COMPLETE, TRACE_CAP));
        assert_eq!(sites[0], 0);
        assert_eq!(sites[1..], (9..40).collect::<Vec<u32>>()[..]);
        assert_eq!(t.copy(6, true).2, TRACE_OTHER);
        assert_eq!(t.copy(5, false).2, TRACE_OFF);
    }

    #[test]
    fn a_forward_of_another_error_starts_a_partial_trace() {
        let mut t = Trace::default();
        t.exit(ErrorExit::Raise, 5, 0);
        t.exit(ErrorExit::Forward, 7, 1);
        let (sites, _, state) = t.copy(7, true);
        assert_eq!((sites, state), (vec![1], TRACE_PARTIAL));
    }
}
