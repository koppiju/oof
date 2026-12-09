//! Wall-clock timing of the passes and their sub-analyses (`oofc build --time-passes`, or the environment variable
//! `OOFC_TIME_PASSES`), for finding where compile time goes.
//!
//! A pass is timed by wrapping it in [`time`] (or by holding the guard of [`phase`] while it runs). Phases nest: one
//! started while another is running is recorded as a part of it. Timing is off by default; then [`time`] and
//! [`phase`] cost one thread-local read. [`enable`] switches it on for the current thread, a thread the pipeline
//! hands a part of its work to records into the same table after [`adopt`]ing its [`handle`], and [`take_report`]
//! renders the phases recorded since and forgets them.

use std::cell::RefCell;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use super::cancel;

/// One timed phase.
#[derive(Debug)]
struct Entry {
    name: String,
    /// how many phases enclose this one
    depth: usize,
    /// `None` while the phase is running
    elapsed: Option<Duration>,
    /// the sizes noted for the phase ([`note`]), e.g. how many functions it analysed
    notes: Vec<String>,
}

/// The phases of a compilation, in the order they started.
#[derive(Debug, Default)]
struct Recorder {
    entries: Vec<Entry>,
    /// the indices of the running phases, innermost last
    open: Vec<usize>,
}

/// The recorder of the compilation running on this thread, if timing is on.
type Shared = Arc<Mutex<Recorder>>;

thread_local! {
    static RECORDER: RefCell<Option<Shared>> = const { RefCell::new(None) };
}

/// Runs `f` on the recorder of the current thread, if timing is on.
fn with_recorder<T>(f: impl FnOnce(&mut Recorder) -> T) -> Option<T> {
    let shared = RECORDER.with_borrow(Clone::clone)?;
    let mut recorder = shared.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    Some(f(&mut recorder))
}

/// Switches timing on for the current thread, with no phases recorded yet.
pub fn enable() {
    RECORDER.set(Some(Shared::default()));
}

/// The recorder of the current thread, to be [`adopt`]ed by a thread that runs a part of the compilation while this
/// one waits for it (phases of threads that run at the same time would be nested wrongly).
#[derive(Debug, Clone, Default)]
pub struct Handle(Option<Shared>);

/// The [`Handle`] of the current thread.
pub fn handle() -> Handle {
    Handle(RECORDER.with_borrow(Clone::clone))
}

/// Records the phases of the current thread in the recorder of `handle` (from [`handle`] on another thread).
pub fn adopt(handle: Handle) {
    RECORDER.set(handle.0);
}

/// Runs `f` as the phase `name`.
pub fn time<T>(name: &str, f: impl FnOnce() -> T) -> T {
    let _phase = phase(name);
    f()
}

/// Starts the phase `name`, which ends when the returned guard is dropped. The start of a phase is also a point where
/// a cancelled pipeline stops ([`cancel::checkpoint`]).
#[must_use = "the phase ends when the guard is dropped"]
pub fn phase(name: &str) -> Phase {
    cancel::checkpoint();
    let index = with_recorder(|r| {
        let index = r.entries.len();
        r.entries.push(Entry { name: name.to_string(), depth: r.open.len(), elapsed: None, notes: Vec::new() });
        r.open.push(index);
        index
    });
    Phase { started: index.map(|i| (i, Instant::now())) }
}

/// Records the phase `name` that took `elapsed` and has ended already (e.g. a process running at the same time as
/// others), as a part of the innermost running phase.
pub fn record(name: &str, elapsed: Duration) {
    with_recorder(|r| {
        r.entries.push(Entry { name: name.to_string(), depth: r.open.len(), elapsed: Some(elapsed), notes: Vec::new() });
    });
}

/// Notes `what` (a size, e.g. `"412 functions"`) for the innermost running phase.
pub fn note(what: impl FnOnce() -> String) {
    with_recorder(|r| {
        if let Some(&index) = r.open.last() {
            r.entries[index].notes.push(what());
        }
    });
}

/// A running phase (see [`phase`]); timing it ends when it is dropped.
#[derive(Debug)]
pub struct Phase {
    /// the index of its entry and when it started; `None` if timing is off
    started: Option<(usize, Instant)>,
}

impl Drop for Phase {
    fn drop(&mut self) {
        let Some((index, started)) = self.started else { return };
        let elapsed = started.elapsed();
        with_recorder(|r| {
            r.entries[index].elapsed = Some(elapsed);
            // phases end in the reverse order of their start, so this one is the innermost open phase
            if let Some(position) = r.open.iter().rposition(|&i| i == index) {
                r.open.truncate(position);
            }
        });
    }
}

/// The phases recorded since timing was enabled (or since the last report) as a table, one line per phase with its
/// share of the total (the phases that no other encloses), the parts of a phase indented below it; `None` if timing
/// is off or nothing was recorded. The recorded phases are forgotten.
pub fn take_report() -> Option<String> {
    let entries = with_recorder(|r| {
        r.open.clear();
        std::mem::take(&mut r.entries)
    })?;
    (!entries.is_empty()).then(|| render(&entries))
}

/// A line of the report: the phases of one name with the same enclosing line, merged.
#[derive(Debug)]
struct Line {
    name: String,
    depth: usize,
    /// the sum of the merged phases (`None` if one of them is still running)
    elapsed: Option<Duration>,
    /// how many phases were merged into the line
    count: usize,
    notes: Vec<String>,
    /// the lines of the phases these enclose, in the order they first started
    parts: Vec<usize>,
}

/// The lines of `entries`: phases of the same name with the same enclosing line become one line (a pass that runs
/// once per module or function is one line), in the order they first started. Returns the lines and the indices of
/// the outermost ones.
fn merge(entries: &[Entry]) -> (Vec<Line>, Vec<usize>) {
    let mut lines: Vec<Line> = Vec::new();
    let mut roots = Vec::new();
    // the lines of the phases enclosing the current entry, outermost first
    let mut enclosing: Vec<usize> = Vec::new();
    for e in entries {
        enclosing.truncate(e.depth);
        let siblings = match enclosing.last() {
            Some(&parent) => &lines[parent].parts,
            None => &roots,
        };
        let index = match siblings.iter().copied().find(|&i| lines[i].name == e.name) {
            Some(i) => {
                let line = &mut lines[i];
                line.elapsed = line.elapsed.zip(e.elapsed).map(|(a, b)| a + b);
                line.count += 1;
                line.notes.extend(e.notes.iter().cloned());
                i
            }
            None => {
                let i = lines.len();
                let line = Line { name: e.name.clone(), depth: e.depth, elapsed: e.elapsed, count: 1, notes: e.notes.clone(), parts: Vec::new() };
                lines.push(line);
                match enclosing.last() {
                    Some(&parent) => lines[parent].parts.push(i),
                    None => roots.push(i),
                }
                i
            }
        };
        enclosing.push(index);
    }
    (lines, roots)
}

/// The table of [`take_report`].
fn render(entries: &[Entry]) -> String {
    let millis = |d: Duration| d.as_secs_f64() * 1000.0;
    let (lines, roots) = merge(entries);
    let total: f64 = roots.iter().filter_map(|&i| lines[i].elapsed).map(millis).sum();
    let label = |line: &Line| match line.count {
        1 => format!("{}{}", "  ".repeat(line.depth), line.name),
        n => format!("{}{} (x{n})", "  ".repeat(line.depth), line.name),
    };
    let width = lines.iter().map(|line| label(line).len()).max().unwrap_or(0).max("total".len());
    let mut out = String::from("time-passes (wall time):\n");
    // depth first, the parts of a line below it
    let mut stack: Vec<usize> = roots.iter().rev().copied().collect();
    while let Some(i) = stack.pop() {
        let line = &lines[i];
        let (ms, share) = match line.elapsed {
            Some(d) => (format!("{:10.1} ms", millis(d)), format!("{:5.1} %", 100.0 * millis(d) / total.max(f64::EPSILON))),
            None => (format!("{:>13}", "running"), String::new()),
        };
        let notes = if line.notes.is_empty() { String::new() } else { format!("  ({})", line.notes.join(", ")) };
        out.push_str(&format!("  {:<width$}  {ms}  {share}{notes}\n", label(line)));
        stack.extend(line.parts.iter().rev());
    }
    out.push_str(&format!("  {:<width$}  {total:10.1} ms\n", "total"));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nothing_is_recorded_while_timing_is_off() {
        time("pass", || note(|| "1 function".to_string()));
        assert_eq!(take_report(), None);
    }

    #[test]
    fn nested_phases_are_indented_below_their_enclosing_phase_and_repeated_ones_merged() {
        enable();
        time("front end", || {
            time("parse", || note(|| "3 modules".to_string()));
            let _check = phase("type check");
            record("cc main.c", Duration::from_millis(2));
        });
        time("codegen", || ());
        time("front end", || time("parse", || ()));
        let parser = handle();
        std::thread::scope(|scope| {
            scope.spawn(|| {
                adopt(parser);
                time("on another thread", || ());
            });
        });
        let report = take_report().expect("a report");
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines.len(), 8, "{report}");
        assert!(lines[1].starts_with("  front end (x2)"), "{report}");
        assert!(lines[2].starts_with("    parse (x2)") && lines[2].ends_with("(3 modules)"), "{report}");
        assert!(lines[3].starts_with("    type check"), "{report}");
        assert!(lines[4].starts_with("      cc main.c") && lines[4].contains("2.0 ms"), "{report}");
        assert!(lines[5].starts_with("  codegen") && lines[5].contains('%'), "{report}");
        assert!(lines[6].starts_with("  on another thread"), "{report}");
        assert!(lines[7].trim_start().starts_with("total"), "{report}");
        assert_eq!(take_report(), None, "the report forgets the phases");
    }
}
