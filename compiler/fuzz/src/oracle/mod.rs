//! The oracle: compiles a program in every configuration (hybrid borrow checking `full`/`optimized` × ownership
//! representation `parent`/`label`/`descent`, with ownership parents also with the metadata of roots in headers
//! instead of the table, without the ownership walk along mirrored back links and without pinned windows, and the
//! optimized analysis once without count fusion) with sanitizers, runs the executables and decides whether the
//! compiler's guarantee is violated.
//!
//! The guarantee checked: a program that compiles never performs an unsafe memory access or leaks (sanitizers stay
//! silent); all configurations behave identically (stdout, exit status, failing check), except that the optimized
//! analysis may reject at compile time (`... always fails`, or an access that conflicts with a running task) a
//! program on which the full instrumentation panics, and may reject a program whose static obligations it cannot
//! prove (a call of a function that may wait while a lock is held, a link variable used after what it may link to
//! is destroyed or moved, or after a `push` or `pop` on the array it links into); and the compiler never crashes,
//! hangs or emits invalid C.

mod run;

pub use run::{Runner, compile_worker};

use std::fmt;
use std::path::Path;

use oof::datastructures::instrumentation::{HbcMode, OwnershipRepr};
use oof::datastructures::layout::{Metadata, MirrorTier};

/// A compiler configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Config {
    pub hbc: HbcMode,
    pub repr: OwnershipRepr,
    pub metadata: Metadata,
    /// whether the optimized analysis fuses link-count updates (the compiler's default)
    pub fusion: bool,
    /// how much the lowering uses mirrors (`--mirror-tier`)
    pub mirrors: MirrorTier,
    /// whether count updates are netted across chains of calls (pinned windows, the compiler's default)
    pub pins: bool,
    /// whether the optimized analysis infers object invariants (the compiler's default)
    pub invariants: bool,
    /// whether slots stay known to be `none` across the writes and calls that cannot reach them by type (the
    /// compiler's default)
    pub empty_slots: bool,
    /// whether heap objects linked only as a whole stay out of the table's bitmaps, with typed count updates for
    /// links to them (the compiler's default)
    pub start_roots: bool,
}

impl Config {
    /// The configuration with the metadata of roots in the table (the default of the compiler).
    const fn table(hbc: HbcMode, repr: OwnershipRepr) -> Config {
        let (fusion, pins, empty_slots, start_roots, invariants) = (true, true, true, true, true);
        let mirrors = MirrorTier::Walk;
        Config { hbc, repr, metadata: Metadata::Table, fusion, mirrors, pins, empty_slots, start_roots, invariants }
    }

    /// The configuration with ownership parents and the metadata of roots in headers.
    const fn headers(hbc: HbcMode) -> Config {
        Config { metadata: Metadata::Header, ..Config::table(hbc, OwnershipRepr::Parent) }
    }

    /// The optimized configuration that keeps every link-count update the other analyses leave
    /// (`--no-count-fusion`).
    const fn unfused() -> Config {
        Config { fusion: false, ..Config::table(HbcMode::Optimized, OwnershipRepr::Parent) }
    }

    /// The configuration with ownership parents and the table that applies every count update where it happens
    /// (`--no-pins`).
    const fn unpinned(hbc: HbcMode) -> Config {
        Config { pins: false, ..Config::table(hbc, OwnershipRepr::Parent) }
    }

    /// The optimized configuration without object invariants (`--no-object-invariants`).
    const fn without_invariants() -> Config {
        Config { invariants: false, ..Config::table(HbcMode::Optimized, OwnershipRepr::Parent) }
    }

    /// The optimized configuration in which every write through a link and every call ends what is known about
    /// `none` slots (`--no-empty-slots`).
    const fn forgetful() -> Config {
        Config { empty_slots: false, ..Config::table(HbcMode::Optimized, OwnershipRepr::Parent) }
    }

    /// The optimized configuration that registers every heap object with metadata in the table and looks every
    /// counted link up (`--no-start-roots`).
    const fn registered() -> Config {
        Config { start_roots: false, ..Config::table(HbcMode::Optimized, OwnershipRepr::Parent) }
    }

    /// The configuration with ownership parents, the table and the mirror tier `mirrors`.
    const fn mirrors(hbc: HbcMode, mirrors: MirrorTier) -> Config {
        Config { mirrors, ..Config::table(hbc, OwnershipRepr::Parent) }
    }
}

/// Every configuration, the full instrumentation first.
pub const CONFIGS: [Config; 16] = [
    Config::table(HbcMode::Full, OwnershipRepr::Parent),
    Config::table(HbcMode::Full, OwnershipRepr::Label),
    Config::table(HbcMode::Full, OwnershipRepr::Descent),
    Config::headers(HbcMode::Full),
    Config::mirrors(HbcMode::Full, MirrorTier::Off),
    Config::unpinned(HbcMode::Full),
    Config::table(HbcMode::Optimized, OwnershipRepr::Parent),
    Config::table(HbcMode::Optimized, OwnershipRepr::Label),
    Config::table(HbcMode::Optimized, OwnershipRepr::Descent),
    Config::headers(HbcMode::Optimized),
    Config::unfused(),
    Config::mirrors(HbcMode::Optimized, MirrorTier::Off),
    Config::unpinned(HbcMode::Optimized),
    Config::forgetful(),
    Config::registered(),
    Config::without_invariants(),
];

impl fmt::Display for Config {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hbc = if self.hbc == HbcMode::Full { "full" } else { "optimized" };
        let repr = self.repr.name();
        let metadata = if self.metadata == Metadata::Header { "/header" } else { "" };
        let fusion = if self.fusion { "" } else { "/unfused" };
        let mirrors = match self.mirrors {
            MirrorTier::Off => "/no-mirrors",
            MirrorTier::Walk => "",
        };
        let pins = if self.pins { "" } else { "/unpinned" };
        let empty_slots = if self.empty_slots { "" } else { "/forgetful" };
        let start_roots = if self.start_roots { "" } else { "/registered" };
        let invariants = if self.invariants { "" } else { "/no-invariants" };
        write!(f, "{hbc}/{repr}{metadata}{fusion}{mirrors}{pins}{empty_slots}{start_roots}{invariants}")
    }
}

/// The observable behavior of an executable.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Run {
    pub status: Option<i32>,
    pub stdout: String,
    /// the `panic: ...` message and its location line
    pub panic: Option<String>,
    /// the first line of a sanitizer report
    pub sanitizer: Option<String>,
    pub timed_out: bool,
}

impl Run {
    fn classify(status: std::process::ExitStatus, stdout: String, stderr: &str) -> Run {
        let mut lines = stderr.lines();
        let panic = lines.by_ref().find(|l| l.starts_with("panic: ")).map(|msg| match lines.next() {
            Some(at) if at.trim_start().starts_with("at ") => format!("{msg}\n{at}"),
            _ => msg.to_string(),
        });
        Run { status: status.code(), stdout, panic, sanitizer: sanitizer_report(stderr), timed_out: false }
    }

    /// The behavior that must agree across configurations.
    fn observable(&self) -> (Option<i32>, &str, Option<&str>, bool) {
        (self.status, &self.stdout, self.panic.as_deref(), self.timed_out)
    }

    fn summary(&self) -> String {
        if self.timed_out {
            return "timed out".to_string();
        }
        if let Some(s) = &self.sanitizer {
            return format!("sanitizer: {s}");
        }
        let mut s = match &self.panic {
            Some(p) => p.replace('\n', " "),
            None => format!("exit {:?}", self.status),
        };
        let lines = self.stdout.lines().count();
        s.push_str(&format!(" ({lines} lines of output)"));
        s
    }
}

/// The result of compiling and running in one configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// the compiler panicked (message)
    CompilerCrash(String),
    CompilerTimeout,
    /// the program was rejected with diagnostics
    Rejected(String),
    /// the generated C code did not compile
    CcFailed(String),
    Ran(Run),
}

impl Outcome {
    pub fn summary(&self) -> String {
        match self {
            Outcome::CompilerCrash(m) => format!("compiler panic: {m}"),
            Outcome::CompilerTimeout => "compiler timed out".to_string(),
            Outcome::Rejected(d) => format!("rejected: {}", first_line(d)),
            Outcome::CcFailed(e) => {
                format!("invalid C: {}", e.lines().find(|l| l.contains("error:")).unwrap_or_else(|| first_line(e)))
            }
            Outcome::Ran(r) => r.summary(),
        }
    }

    /// The optimized analysis rejected the program because a check always fails: a refuted check, or an access
    /// that definitely conflicts with the view of a running task.
    pub fn is_refutation(&self) -> bool {
        matches!(self, Outcome::Rejected(d) if d.contains("always fails") || d.contains("until its future is joined"))
    }

    /// The optimized analysis rejected the program because it does not prove a static obligation that the full
    /// instrumentation leaves to run time (D104 and D45: a potential deadlock, such as a function that may wait
    /// called while a lock is held; D124: a link variable that may link into destroyed or moved storage is used
    /// afterwards; D236: a link into the elements of a growable array is used after a `push` or `pop` on it). Such
    /// a program may run without failing; the rejection is legitimate either way.
    pub fn is_obligation(&self) -> bool {
        let Outcome::Rejected(d) = self else { return false };
        let used_after = |links: &str| d.contains(links) && d.contains("used afterwards");
        d.contains("potential deadlock: ") || used_after("may still link into it and") || used_after("into its elements and")
    }
}

fn first_line(s: &str) -> &str {
    s.lines().next().unwrap_or("")
}

/// A violation of the compiler's guarantee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    /// short slug used in file names and for deduplication
    pub kind: String,
    /// human-readable description
    pub detail: String,
    /// the configurations needed to observe it again (for the reducer)
    pub configs: Vec<Config>,
}

/// The oracle's verdict on one program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// the full instrumentation rejects the program: the generator produced an invalid program
    Rejected(String),
    /// no violation; whether the program panicked (a runtime check failed)
    Pass {
        panicked: bool,
    },
    Violation(Violation),
}

/// Compiles and runs `source` in `configs` and judges the outcomes.
///
/// A refutation (`check ... always fails`) of the optimized analysis on a program that runs without failing in
/// full instrumentation is only a violation if the refuted statement is reached: this is confirmed by running a copy
/// of the program with a marker printed right before that statement.
pub fn check(runner: &Runner, source: &Path, configs: &[Config], tag: &str) -> (Vec<(Config, Outcome)>, Verdict) {
    let outcomes: Vec<(Config, Outcome)> = configs.iter().map(|&c| (c, runner.outcome(source, c, tag))).collect();
    let mut verdict = judge(&outcomes);
    if let Verdict::Violation(v) = &verdict
        && v.kind == "spurious-refutation"
        && !refuted_statement_reached(runner, source, v, tag)
    {
        verdict = Verdict::Pass { panicked: false };
    }
    (outcomes, verdict)
}

const REACHED_MARKER: &str = "@@oof-fuzz-reached@@";

/// Runs the program (in the full configuration of `v`) with a marker printed before the refuted check (see
/// [`probes`]) and reports whether the marker was printed without a subsequent panic. The refuted statement counts as
/// not reached if the code after the marker may exit the block early.
fn refuted_statement_reached(runner: &Runner, source: &Path, v: &Violation, tag: &str) -> bool {
    let mut location = v.detail.split("<program>:").nth(1).unwrap_or("").split(':');
    let Some(line) = location.next().and_then(|l| l.parse::<usize>().ok()) else { return true };
    let column = location.next().and_then(|c| c.parse::<usize>().ok());
    let Ok(text) = std::fs::read_to_string(source) else { return true };
    let lines: Vec<&str> = text.lines().collect();
    if line == 0 || line > lines.len() {
        return true;
    }
    if exits_early(&lines, line - 1) || column.is_some_and(|c| in_catch_fallback(lines[line - 1], c)) {
        return false;
    }
    let probe = runner.work_dir.join(format!("{tag}-probe.oof"));
    let full = v.configs.iter().copied().find(|c| c.hbc == HbcMode::Full).unwrap_or(CONFIGS[0]);
    for program in probes(&lines, line) {
        if std::fs::write(&probe, program).is_err() {
            return true;
        }
        match runner.outcome(&probe, full, tag) {
            Outcome::Ran(r) => return r.stdout.contains(REACHED_MARKER) && r.panic.is_none() && !r.timed_out,
            // the marker cannot stand there (e.g. between the arms of a `match`): try the next place
            Outcome::Rejected(_) => {}
            _ => return true,
        }
    }
    // no probe compiles (e.g. the line continues an expression): keep the violation
    true
}

/// Copies of the program with a marker printed before the (1-based) `line` of a refuted check, in the order they
/// are tried. The location of a check in a block (e.g. the destruction of a place bound by `if some(..) = ..`) may be
/// the block's header: then the marker goes first into the block, and before the header if it cannot stand there
/// (the header of a `match` opens its arms, and the check lies in the scrutinee). A marker before the header may be
/// printed although the check is not reached, which keeps the violation: the error is on the side of reporting.
fn probes(lines: &[&str], line: usize) -> Vec<String> {
    let target = lines[line - 1];
    let indent = &target[..target.len() - target.trim_start().len()];
    let mut places = Vec::new();
    if target.trim_end().ends_with('{') {
        places.push((line, format!("{indent}    ")));
    }
    places.push((line - 1, indent.to_string()));
    places
        .into_iter()
        .map(|(at, indent)| {
            let marker = format!("{indent}io::println(\"{REACHED_MARKER}\")");
            let mut probe = lines.to_vec();
            probe.insert(at, &marker);
            probe.join("\n") + "\n"
        })
        .collect()
}

fn violation(kind: &str, detail: String, configs: &[Config]) -> Verdict {
    Verdict::Violation(Violation { kind: kind.to_string(), detail, configs: configs.to_vec() })
}

/// Judges the outcomes of the configurations present in `outcomes`.
pub fn judge(outcomes: &[(Config, Outcome)]) -> Verdict {
    for (c, o) in outcomes {
        match o {
            Outcome::CompilerCrash(m) => return violation("compiler-crash", format!("{c}: {m}"), &[*c]),
            Outcome::CompilerTimeout => return violation("compiler-hang", format!("{c}: compiler timed out"), &[*c]),
            Outcome::CcFailed(_) => return violation("invalid-c", format!("{c}: {}", o.summary()), &[*c]),
            Outcome::Ran(Run { sanitizer: Some(s), .. }) => {
                return violation(&sanitizer_kind(s), format!("{c}: {s}"), &[*c]);
            }
            _ => {}
        }
    }
    let outcome = |config: Config| outcomes.iter().find(|(c, _)| *c == config).map(|(_, o)| o);
    let get = |hbc, repr| outcome(Config::table(hbc, repr));
    let mut panicked = false;
    let mut rejected = None;
    for repr in [OwnershipRepr::Parent, OwnershipRepr::Label, OwnershipRepr::Descent] {
        let full = Config::table(HbcMode::Full, repr);
        let opt = Config::table(HbcMode::Optimized, repr);
        match (get(HbcMode::Full, repr), get(HbcMode::Optimized, repr)) {
            (Some(Outcome::Rejected(d)), Some(o @ Outcome::Ran(_))) => {
                let detail = format!("{full} rejects ({}) but {opt} compiles: {}", first_line(d), o.summary());
                return violation("full-only-rejection", detail, &[full, opt]);
            }
            (Some(Outcome::Rejected(d)), _) => rejected = Some(d.clone()),
            (Some(Outcome::Ran(f)), o) => {
                panicked |= f.panic.is_some();
                if let Some(v) = o.and_then(|o| compare_modes((full, f), (opt, o))) {
                    return v;
                }
            }
            _ => {}
        }
    }
    for hbc in [HbcMode::Full, HbcMode::Optimized] {
        let parent = Config::table(hbc, OwnershipRepr::Parent);
        // the other lowerings of the same program, with what a difference to the first one is called
        let mut others = vec![
            (Config::table(hbc, OwnershipRepr::Label), "repr-divergence"),
            (Config::table(hbc, OwnershipRepr::Descent), "repr-divergence"),
            (Config::headers(hbc), "metadata-divergence"),
            (Config::mirrors(hbc, MirrorTier::Off), "mirror-divergence"),
            (Config::unpinned(hbc), "pin-divergence"),
        ];
        if hbc == HbcMode::Optimized {
            others.push((Config::unfused(), "fusion-divergence"));
            others.push((Config::forgetful(), "empty-slots-divergence"));
            others.push((Config::registered(), "start-roots-divergence"));
        }
        for (other, kind) in others {
            if let (Some(Outcome::Ran(p)), Some(Outcome::Ran(o))) = (outcome(parent), outcome(other))
                && p.observable() != o.observable()
            {
                let diff = stdout_diff(&p.stdout, &o.stdout);
                let detail = format!("{parent}: {}\n{other}: {}{diff}", p.summary(), o.summary());
                return violation(kind, detail, &[parent, other]);
            }
        }
    }
    match rejected {
        Some(d) => Verdict::Rejected(d),
        None => Verdict::Pass { panicked },
    }
}

/// Compares the optimized outcome with the run of the full instrumentation (same ownership representation).
fn compare_modes((full, f): (Config, &Run), (opt, o): (Config, &Outcome)) -> Option<Verdict> {
    let pair = [full, opt];
    match o {
        Outcome::Rejected(d) if o.is_refutation() => (f.panic.is_none() && !f.timed_out).then(|| {
            let detail = format!("{opt} rejects ({}) but {full} runs without failing: {}", first_line(d), f.summary());
            violation("spurious-refutation", detail, &pair)
        }),
        Outcome::Rejected(_) if o.is_obligation() => None,
        Outcome::Rejected(d) => {
            let detail = format!("{opt} rejects ({}) but {full} compiles", first_line(d));
            Some(violation("optimized-only-rejection", detail, &pair))
        }
        Outcome::Ran(r) if r.observable() != f.observable() => {
            let kind = if f.panic.is_some() && r.panic.is_none() { "missed-check" } else { "mode-divergence" };
            let detail =
                format!("{full}: {}\n{opt}: {}{}", f.summary(), r.summary(), stdout_diff(&f.stdout, &r.stdout));
            Some(violation(kind, detail, &pair))
        }
        _ => None,
    }
}

/// `asan-heap-use-after-free`, `leak`, `ubsan`, ...
fn sanitizer_kind(line: &str) -> String {
    if line.contains("LeakSanitizer") {
        return "leak".to_string();
    }
    if line.contains("runtime error:") {
        return "ubsan".to_string();
    }
    let kind = line.split("AddressSanitizer:").nth(1).unwrap_or("").split_whitespace().next().unwrap_or("unknown");
    let kind: String = kind.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '-').collect();
    format!("asan-{kind}")
}

/// Whether the (1-based) `column` of `line` may lie in the fallback of a `catch` (it follows the start of one): the
/// marker printed before the line does not show that the fallback runs. (The fallback may end before `column`; the
/// approximation errs on the side of not reporting.)
fn in_catch_fallback(line: &str, column: usize) -> bool {
    line.match_indices("catch {").any(|(i, _)| i < column.saturating_sub(1))
}

/// Some line from `start` to the end of the block containing it may leave the block early (`return`, `break`,
/// `continue`, a failure): then a refuted check after the marker need not be reached.
fn exits_early(lines: &[&str], start: usize) -> bool {
    let mut depth = 0usize;
    for l in &lines[start..] {
        let t = l.trim();
        if t.starts_with('}') {
            if depth == 0 {
                return false;
            }
            depth -= 1;
        }
        if t.ends_with('{') {
            depth += 1;
        }
        if ["return", "break", "continue", "oof::", "!!", "?!", ")!"].iter().any(|k| t.contains(k)) {
            return true;
        }
    }
    false
}

/// The essence of a sanitizer report in `stderr`: the error line (without process id and addresses), the access
/// line and the `SUMMARY` line.
fn sanitizer_report(stderr: &str) -> Option<String> {
    let lines: Vec<&str> = stderr.lines().collect();
    let start = lines.iter().position(|l| {
        l.contains("ERROR: AddressSanitizer") || l.contains("ERROR: LeakSanitizer") || l.contains("runtime error:")
    })?;
    let error = lines[start].trim();
    let error = error.split_once("ERROR: ").map_or(error, |(_, e)| e);
    let error = error.split(" on address ").next().unwrap_or(error);
    let mut parts = vec![error.trim().to_string()];
    if let Some(access) = lines.get(start + 1).filter(|l| l.contains(" of size ")) {
        parts.push(access.split(" at 0x").next().unwrap_or(access).trim().to_string());
    }
    if let Some(summary) = lines.iter().find(|l| l.starts_with("SUMMARY: ")) {
        let summary = summary.trim_start_matches("SUMMARY: ");
        // keep the C location: the file name only
        parts.push(summary.split(' ').map(|w| w.rsplit('/').next().unwrap_or(w)).collect::<Vec<_>>().join(" "));
    }
    Some(parts.join("; "))
}

/// The first differing line of two outputs (empty if they are equal).
fn stdout_diff(a: &str, b: &str) -> String {
    let (mut la, mut lb) = (a.lines(), b.lines());
    for n in 1.. {
        match (la.next(), lb.next()) {
            (None, None) => return String::new(),
            (x, y) if x == y => {}
            (x, y) => return format!("\nfirst difference in line {n} of stdout: {x:?} vs {y:?}"),
        }
    }
    unreachable!()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rejected(diagnostic: &str) -> Outcome {
        Outcome::Rejected(format!("<program>:8:5: error: {diagnostic}"))
    }

    #[test]
    fn static_obligations_are_no_refutations() {
        let obligations = [
            "potential deadlock: `f` may lock `a`, but it is called while a lock that comes later in the lock order is held",
            "destroying `x` at the end of the scope, but `r` may still link into it and is used afterwards",
            "`push` onto `b` may relocate its buffer, but `r` still links into its elements and is used afterwards",
            "`pop` from `b` removes an element of its buffer, but `r`, `s` still link into its elements and are used afterwards",
            "`add` may push onto `b` and relocate its buffer, but `r` still links into its elements and is used afterwards",
        ];
        for d in obligations {
            assert!(rejected(d).is_obligation(), "{d}");
            assert!(!rejected(d).is_refutation(), "{d}");
        }
    }

    #[test]
    fn refutations_and_other_errors_are_no_obligations() {
        let refuted =
            rejected("lifetime check L0001 always fails: destroying `x` at the end of the scope, but `r` still links into it");
        assert!(refuted.is_refutation() && !refuted.is_obligation());
        let other = rejected("mismatched types: expected `i32`, found `u1`");
        assert!(!other.is_refutation() && !other.is_obligation());
    }

    fn marker(indent: &str) -> String {
        format!("{indent}io::println(\"{REACHED_MARKER}\")")
    }

    #[test]
    fn probe_marker_precedes_a_statement() {
        let lines = ["u8 main() {", "    a", "    0", "}"];
        assert_eq!(probes(&lines, 2), vec![format!("u8 main() {{\n{}\n    a\n    0\n}}\n", marker("    "))]);
    }

    #[test]
    fn probe_marker_of_a_block_header_falls_back_before_the_header() {
        // the check may lie in the scrutinee of a `match`, where a marker between the arms does not compile
        let lines = ["u8 main() {", "    match f(x.v) {", "    _ => 0,", "    }", "}"];
        let [inside, before] = probes(&lines, 2).try_into().expect("two probes");
        assert!(inside.contains(&format!("match f(x.v) {{\n{}\n", marker("        "))));
        assert!(before.contains(&format!("{}\n    match f(x.v) {{\n", marker("    "))));
    }
}
