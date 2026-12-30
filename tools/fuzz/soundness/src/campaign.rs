//! A fuzzing campaign: generates programs in parallel jobs, judges them, reduces and saves violations, and keeps
//! statistics (acceptance rate, rejection reasons, violations).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::findings::Findings;
use crate::generator::{Limits, generate};
use crate::oracle::{self, CONFIGS, Runner, Verdict, Violation};
use crate::reduce::reduce;

/// Parameters of a campaign.
pub struct Campaign {
    pub seed: u64,
    pub count: u64,
    pub jobs: usize,
    pub runner: Runner,
    pub limits: Limits,
    /// the configurations every program is compiled in
    pub configs: Vec<oracle::Config>,
    pub findings: Findings,
    /// reduce and save at most this many violations per signature (0: do not save)
    pub max_per_signature: usize,
    /// candidates tried per reduction
    pub reduce_budget: usize,
}

#[derive(Debug, Default)]
pub struct Stats {
    pub programs: u64,
    pub rejected: u64,
    pub panicked: u64,
    /// programs the optimized analysis rejected as definitely failing a check
    pub refuted: u64,
    /// normalized first diagnostic → count
    pub rejections: BTreeMap<String, u64>,
    /// signature → seeds
    pub violations: BTreeMap<String, Vec<u64>>,
    pub saved: Vec<PathBuf>,
}

impl Stats {
    pub fn print(&self) {
        let accepted = self.programs - self.rejected;
        let rate = if self.programs == 0 { 0.0 } else { 100.0 * accepted as f64 / self.programs as f64 };
        println!(
            "programs: {}  accepted: {accepted} ({rate:.1}%)  panicked (full): {}  refuted (optimized): {}",
            self.programs, self.panicked, self.refuted
        );
        let mut reasons: Vec<_> = self.rejections.iter().collect();
        reasons.sort_by(|a, b| b.1.cmp(a.1));
        for (r, n) in reasons.iter().take(12) {
            println!("  rejected {n:>5}x: {r}");
        }
        for (sig, seeds) in &self.violations {
            let shown: Vec<String> = seeds.iter().take(8).map(u64::to_string).collect();
            println!("violation {sig}: {} programs (seeds {})", seeds.len(), shown.join(", "));
        }
        for p in &self.saved {
            println!("saved {}", p.display());
        }
    }
}

impl Campaign {
    pub fn run(&self) -> Stats {
        let next = AtomicU64::new(0);
        let stats = Mutex::new(Stats::default());
        std::thread::scope(|s| {
            for job in 0..self.jobs {
                let (next, stats) = (&next, &stats);
                s.spawn(move || self.job(job, next, stats));
            }
        });
        stats.into_inner().expect("stats lock")
    }

    fn job(&self, job: usize, next: &AtomicU64, stats: &Mutex<Stats>) {
        let runner = Runner { work_dir: self.runner.work_dir.join(format!("job{job}")), ..self.runner.clone() };
        std::fs::create_dir_all(&runner.work_dir).expect("create work directory");
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= self.count {
                return;
            }
            let seed = self.seed.wrapping_add(i);
            let source = generate(seed, self.limits);
            let file = runner.work_dir.join("program.oof");
            std::fs::write(&file, &source).expect("write program");
            let (outcomes, verdict) = oracle::check(&runner, &file, &self.configs, "p");
            let save = {
                let mut st = stats.lock().expect("stats lock");
                st.programs += 1;
                st.refuted += u64::from(outcomes.iter().any(|(_, o)| o.is_refutation()));
                if st.programs.is_multiple_of(250) {
                    eprintln!(
                        "[{} programs, {} rejected, {} violating]",
                        st.programs,
                        st.rejected,
                        st.violations.values().map(Vec::len).sum::<usize>()
                    );
                }
                match &verdict {
                    Verdict::Rejected(d) => {
                        st.rejected += 1;
                        *st.rejections.entry(normalize_diagnostic(d)).or_default() += 1;
                        None
                    }
                    Verdict::Pass { panicked } => {
                        st.panicked += u64::from(*panicked);
                        None
                    }
                    Verdict::Violation(v) => {
                        let sig = signature(v);
                        eprintln!("seed {seed}: {sig}: {}", v.detail.lines().next().unwrap_or(""));
                        let seeds = st.violations.entry(sig).or_default();
                        seeds.push(seed);
                        (seeds.len() <= self.max_per_signature).then(|| v.clone())
                    }
                }
            };
            if let Some(v) = save {
                let path = self.minimize_and_save(&runner, &source, &v, Some(seed));
                eprintln!("seed {seed}: saved {}", path.display());
                stats.lock().expect("stats lock").saved.push(path);
            }
        }
    }

    /// Reduces `source` while it shows a violation of the same signature, then saves it.
    pub fn minimize_and_save(&self, runner: &Runner, source: &str, v: &Violation, seed: Option<u64>) -> PathBuf {
        let (reduced, outcomes, verdict) = minimize(runner, source, v, self.reduce_budget);
        let final_v = match verdict {
            Verdict::Violation(fv) => fv,
            _ => v.clone(),
        };
        self.findings.save(&final_v, seed, &outcomes, &reduced)
    }
}

/// Reduces `source` while it shows a violation with the signature of `v` in the configurations of `v`. Returns
/// the reduced program with its outcomes and verdict in all configurations.
pub fn minimize(
    runner: &Runner,
    source: &str,
    v: &Violation,
    budget: usize,
) -> (String, Vec<(oracle::Config, oracle::Outcome)>, Verdict) {
    let sig = signature(v);
    let file = runner.work_dir.join("candidate.oof");
    let reduced = reduce(source, budget, |candidate| {
        std::fs::write(&file, candidate).expect("write candidate");
        let (_, verdict) = oracle::check(runner, &file, &v.configs, "r");
        matches!(verdict, Verdict::Violation(w) if signature(&w) == sig)
    });
    std::fs::write(&file, &reduced).expect("write candidate");
    let (outcomes, verdict) = oracle::check(runner, &file, &CONFIGS, "r");
    (reduced, outcomes, verdict)
}

/// The deduplication key of a violation: its kind, refined by the failing check (`L`, `R`, `O`, ...) or the
/// crashing compiler location.
pub fn signature(v: &Violation) -> String {
    if let Some(rest) = v.detail.split("runtime check ").nth(1) {
        let check: String = rest.chars().take_while(char::is_ascii_alphabetic).collect();
        return format!("{}[{check}]", v.kind);
    }
    if let Some(rest) = v.detail.split("panicked at ").nth(1) {
        let at = rest.split_whitespace().next().unwrap_or("").trim_end_matches(':');
        return format!("{}[{at}]", v.kind);
    }
    if v.kind == "invalid-c"
        && let Some(msg) = v.detail.split("error: ").nth(1)
    {
        // the C error with type names elided
        let msg: String = msg.split('\'').enumerate().map(|(i, part)| if i % 2 == 1 { "_" } else { part }).collect();
        return format!("{}[{}]", v.kind, msg.trim());
    }
    if v.kind.starts_with("asan") || v.kind == "leak" || v.kind == "ubsan" {
        // the function the sanitizer reports, with generated names (`oof_f_12`, `oof_relabel_3`) normalized
        let function = v.detail.rsplit(" in ").next().filter(|_| v.detail.contains(" in ")).unwrap_or("?");
        let function: String =
            function.split_whitespace().next().unwrap_or("?").chars().filter(|c| !c.is_ascii_digit()).collect();
        let config = v.configs.first().map_or(String::new(), |c| c.to_string());
        return format!("{}[{config}, {}]", v.kind, function.trim_end_matches('_'));
    }
    v.kind.clone()
}

/// The first diagnostic without its location, with quoted names replaced by `_` (for grouping rejections).
fn normalize_diagnostic(d: &str) -> String {
    let first = d.lines().next().unwrap_or("");
    let msg = first.splitn(4, ':').nth(3).unwrap_or(first).trim();
    let mut out = String::new();
    let mut quoted = false;
    for c in msg.chars() {
        match c {
            '`' if !quoted => {
                quoted = true;
                out.push_str("`_");
            }
            '`' => {
                quoted = false;
                out.push('`');
            }
            _ if quoted => {}
            c if c.is_ascii_digit() => {}
            c => out.push(c),
        }
    }
    out
}

/// The default work directory: `target/oof-fuzz` of the workspace.
pub fn default_work_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../compiler/target/oof-fuzz")
}

/// The default findings directory: `tools/fuzz/soundness/findings`.
pub fn default_findings_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("findings")
}
