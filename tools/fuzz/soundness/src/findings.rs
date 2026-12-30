//! Saving reproducers: `NNN_<kind>.oof` with a header comment describing the observed violation.

use std::path::{Path, PathBuf};
use std::sync::Mutex;

use crate::oracle::{Config, Outcome, Violation};

/// The directory of saved findings; numbering is serialized across jobs.
pub struct Findings {
    dir: PathBuf,
    lock: Mutex<()>,
}

impl Findings {
    pub fn new(dir: PathBuf) -> Findings {
        Findings { dir, lock: Mutex::new(()) }
    }

    /// Saves `source` as the next finding; returns its path.
    pub fn save(&self, v: &Violation, seed: Option<u64>, outcomes: &[(Config, Outcome)], source: &str) -> PathBuf {
        let _guard = self.lock.lock().expect("findings lock");
        std::fs::create_dir_all(&self.dir).expect("create findings directory");
        let n = next_number(&self.dir);
        let path = self.dir.join(format!("{n:03}_{}.oof", v.kind));
        std::fs::write(&path, format!("{}{source}", header(v, seed, outcomes))).expect("write finding");
        path
    }
}

/// One more than the highest `NNN_` prefix in `dir`.
fn next_number(dir: &Path) -> usize {
    std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .filter_map(|e| e.ok()?.file_name().to_str()?.split('_').next()?.parse::<usize>().ok())
        .max()
        .map_or(1, |n| n + 1)
}

/// The header comment of a finding.
pub fn header(v: &Violation, seed: Option<u64>, outcomes: &[(Config, Outcome)]) -> String {
    let mut h = format!("// oof-fuzz finding: {}\n", v.kind);
    if let Some(seed) = seed {
        h.push_str(&format!("// generated from seed {seed} (minimized)\n"));
    }
    h.push_str("// violation:\n");
    for l in v.detail.lines() {
        h.push_str(&format!("//   {l}\n"));
    }
    h.push_str("// outcomes of the minimized program:\n");
    for (c, o) in outcomes {
        h.push_str(&format!("//   {c}: {}\n", o.summary().replace('\n', " ")));
    }
    h.push_str("// re-check: cargo run -p oof-fuzz --release -- check <this file>\n");
    h
}
