//! The runs of the pipeline in the background: the front end of the newest texts and the back end of an analysis,
//! each on a thread of its own and under a cancellation token ([`crate::utils::cancel`]), so that the server stops a
//! run as soon as an edit makes its result useless.

use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::thread;

use crate::passes::resolver::Overlay;
use crate::utils::cancel::{self, Token};

use super::analysis::{BackEndJob, BackEndResults, RestJob, RestResults, Snapshot};

/// What a run computes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// the front end of the texts of a generation ([`Snapshot::analyse`])
    FrontEnd,
    /// the back end of an analysis ([`BackEndJob::run`])
    BackEnd,
    /// what holds in the programs of an analysis despite their errors ([`RestJob::run`])
    Rest,
}

/// How a run ended.
pub enum Outcome {
    /// the front end is done
    Analysed(Box<Snapshot>),
    /// the back end is done
    Checked(BackEndResults),
    /// what holds despite the errors is known
    CheckedRest(RestResults),
    /// the run stopped because it was cancelled
    Cancelled,
    /// the compiler failed (panicked) on the input
    Failed(Kind),
}

/// A run in the background, for the texts of the generation `generation` of the documents.
#[derive(Debug)]
pub struct Run {
    pub generation: u64,
    pub kind: Kind,
    token: Token,
}

impl Run {
    /// Asks the run to stop at its next checkpoint; it then ends with [`Outcome::Cancelled`].
    pub fn cancel(&self) {
        self.token.cancel();
    }

    /// Starts the front end of the programs rooted at `roots` with the document texts `sources` (of the generation
    /// `generation`); `done` receives the outcome on the thread of the run.
    pub fn analyse(generation: u64, roots: Vec<PathBuf>, sources: Overlay, done: impl FnOnce(Outcome) + Send + 'static) -> Run {
        let work = move || Outcome::Analysed(Box::new(Snapshot::analyse(generation, &roots, sources)));
        Run::spawn(generation, Kind::FrontEnd, work, done)
    }

    /// Starts the back end `job` of the analysis of the generation `generation`.
    pub fn check(generation: u64, job: BackEndJob, done: impl FnOnce(Outcome) + Send + 'static) -> Run {
        Run::spawn(generation, Kind::BackEnd, move || Outcome::Checked(job.run()), done)
    }

    /// Starts `job` for the programs with errors of the analysis of the generation `generation`.
    pub fn check_rest(generation: u64, job: RestJob, done: impl FnOnce(Outcome) + Send + 'static) -> Run {
        Run::spawn(generation, Kind::Rest, move || Outcome::CheckedRest(job.run()), done)
    }

    fn spawn(
        generation: u64,
        kind: Kind,
        work: impl FnOnce() -> Outcome + Send + 'static,
        done: impl FnOnce(Outcome) + Send + 'static,
    ) -> Run {
        let token = Token::default();
        let run_token = token.clone();
        thread::spawn(move || {
            let outcome = match panic::catch_unwind(AssertUnwindSafe(|| cancel::run(run_token, work))) {
                Ok(Ok(outcome)) => outcome,
                Ok(Err(cancel::Cancelled)) => Outcome::Cancelled,
                Err(_) => Outcome::Failed(kind),
            };
            done(outcome);
        });
        Run { generation, kind, token }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc;

    use super::*;

    /// Runs `work` in the background, released by the returned sender; the outcome arrives at the receiver.
    fn gated(work: impl FnOnce() -> Outcome + Send + 'static) -> (Run, mpsc::Sender<()>, mpsc::Receiver<Outcome>) {
        let (release, gate) = mpsc::channel::<()>();
        let (done, outcome) = mpsc::channel();
        let work = move || {
            gate.recv().expect("released");
            work()
        };
        let run = Run::spawn(1, Kind::BackEnd, work, move |o| done.send(o).expect("received"));
        (run, release, outcome)
    }

    #[test]
    fn a_cancelled_run_ends_at_its_next_checkpoint() {
        let (run, release, outcome) = gated(|| {
            cancel::checkpoint();
            Outcome::Failed(Kind::FrontEnd)
        });
        run.cancel();
        release.send(()).unwrap();
        assert!(matches!(outcome.recv().unwrap(), Outcome::Cancelled));
    }

    #[test]
    fn a_run_on_which_the_compiler_fails_ends_as_failed() {
        let (_run, release, outcome) = gated(|| panic!("a bug"));
        release.send(()).unwrap();
        assert!(matches!(outcome.recv().unwrap(), Outcome::Failed(Kind::BackEnd)));
    }
}
