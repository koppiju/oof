//! Cooperative cancellation of a compilation, for the language server: a check of a text that the user has edited
//! since is stopped instead of finishing a result nobody will see.
//!
//! A thread runs the pipeline under a [`Token`] with [`run`]; the pipeline calls [`checkpoint`] at the points where
//! it may stop (the start of every timed phase, see [`crate::utils::timing::phase`], and between the functions of
//! the longest analyses). Once the token is cancelled, the next checkpoint unwinds to [`run`], which returns
//! [`Cancelled`]. Unwinding drops what the pipeline built so far, so a cancelled pipeline must work on data of its
//! own (the language server checks copies). Without a token, as in `oofc build`, a checkpoint costs one
//! thread-local read and never stops.
//!
//! Threads that the pipeline starts for a part of its work either have no token (the parser threads: their part runs
//! to its end, and the next checkpoint of the thread that waits for them stops) or [`adopt`] the token of the
//! pipeline (the threads of [`crate::utils::parallel::map`]: they stop at their own checkpoints, and the unwinding
//! reaches the pipeline's thread when it joins them).

use std::cell::RefCell;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// Asks the pipeline running under it to stop; clones share the request.
#[derive(Debug, Clone, Default)]
pub struct Token(Arc<AtomicBool>);

impl Token {
    /// Asks the pipeline to stop at its next checkpoint.
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// The pipeline stopped at a checkpoint because its token was cancelled (also the payload of the unwinding).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cancelled;

thread_local! {
    /// The token of the pipeline running on this thread, if any.
    static CURRENT: RefCell<Option<Token>> = const { RefCell::new(None) };
}

/// Runs `f` on the current thread under `token`: `Err(Cancelled)` if `f` stopped at a checkpoint after the token
/// was cancelled. Other panics of `f` are passed on.
pub fn run<T>(token: Token, f: impl FnOnce() -> T) -> Result<T, Cancelled> {
    let outer = CURRENT.replace(Some(token));
    let result = panic::catch_unwind(AssertUnwindSafe(f));
    CURRENT.set(outer);
    match result {
        Ok(value) => Ok(value),
        Err(payload) if payload.is::<Cancelled>() => Err(Cancelled),
        Err(payload) => panic::resume_unwind(payload),
    }
}

/// The token of the pipeline running on the current thread, for the threads it starts ([`adopt`]).
pub fn current() -> Option<Token> {
    CURRENT.with_borrow(Clone::clone)
}

/// Makes `token` the token of the current thread, a thread started by a pipeline for a part of its work. A checkpoint
/// of the thread that stops unwinds it to where the pipeline joins it, which passes the unwinding on.
pub fn adopt(token: Option<Token>) {
    CURRENT.set(token);
}

/// Stops the pipeline (unwinds to [`run`]) if the token of the current thread is cancelled.
pub fn checkpoint() {
    let cancelled = CURRENT.with_borrow(|token| token.as_ref().is_some_and(Token::is_cancelled));
    if cancelled {
        // `resume_unwind` skips the panic hook: stopping is not an error to print
        panic::resume_unwind(Box::new(Cancelled));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_pipeline_runs_to_its_end_unless_cancelled() {
        let token = Token::default();
        assert_eq!(run(token, || { checkpoint(); 1 }), Ok(1));
    }

    #[test]
    fn a_cancelled_pipeline_stops_at_the_next_checkpoint() {
        let token = Token::default();
        let mut reached = Vec::new();
        let result = run(token.clone(), || {
            reached.push(1);
            token.cancel();
            reached.push(2);
            checkpoint();
            reached.push(3);
        });
        assert_eq!(result, Err(Cancelled));
        assert_eq!(reached, [1, 2], "the work after the checkpoint is not done");
    }

    #[test]
    fn checkpoints_without_a_token_never_stop() {
        checkpoint();
        let token = Token::default();
        token.cancel();
        assert_eq!(run(token, || 7), Ok(7), "no checkpoint was reached");
        // the token is gone once `run` returns
        checkpoint();
    }

    #[test]
    fn other_panics_are_passed_on() {
        let result = panic::catch_unwind(|| run(Token::default(), || panic!("a bug")));
        assert!(result.is_err());
    }
}
