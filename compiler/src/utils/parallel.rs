//! Independent pieces of work of one pass, done on a thread per core.
//!
//! The work must not depend on the order it is done in: each piece reads shared data that does not change while the
//! pieces run (memo tables, [`crate::utils::memo::Memo`], answer every thread the same) and returns its result, and
//! the results come back in the order of the pieces. So the output of a pass is the same with any number of threads.

use std::sync::atomic::{AtomicUsize, Ordering};

use crate::utils::cancel;

/// The variable that sets the number of threads (`1`: the current thread does all the work).
pub const THREADS_VAR: &str = "OOFC_THREADS";

/// The stack of each thread: as large as the main thread's (the analyses recurse over types and bodies).
const STACK: usize = 8 << 20;

/// The number of threads the passes use: `OOFC_THREADS` if it is set to a positive number, else one per core (one in
/// the WebAssembly build, which has no threads).
pub fn threads() -> usize {
    if cfg!(target_family = "wasm") {
        return 1;
    }
    let set = std::env::var(THREADS_VAR).ok().and_then(|v| v.trim().parse::<usize>().ok()).filter(|n| *n > 0);
    set.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from))
}

/// `f` of every one of `items`, in their order, computed by the current thread and up to [`threads`] − 1 more, each
/// taking the next item until none is left. (A thread that cannot be spawned leaves its share to the others.) A
/// panic of `f` is propagated, and so is the cancellation of the pipeline: every thread stops before its next item
/// ([`cancel::checkpoint`]).
pub fn map<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let threads = threads().min(items.len());
    if threads <= 1 {
        let one = |item| {
            cancel::checkpoint();
            f(item)
        };
        return items.iter().map(one).collect();
    }
    let next = AtomicUsize::new(0);
    let work = || {
        let mut done = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(item) = items.get(i) else { return done };
            cancel::checkpoint();
            done.push((i, f(item)));
        }
    };
    let token = cancel::current();
    let helper = || {
        cancel::adopt(token.clone());
        work()
    };
    let mut results: Vec<Option<R>> = items.iter().map(|_| None).collect();
    std::thread::scope(|scope| {
        let builder = || std::thread::Builder::new().name("oof-worker".into()).stack_size(STACK);
        let helpers: Vec<_> = (1..threads).filter_map(|_| builder().spawn_scoped(scope, helper).ok()).collect();
        let mine = work();
        let theirs = helpers.into_iter().map(|h| h.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload)));
        for (i, r) in theirs.flatten().chain(mine) {
            results[i] = Some(r);
        }
    });
    results.into_iter().map(|r| r.expect("every item was taken by a thread")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn results_come_in_the_order_of_the_items() {
        let items: Vec<u64> = (0..1000).collect();
        assert_eq!(map(&items, |x| x * x), items.iter().map(|x| x * x).collect::<Vec<_>>());
        assert_eq!(map(&[] as &[u64], |x| *x), Vec::<u64>::new());
    }

    #[test]
    #[should_panic(expected = "item 7")]
    fn a_panic_is_propagated() {
        let items: Vec<u32> = (0..64).collect();
        map(&items, |x| if *x == 7 { panic!("item 7") } else { *x });
    }

    #[test]
    fn a_cancelled_pipeline_stops_every_thread() {
        let token = cancel::Token::default();
        let items: Vec<u32> = (0..10_000).collect();
        let done = AtomicUsize::new(0);
        let result = cancel::run(token.clone(), || {
            map(&items, |x| {
                match *x {
                    10 => token.cancel(),
                    // no thread gets past the item it is on before the cancellation
                    11.. => while !token.is_cancelled() { std::thread::yield_now() },
                    _ => {}
                }
                done.fetch_add(1, Ordering::Relaxed)
            })
        });
        assert_eq!(result, Err(cancel::Cancelled));
        // (each thread finishes the item it is on, and takes no other)
        assert!(done.load(Ordering::Relaxed) <= 10 + threads());
    }
}
