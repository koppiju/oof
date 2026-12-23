//! A memo table that threads share: the answers to a query, each computed once per key.

use std::fmt;
use std::hash::Hash;
use std::sync::{PoisonError, RwLock};

use crate::utils::fx_hash::FxHashMap;

/// The answers of a query that is a function of its key alone, so that every thread that computes one computes the
/// same value: of two threads that compute the same answer at the same time, the first one's is kept.
pub struct Memo<K, V>(RwLock<FxHashMap<K, V>>);

impl<K, V> Default for Memo<K, V> {
    fn default() -> Memo<K, V> {
        Memo(RwLock::new(FxHashMap::default()))
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for Memo<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Memo").field(&*self.0.read().unwrap_or_else(PoisonError::into_inner)).finish()
    }
}

impl<K: Hash + Eq, V: Clone> Memo<K, V> {
    /// The answer for `key`, computed by `compute` the first time. No lock is held while it runs: it may ask this
    /// memo about other keys. (A thread that panicked in `compute` left nothing half-written behind: an answer is
    /// added whole.)
    pub fn get(&self, key: K, compute: impl FnOnce() -> V) -> V {
        if let Some(known) = self.0.read().unwrap_or_else(PoisonError::into_inner).get(&key) {
            return known.clone();
        }
        let answer = compute();
        self.0.write().unwrap_or_else(PoisonError::into_inner).entry(key).or_insert(answer).clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_memo_computes_each_answer_once() {
        let memo: Memo<u32, u32> = Memo::default();
        let calls = std::cell::Cell::new(0);
        let square = |t: u32| {
            calls.set(calls.get() + 1);
            t * t
        };
        assert_eq!(memo.get(3, || square(3)), 9);
        assert_eq!(memo.get(3, || square(3)), 9);
        assert_eq!(memo.get(4, || square(4)), 16);
        assert_eq!(calls.get(), 2);
    }

    #[test]
    fn a_computation_may_ask_the_memo_about_other_keys() {
        let memo: Memo<u32, u32> = Memo::default();
        assert_eq!(memo.get(2, || memo.get(1, || 1) + 1), 2);
        assert_eq!(memo.get(1, || unreachable!()), 1);
    }

    #[test]
    fn threads_share_the_answers() {
        let memo: Memo<u32, u32> = Memo::default();
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| (0..100).for_each(|k| assert_eq!(memo.get(k, || k + 1), k + 1)));
            }
        });
        assert_eq!(memo.get(99, || unreachable!()), 100);
    }
}
