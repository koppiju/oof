//! A union-find structure over arbitrary keys (disjoint sets with path compression).

use std::hash::Hash;

use crate::utils::fx_hash::FxHashMap;

/// Disjoint sets of keys; a key that was never united with another one is a set of its own.
#[derive(Debug, Clone)]
pub struct UnionFind<T> {
    parent: FxHashMap<T, T>,
}

impl<T> Default for UnionFind<T> {
    fn default() -> Self {
        UnionFind { parent: FxHashMap::default() }
    }
}

impl<T: Copy + Eq + Hash> UnionFind<T> {
    /// The representative of the set of `x`.
    pub fn find(&mut self, x: T) -> T {
        let p = *self.parent.entry(x).or_insert(x);
        if p == x {
            return x;
        }
        let r = self.find(p);
        self.parent.insert(x, r);
        r
    }

    /// Unites the sets of `a` and `b`; returns whether they were different.
    pub fn union(&mut self, a: T, b: T) -> bool {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent.insert(ra, rb);
        }
        ra != rb
    }

    /// The keys that were ever looked up or united.
    pub fn keys(&self) -> impl Iterator<Item = T> + '_ {
        self.parent.keys().copied()
    }
}

#[cfg(test)]
mod tests {
    use super::UnionFind;

    #[test]
    fn unites_transitively() {
        let mut u = UnionFind::default();
        assert!(u.union(1, 2));
        assert!(u.union(2, 3));
        assert!(!u.union(1, 3));
        assert_eq!(u.find(1), u.find(3));
        assert_ne!(u.find(1), u.find(4));
    }
}
