//! A fast hasher for maps and sets keyed by small ids (locals, types, definitions).
//!
//! The standard `HashMap` hashes with SipHash, which resists collision attacks on untrusted keys but costs more than
//! the rest of a lookup for a `u32` key. The analyses key their hot maps by ids the compiler assigned itself, so the
//! multiply-rotate hash of rustc (`FxHasher`) is enough. Iteration order differs from the standard maps (and is the
//! same in every run): code that depends on it must not use these maps either way.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// A `HashMap` with [`FxHasher`].
pub type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// A `HashSet` with [`FxHasher`].
pub type FxHashSet<T> = HashSet<T, BuildHasherDefault<FxHasher>>;

/// The hasher of rustc: every word is folded into the state by a rotation, an xor and a multiplication.
#[derive(Debug, Default, Clone, Copy)]
pub struct FxHasher {
    hash: u64,
}

/// An odd constant with well-distributed bits (as in rustc's `FxHasher`).
const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl FxHasher {
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }
}

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            self.add(u64::from_le_bytes(chunk.try_into().expect("a chunk of 8 bytes")));
        }
        let rest = chunks.remainder();
        if !rest.is_empty() {
            let mut word = [0u8; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.add(u64::from_le_bytes(word));
        }
    }

    fn write_u8(&mut self, i: u8) {
        self.add(u64::from(i));
    }

    fn write_u16(&mut self, i: u16) {
        self.add(u64::from(i));
    }

    fn write_u32(&mut self, i: u32) {
        self.add(u64::from(i));
    }

    fn write_u64(&mut self, i: u64) {
        self.add(i);
    }

    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }

    fn finish(&self) -> u64 {
        self.hash
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::{BuildHasher, Hash};

    fn hash<T: Hash>(t: &T) -> u64 {
        BuildHasherDefault::<FxHasher>::default().hash_one(t)
    }

    #[test]
    fn equal_keys_hash_equally_and_small_ids_apart() {
        assert_eq!(hash(&(3u32, true)), hash(&(3u32, true)));
        let hashes: HashSet<u64> = (0u32..1000).map(|i| hash(&i)).collect();
        assert_eq!(hashes.len(), 1000);
        assert_ne!(hash(&"ab"), hash(&"ba"));
    }

    #[test]
    fn maps_and_sets_work_as_usual() {
        let mut map: FxHashMap<u32, &str> = FxHashMap::default();
        map.insert(7, "seven");
        map.insert(7, "sieben");
        map.insert(8, "acht");
        assert_eq!(map.get(&7), Some(&"sieben"));
        assert_eq!(map.len(), 2);
        let set: FxHashSet<(u32, u32)> = [(1, 2), (2, 1), (1, 2)].into_iter().collect();
        assert_eq!(set.len(), 2);
    }
}
