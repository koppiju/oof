//! Maps from the locals of a body to values, and sets of locals, cheap to clone.
//!
//! Forward analyses clone their state for every block and every branch edge. A state that maps many locals (one
//! per call, one per started task) copied all entries with every clone: quadratic in the size of the function.
//! [`LocalMap`] keeps a few entries in a sorted vector (one allocation, copied whole by a clone: most bodies map
//! only a handful of locals) and more of them in chunks of consecutive locals that clones share until one of them
//! writes into a chunk (copy on write), so a clone copies one pointer per chunk and a write copies one chunk.
//! [`LocalSet`] is a bit set of locals, for sets that a state copies before it changes them (one small allocation
//! instead of the nodes of a tree).

use std::rc::Rc;

use crate::datastructures::ir::mir::Local;
use crate::utils::fx_hash::FxHashMap;

/// The most entries kept in the sorted vector; a map with more switches to chunks for good.
const SMALL: usize = 32;

/// The number of consecutive locals in a chunk.
const CHUNK: usize = 16;

type Chunk<V> = [Option<V>; CHUNK];

/// A map from locals to values. Iteration visits the locals in increasing order.
#[derive(Debug, Clone)]
pub(crate) struct LocalMap<V>(Repr<V>);

#[derive(Debug, Clone)]
enum Repr<V> {
    /// the entries sorted by local
    Small(Vec<(Local, V)>),
    /// chunk `i` holds the values of the locals `i * CHUNK ..`; `None` where no local of the chunk has one
    Chunked(Vec<Option<Rc<Chunk<V>>>>),
}

impl<V> Default for LocalMap<V> {
    fn default() -> LocalMap<V> {
        LocalMap(Repr::Small(Vec::new()))
    }
}

/// The chunk and the slot in it of the local `l`.
fn position(l: Local) -> (usize, usize) {
    let i = l.0 as usize;
    (i / CHUNK, i % CHUNK)
}

impl<V: Clone> LocalMap<V> {
    pub(crate) fn get(&self, l: &Local) -> Option<&V> {
        match &self.0 {
            Repr::Small(v) => v.binary_search_by_key(l, |(x, _)| *x).ok().map(|i| &v[i].1),
            Repr::Chunked(chunks) => {
                let (c, k) = position(*l);
                chunks.get(c)?.as_ref()?[k].as_ref()
            }
        }
    }

    /// Whether `l` has a value.
    pub(crate) fn contains_key(&self, l: &Local) -> bool {
        self.get(l).is_some()
    }

    pub(crate) fn insert(&mut self, l: Local, value: V) {
        match &mut self.0 {
            Repr::Small(v) => match v.binary_search_by_key(&l, |(x, _)| *x) {
                Ok(i) => v[i].1 = value,
                Err(i) => {
                    v.insert(i, (l, value));
                    self.grow();
                }
            },
            Repr::Chunked(chunks) => *chunk_slot(chunks, l) = Some(value),
        }
    }

    /// The value of `l`, inserted as `V::default()` if it has none.
    pub(crate) fn entry_or_default(&mut self, l: Local) -> &mut V
    where
        V: Default,
    {
        if let Repr::Small(v) = &mut self.0
            && let Err(i) = v.binary_search_by_key(&l, |(x, _)| *x)
        {
            v.insert(i, (l, V::default()));
            self.grow();
        }
        match &mut self.0 {
            Repr::Small(v) => {
                let i = v.binary_search_by_key(&l, |(x, _)| *x).expect("inserted");
                &mut v[i].1
            }
            Repr::Chunked(chunks) => chunk_slot(chunks, l).get_or_insert_with(V::default),
        }
    }

    /// Switches a sorted vector that grew past [`SMALL`] entries to chunks.
    fn grow(&mut self) {
        if let Repr::Small(v) = &mut self.0
            && v.len() > SMALL
        {
            let mut chunks = Vec::new();
            for (l, value) in std::mem::take(v) {
                *chunk_slot(&mut chunks, l) = Some(value);
            }
            self.0 = Repr::Chunked(chunks);
        }
    }

    pub(crate) fn remove(&mut self, l: &Local) -> Option<V> {
        match &mut self.0 {
            Repr::Small(v) => {
                let i = v.binary_search_by_key(l, |(x, _)| *x).ok()?;
                Some(v.remove(i).1)
            }
            Repr::Chunked(chunks) => {
                let (c, k) = position(*l);
                let chunk = chunks.get_mut(c)?.as_mut()?;
                chunk[k].as_ref()?;
                Rc::make_mut(chunk)[k].take()
            }
        }
    }

    /// Merges every entry of `other` into the value of its local here (inserted as `V::default()` if missing) with
    /// `merge(value, other_value)`, which returns whether it changed the value; returns whether any value changed.
    /// `merge` must change nothing when both values are equal (a union): equal values, and chunks shared with
    /// `other`, are skipped (so that a chunk shared with a third map is not copied for nothing).
    pub(crate) fn merge_from(&mut self, other: &LocalMap<V>, mut merge: impl FnMut(&mut V, &V) -> bool) -> bool
    where
        V: Default + PartialEq,
    {
        let mut merge_one = |map: &mut LocalMap<V>, l: Local, x: &V| {
            if map.get(&l) == Some(x) { false } else { merge(map.entry_or_default(l), x) }
        };
        let mut changed = false;
        match &other.0 {
            Repr::Small(v) => {
                for (l, x) in v {
                    changed |= merge_one(self, *l, x);
                }
            }
            Repr::Chunked(theirs) => {
                for (c, chunk) in theirs.iter().enumerate() {
                    let Some(chunk) = chunk else { continue };
                    let mine = match &self.0 {
                        Repr::Chunked(mine) => mine.get(c).and_then(Option::as_ref),
                        Repr::Small(_) => None,
                    };
                    if mine.is_some_and(|m| Rc::ptr_eq(m, chunk)) {
                        continue;
                    }
                    for (k, x) in chunk.iter().enumerate() {
                        if let Some(x) = x {
                            changed |= merge_one(self, Local((c * CHUNK + k) as u32), x);
                        }
                    }
                }
            }
        }
        changed
    }

    /// Keeps the entries for which `keep` holds.
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&Local, &V) -> bool) {
        match &mut self.0 {
            Repr::Small(v) => v.retain(|(l, x)| keep(l, x)),
            Repr::Chunked(chunks) => {
                for (c, slot) in chunks.iter_mut().enumerate() {
                    let Some(chunk) = slot else { continue };
                    let dropped: Vec<usize> = (0..CHUNK)
                        .filter(|k| chunk[*k].as_ref().is_some_and(|x| !keep(&Local((c * CHUNK + k) as u32), x)))
                        .collect();
                    if !dropped.is_empty() {
                        let chunk = Rc::make_mut(chunk);
                        dropped.into_iter().for_each(|k| chunk[k] = None);
                    }
                }
            }
        }
    }
}

impl<V> LocalMap<V> {
    pub(crate) fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }

    /// The locals with a value and their values, by increasing local.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (Local, &V)> + '_ {
        match &self.0 {
            Repr::Small(v) => Iter::Small(v.iter()),
            Repr::Chunked(chunks) => Iter::chunked(chunks),
        }
    }

    /// The values, by increasing local.
    pub(crate) fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.iter().map(|(_, x)| x)
    }

    /// The locals with a value, in increasing order.
    pub(crate) fn keys(&self) -> impl Iterator<Item = Local> + '_ {
        self.iter().map(|(l, _)| l)
    }
}

/// The chunks of maps visited before ([`LocalMap::for_each_unseen`]), each kept alive by a clone of its pointer.
///
/// The values of a chunk are only written through [`Rc::make_mut`], which copies a chunk that another pointer
/// shares. The clone kept here is such a pointer, so the chunk at an address seen before is never written again
/// (nor freed, so the address is not reused): it still holds the entries it held when it was visited.
pub(crate) struct SeenChunks<V>(FxHashMap<*const Chunk<V>, Rc<Chunk<V>>>);

impl<V> Default for SeenChunks<V> {
    fn default() -> SeenChunks<V> {
        SeenChunks(FxHashMap::default())
    }
}

impl<V> LocalMap<V> {
    /// Calls `f` with the entries of the map, by increasing local, except those of the chunks visited before through
    /// `seen` (which hold the same entries as then, see [`SeenChunks`]); the chunks visited now join `seen`. For a
    /// computation that only accumulates the entries (a union), the result is the same as with every entry: the
    /// skipped entries were all given to `f` before. The forward analyses share most chunks between the states of
    /// the blocks of a body, so most of them are skipped.
    pub(crate) fn for_each_unseen(&self, seen: &mut SeenChunks<V>, mut f: impl FnMut(Local, &V)) {
        match &self.0 {
            Repr::Small(v) => v.iter().for_each(|(l, x)| f(*l, x)),
            Repr::Chunked(chunks) => {
                for (c, chunk) in chunks.iter().enumerate() {
                    let Some(chunk) = chunk else { continue };
                    if seen.0.insert(Rc::as_ptr(chunk), Rc::clone(chunk)).is_some() {
                        continue;
                    }
                    for (k, x) in chunk.iter().enumerate() {
                        if let Some(x) = x {
                            f(Local((c * CHUNK + k) as u32), x);
                        }
                    }
                }
            }
        }
    }
}

/// Values computed from the entries of chunks of maps ([`LocalMap::for_each_summary`]), each kept with a clone of the
/// chunk's pointer: as with [`SeenChunks`], the chunk at an address seen before still holds the entries it held then.
pub(crate) struct ChunkSummaries<V, T>(FxHashMap<*const Chunk<V>, (Rc<Chunk<V>>, T)>);

impl<V, T> Default for ChunkSummaries<V, T> {
    fn default() -> ChunkSummaries<V, T> {
        ChunkSummaries(FxHashMap::default())
    }
}

impl<V> LocalMap<V> {
    /// Calls `f` with a summary of every part of the map, computed by `summarize` from the entries of the part: of
    /// each chunk, computed at the first visit and kept in `summaries` for the later ones (the chunk holds the same
    /// entries then, see [`ChunkSummaries`]); of a map that keeps its entries in the sorted vector, of all of them,
    /// computed anew. For a computation that only accumulates summaries (a union), the result is the same as from
    /// the entries one by one; the states of the blocks of a body share most chunks, so most summaries are reused.
    pub(crate) fn for_each_summary<T>(
        &self,
        summaries: &mut ChunkSummaries<V, T>,
        summarize: impl Fn(&mut dyn Iterator<Item = (Local, &V)>) -> T,
        mut f: impl FnMut(&T),
    ) {
        match &self.0 {
            Repr::Small(v) => f(&summarize(&mut v.iter().map(|(l, x)| (*l, x)))),
            Repr::Chunked(chunks) => {
                for (c, chunk) in chunks.iter().enumerate() {
                    let Some(chunk) = chunk else { continue };
                    let (_, summary) = summaries.0.entry(Rc::as_ptr(chunk)).or_insert_with(|| {
                        let mut entries = chunk.iter().enumerate();
                        let mut entries =
                            entries.by_ref().filter_map(|(k, x)| Some((Local((c * CHUNK + k) as u32), x.as_ref()?)));
                        (Rc::clone(chunk), summarize(&mut entries))
                    });
                    f(summary);
                }
            }
        }
    }
}

/// The slot of `l` among the chunks (made writable, copied if shared).
fn chunk_slot<V: Clone>(chunks: &mut Vec<Option<Rc<Chunk<V>>>>, l: Local) -> &mut Option<V> {
    let (c, k) = position(l);
    if chunks.len() <= c {
        chunks.resize(c + 1, None);
    }
    let chunk = chunks[c].get_or_insert_with(|| Rc::new(std::array::from_fn(|_| None)));
    &mut Rc::make_mut(chunk)[k]
}

/// The iterator of the entries of a map ([`LocalMap::iter`]). The chunks are walked by hand: maps with thousands
/// of entries are iterated at every point of some analyses, and nested iterator adapters cost several times more
/// instructions per entry.
enum Iter<'m, V> {
    Small(std::slice::Iter<'m, (Local, V)>),
    Chunked {
        /// the chunks after the current one
        rest: &'m [Option<Rc<Chunk<V>>>],
        /// the slots of the current chunk not looked at yet
        slots: std::slice::Iter<'m, Option<V>>,
        /// the local of the next slot in `slots`
        next: usize,
    },
}

impl<'m, V> Iter<'m, V> {
    fn chunked(chunks: &'m [Option<Rc<Chunk<V>>>]) -> Iter<'m, V> {
        Iter::Chunked { rest: chunks, slots: [].iter(), next: 0 }
    }
}

impl<'m, V> Iterator for Iter<'m, V> {
    type Item = (Local, &'m V);

    fn next(&mut self) -> Option<(Local, &'m V)> {
        match self {
            Iter::Small(v) => v.next().map(|(l, x)| (*l, x)),
            Iter::Chunked { rest, slots, next } => loop {
                for x in slots.by_ref() {
                    *next += 1;
                    if let Some(x) = x {
                        return Some((Local((*next - 1) as u32), x));
                    }
                }
                // the current chunk is done (so `next` is the first local of the next chunk)
                let (chunk, after) = rest.split_first()?;
                *rest = after;
                match chunk {
                    Some(chunk) => *slots = chunk.iter(),
                    None => *next += CHUNK,
                }
            },
        }
    }

    fn fold<B, F: FnMut(B, (Local, &'m V)) -> B>(self, init: B, mut f: F) -> B {
        match self {
            Iter::Small(v) => v.fold(init, |acc, (l, x)| f(acc, (*l, x))),
            Iter::Chunked { rest, slots, next } => {
                let mut acc = init;
                for (k, x) in slots.enumerate() {
                    if let Some(x) = x {
                        acc = f(acc, (Local((next + k) as u32), x));
                    }
                }
                // (the first local of the chunks in `rest`: `slots` is a suffix of the chunk before them)
                let start = next.next_multiple_of(CHUNK);
                for (c, chunk) in rest.iter().enumerate() {
                    for (k, x) in chunk.iter().flat_map(|chunk| chunk.iter().enumerate()) {
                        if let Some(x) = x {
                            acc = f(acc, (Local((start + c * CHUNK + k) as u32), x));
                        }
                    }
                }
                acc
            }
        }
    }
}

/// Equal if they hold the same entries (however they are stored).
impl<V: PartialEq> PartialEq for LocalMap<V> {
    fn eq(&self, other: &LocalMap<V>) -> bool {
        if let (Repr::Chunked(a), Repr::Chunked(b)) = (&self.0, &other.0)
            && a.len() == b.len()
            && a.iter().zip(b).all(|(x, y)| match (x, y) {
                (Some(x), Some(y)) => Rc::ptr_eq(x, y),
                (x, y) => x.is_none() && y.is_none(),
            })
        {
            return true;
        }
        self.iter().eq(other.iter())
    }
}

impl<V: Clone> FromIterator<(Local, V)> for LocalMap<V> {
    fn from_iter<I: IntoIterator<Item = (Local, V)>>(iter: I) -> LocalMap<V> {
        let mut map = LocalMap::default();
        for (l, x) in iter {
            map.insert(l, x);
        }
        map
    }
}

/// A set of locals, as a bit set: a copy is one allocation of a word per 64 locals (the sets of locals of a body
/// are copied often and change little at a time). Iteration visits the locals in increasing order.
#[derive(Clone, Default)]
pub(crate) struct LocalSet(Vec<u64>);

impl LocalSet {
    pub(crate) fn contains(&self, l: &Local) -> bool {
        let (w, b) = bit(*l);
        self.0.get(w).is_some_and(|word| word & b != 0)
    }

    /// Adds `l`; returns whether it was not in the set.
    pub(crate) fn insert(&mut self, l: Local) -> bool {
        let (w, b) = bit(l);
        if self.0.len() <= w {
            self.0.resize(w + 1, 0);
        }
        let added = self.0[w] & b == 0;
        self.0[w] |= b;
        added
    }

    /// Removes `l`; returns whether it was in the set.
    pub(crate) fn remove(&mut self, l: &Local) -> bool {
        let (w, b) = bit(*l);
        let Some(word) = self.0.get_mut(w) else { return false };
        let removed = *word & b != 0;
        *word &= !b;
        removed
    }

    /// Keeps only the locals that are in `other` too; returns whether the set changed.
    pub(crate) fn intersect_with(&mut self, other: &LocalSet) -> bool {
        let mut changed = false;
        for (w, word) in self.0.iter_mut().enumerate() {
            let kept = *word & other.0.get(w).copied().unwrap_or(0);
            changed |= kept != *word;
            *word = kept;
        }
        changed
    }

    /// The locals of the set, in increasing order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = Local> + '_ {
        self.0.iter().enumerate().flat_map(|(w, word)| {
            (0..64).filter(move |b| word & (1 << b) != 0).map(move |b| Local((w * 64 + b) as u32))
        })
    }
}

/// The word of a [`LocalSet`] that holds `l`, and its bit there.
fn bit(l: Local) -> (usize, u64) {
    let i = l.0 as usize;
    (i / 64, 1 << (i % 64))
}

/// Equal if they hold the same locals (however many words they have).
impl PartialEq for LocalSet {
    fn eq(&self, other: &LocalSet) -> bool {
        let (short, long) = if self.0.len() <= other.0.len() { (self, other) } else { (other, self) };
        long.0.iter().enumerate().all(|(w, word)| short.0.get(w).copied().unwrap_or(0) == *word)
    }
}

impl Eq for LocalSet {}

impl std::fmt::Debug for LocalSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl FromIterator<Local> for LocalSet {
    fn from_iter<I: IntoIterator<Item = Local>>(iter: I) -> LocalSet {
        let mut set = LocalSet::default();
        set.extend(iter);
        set
    }
}

impl Extend<Local> for LocalSet {
    fn extend<I: IntoIterator<Item = Local>>(&mut self, iter: I) {
        for l in iter {
            self.insert(l);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{LocalMap, LocalSet, SMALL};
    use crate::datastructures::ir::mir::Local;

    /// A map past the size of the sorted vector: the value `i` for the local `2 * i`.
    fn chunked() -> LocalMap<u32> {
        (0..=SMALL as u32).map(|i| (Local(2 * i), i)).collect()
    }

    #[test]
    fn clones_share_chunks_until_written() {
        let mut a = chunked();
        let b = a.clone();
        a.insert(Local(1), 100);
        assert_eq!(a.remove(&Local(2)), Some(1));
        assert_eq!(b, chunked());
        assert_eq!(a.get(&Local(1)), Some(&100));
        assert_eq!((a.get(&Local(2)), b.get(&Local(2))), (None, Some(&1)));
        assert_eq!(a.iter().count(), b.iter().count());
    }

    #[test]
    fn iteration_by_steps_and_by_folding_agree() {
        // entries in scattered chunks, with whole chunks empty in between
        let entries: Vec<(Local, u32)> = (0..2 * SMALL as u32).map(|i| (Local(i * 7 + i % 3), i)).collect();
        let a: LocalMap<u32> = entries.iter().copied().collect();
        let stepped: Vec<(Local, u32)> = a.iter().map(|(l, x)| (l, *x)).collect();
        assert_eq!(stepped, entries);
        for taken in [0, 1, 5, SMALL] {
            let mut it = a.iter();
            let mut out: Vec<(Local, u32)> = it.by_ref().take(taken).map(|(l, x)| (l, *x)).collect();
            it.for_each(|(l, x)| out.push((l, *x)));
            assert_eq!(out, entries, "after {taken} steps");
        }
    }

    #[test]
    fn summaries_of_chunks_are_reused_while_the_chunk_is_shared() {
        let mut a = chunked();
        let mut summaries = super::ChunkSummaries::default();
        let sum = |m: &LocalMap<u32>, summaries: &mut super::ChunkSummaries<u32, u32>| {
            let mut total = 0;
            m.for_each_summary(summaries, |entries| entries.map(|(_, x)| *x).sum(), |s| total += s);
            total
        };
        let all: u32 = (0..=SMALL as u32).sum();
        assert_eq!(sum(&a, &mut summaries), all);
        let chunks = summaries.0.len();
        a.insert(Local(1), 100);
        assert_eq!(sum(&a, &mut summaries), all + 100);
        // the written chunk was copied and summarized anew; the others were reused
        assert_eq!(summaries.0.len(), chunks + 1);
        let small: LocalMap<u32> = [(Local(3), 7)].into_iter().collect();
        assert_eq!(sum(&small, &mut summaries), 7);
    }

    #[test]
    fn many_entries_switch_to_chunks() {
        let entries: Vec<(Local, u32)> = (0..3 * SMALL as u32).rev().map(|i| (Local(i * 3), i)).collect();
        let a: LocalMap<u32> = entries.iter().copied().collect();
        let mut sorted = entries;
        sorted.sort_by_key(|(l, _)| *l);
        assert_eq!(a.iter().map(|(l, x)| (l, *x)).collect::<Vec<_>>(), sorted);
        assert_eq!(a.get(&Local(3)), Some(&1));
        assert_eq!(a.get(&Local(4)), None);
    }

    #[test]
    fn entries_are_created_empty_on_request() {
        let mut a: LocalMap<BTreeSet<u32>> = LocalMap::default();
        for i in 0..=SMALL as u32 {
            a.entry_or_default(Local(i)).insert(i);
        }
        a.entry_or_default(Local(0)).insert(7);
        assert!(a.entry_or_default(Local(500)).is_empty());
        assert_eq!(a.get(&Local(0)), Some(&BTreeSet::from([0, 7])));
        assert_eq!(a.iter().count(), SMALL + 2);
    }

    #[test]
    fn merging_unions_the_entries_and_tells_whether_any_changed() {
        let union = |a: &mut BTreeSet<u32>, b: &BTreeSet<u32>| {
            let before = a.len();
            a.extend(b.iter().copied());
            a.len() != before
        };
        let base: LocalMap<BTreeSet<u32>> = (0..=SMALL as u32).map(|i| (Local(i), BTreeSet::from([i]))).collect();
        let mut a = base.clone();
        let mut b = base.clone();
        assert!(!a.merge_from(&b, union), "equal maps (sharing every chunk) change nothing");
        b.entry_or_default(Local(3)).insert(100);
        b.insert(Local(900), BTreeSet::from([9]));
        assert!(a.merge_from(&b, union));
        assert_eq!(a.get(&Local(3)), Some(&BTreeSet::from([3, 100])));
        assert_eq!(a.get(&Local(900)), Some(&BTreeSet::from([9])));
        assert!(!a.merge_from(&b, union), "merging again changes nothing");
        let mut small: LocalMap<BTreeSet<u32>> = [(Local(1), BTreeSet::from([5]))].into_iter().collect();
        assert!(small.merge_from(&base, union));
        assert_eq!(small.get(&Local(1)), Some(&BTreeSet::from([1, 5])));
        assert_eq!(small.iter().count(), SMALL + 1);
    }

    #[test]
    fn equality_ignores_how_entries_are_stored() {
        let mut a = chunked();
        a.retain(|l, _| l.0 == 4);
        let b: LocalMap<u32> = [(Local(4), 2)].into_iter().collect();
        assert_eq!(a, b);
        a.remove(&Local(4));
        assert!(a.is_empty());
        assert_eq!(a, LocalMap::default());
    }

    #[test]
    fn sets_iterate_in_order_and_compare_by_their_locals() {
        let mut a: LocalSet = [Local(130), Local(2), Local(64)].into_iter().collect();
        assert_eq!(a.iter().collect::<Vec<_>>(), [Local(2), Local(64), Local(130)]);
        assert!(!a.insert(Local(2)) && a.insert(Local(3)));
        assert!(a.remove(&Local(130)) && !a.remove(&Local(130)) && !a.remove(&Local(1000)));
        assert!(a.contains(&Local(64)) && !a.contains(&Local(130)) && !a.contains(&Local(5000)));
        let b: LocalSet = [Local(3), Local(64), Local(2)].into_iter().collect();
        assert_eq!(a, b);
        assert_eq!(format!("{b:?}"), "{Local(2), Local(3), Local(64)}");
    }

    #[test]
    fn intersections_keep_the_common_locals_of_sets_of_any_length() {
        let mut a: LocalSet = [Local(1), Local(70), Local(200)].into_iter().collect();
        let b: LocalSet = [Local(1), Local(70)].into_iter().collect();
        assert!(a.intersect_with(&b));
        assert_eq!(a, b);
        assert!(!a.intersect_with(&b));
        let mut c: LocalSet = [Local(1)].into_iter().collect();
        assert!(!c.intersect_with(&a));
        assert!(a.intersect_with(&c));
        assert_eq!(a.iter().collect::<Vec<_>>(), [Local(1)]);
    }
}
