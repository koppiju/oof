//! Maps from the locals of a body to values, cheap to clone.
//!
//! Forward analyses clone their state for every block and every branch edge. A state that maps many locals (one
//! per call, one per started task) copied all entries with every clone: quadratic in the size of the function.
//! [`LocalMap`] keeps a few entries in a sorted vector (one allocation, copied whole by a clone: most bodies map
//! only a handful of locals) and more of them in chunks of consecutive locals that clones share until one of them
//! writes into a chunk (copy on write), so a clone copies one pointer per chunk and a write copies one chunk.

use std::rc::Rc;

use crate::datastructures::ir::mir::Local;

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
            Repr::Small(v) => Either::Small(v.iter().map(|(l, x)| (*l, x))),
            Repr::Chunked(chunks) => Either::Chunked(chunks.iter().enumerate().flat_map(|(c, slot)| {
                slot.iter().flat_map(move |chunk| {
                    chunk.iter().enumerate().filter_map(move |(k, x)| Some((Local((c * CHUNK + k) as u32), x.as_ref()?)))
                })
            })),
        }
    }

    /// The values, by increasing local.
    pub(crate) fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.iter().map(|(_, x)| x)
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

/// The iterator of one of the two representations.
enum Either<S, C> {
    Small(S),
    Chunked(C),
}

impl<T, S: Iterator<Item = T>, C: Iterator<Item = T>> Iterator for Either<S, C> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        match self {
            Either::Small(s) => s.next(),
            Either::Chunked(c) => c.next(),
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{LocalMap, SMALL};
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
    fn equality_ignores_how_entries_are_stored() {
        let mut a = chunked();
        a.retain(|l, _| l.0 == 4);
        let b: LocalMap<u32> = [(Local(4), 2)].into_iter().collect();
        assert_eq!(a, b);
        a.remove(&Local(4));
        assert!(a.is_empty());
        assert_eq!(a, LocalMap::default());
    }
}
