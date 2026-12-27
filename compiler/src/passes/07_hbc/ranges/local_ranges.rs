//! Intervals of locals in a map that is cheap to clone.
//!
//! The overflow analysis clones its state for every block and every branch edge, and a function with many calls
//! tracks a local per call: with a hash map, every clone copied all intervals, which is quadratic in the size of the
//! function. [`LocalRanges`] keeps a few intervals in a sorted vector (one allocation, copied whole by a clone: most
//! bodies track only a handful of locals) and more of them in chunks of consecutive locals that clones share until
//! one of them writes into a chunk (copy on write), so a clone copies one pointer per chunk and a write copies one
//! chunk.

use std::rc::Rc;

use super::interval::Interval;
use crate::datastructures::ir::mir::Local;

/// The most intervals kept in the sorted vector; a map with more switches to chunks for good.
const SMALL: usize = 32;

/// The number of consecutive locals in a chunk.
const CHUNK: usize = 16;

type Chunk = [Option<Interval>; CHUNK];

/// A map from locals to intervals. Iteration visits the locals in increasing order.
#[derive(Debug, Clone)]
pub(super) struct LocalRanges(Repr);

#[derive(Debug, Clone)]
enum Repr {
    /// the intervals sorted by local
    Small(Vec<(Local, Interval)>),
    /// chunk `i` holds the intervals of the locals `i * CHUNK ..`; `None` where no local of the chunk has one
    Chunked(Vec<Option<Rc<Chunk>>>),
}

impl Default for LocalRanges {
    fn default() -> LocalRanges {
        LocalRanges(Repr::Small(Vec::new()))
    }
}

/// The chunk and the slot in it of the local `l`.
fn position(l: Local) -> (usize, usize) {
    let i = l.0 as usize;
    (i / CHUNK, i % CHUNK)
}

impl LocalRanges {
    pub(super) fn get(&self, l: &Local) -> Option<&Interval> {
        match &self.0 {
            Repr::Small(v) => v.binary_search_by_key(l, |(x, _)| *x).ok().map(|i| &v[i].1),
            Repr::Chunked(chunks) => {
                let (c, k) = position(*l);
                chunks.get(c)?.as_ref()?[k].as_ref()
            }
        }
    }

    pub(super) fn insert(&mut self, l: Local, range: Interval) {
        match &mut self.0 {
            Repr::Small(v) => {
                match v.binary_search_by_key(&l, |(x, _)| *x) {
                    Ok(i) => v[i].1 = range,
                    Err(i) => v.insert(i, (l, range)),
                }
                if v.len() > SMALL {
                    let entries = std::mem::take(v);
                    self.0 = Repr::Chunked(Vec::new());
                    entries.into_iter().for_each(|(l, r)| self.insert(l, r));
                }
            }
            Repr::Chunked(chunks) => {
                let (c, k) = position(l);
                if chunks.len() <= c {
                    chunks.resize(c + 1, None);
                }
                let chunk = chunks[c].get_or_insert_with(|| Rc::new([None; CHUNK]));
                Rc::make_mut(chunk)[k] = Some(range);
            }
        }
    }

    pub(super) fn remove(&mut self, l: &Local) {
        match &mut self.0 {
            Repr::Small(v) => {
                if let Ok(i) = v.binary_search_by_key(l, |(x, _)| *x) {
                    v.remove(i);
                }
            }
            Repr::Chunked(chunks) => {
                let (c, k) = position(*l);
                let Some(Some(chunk)) = chunks.get_mut(c) else { return };
                if chunk[k].is_some() {
                    Rc::make_mut(chunk)[k] = None;
                }
            }
        }
    }

    /// Keeps the intervals for which `keep` holds.
    pub(super) fn retain(&mut self, mut keep: impl FnMut(&Local, &Interval) -> bool) {
        match &mut self.0 {
            Repr::Small(v) => v.retain(|(l, r)| keep(l, r)),
            Repr::Chunked(chunks) => {
                for (c, slot) in chunks.iter_mut().enumerate() {
                    let Some(chunk) = slot else { continue };
                    let dropped: Vec<usize> = (0..CHUNK)
                        .filter(|k| chunk[*k].is_some_and(|r| !keep(&Local((c * CHUNK + k) as u32), &r)))
                        .collect();
                    if !dropped.is_empty() {
                        let chunk = Rc::make_mut(chunk);
                        dropped.into_iter().for_each(|k| chunk[k] = None);
                    }
                }
            }
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }

    /// The locals with an interval and their intervals, by increasing local.
    pub(super) fn iter(&self) -> impl Iterator<Item = (Local, Interval)> + '_ {
        match &self.0 {
            Repr::Small(v) => Either::Small(v.iter().copied()),
            Repr::Chunked(chunks) => Either::Chunked(chunks.iter().enumerate().flat_map(|(c, slot)| {
                slot.iter().flat_map(move |chunk| {
                    chunk.iter().enumerate().filter_map(move |(k, r)| Some((Local((c * CHUNK + k) as u32), (*r)?)))
                })
            })),
        }
    }
}

/// The iterator of one of the two representations.
enum Either<S, C> {
    Small(S),
    Chunked(C),
}

impl<S: Iterator<Item = (Local, Interval)>, C: Iterator<Item = (Local, Interval)>> Iterator for Either<S, C> {
    type Item = (Local, Interval);

    fn next(&mut self) -> Option<(Local, Interval)> {
        match self {
            Either::Small(s) => s.next(),
            Either::Chunked(c) => c.next(),
        }
    }
}

/// Equal if they hold the same intervals (however they are stored).
impl PartialEq for LocalRanges {
    fn eq(&self, other: &LocalRanges) -> bool {
        self.iter().eq(other.iter())
    }
}

impl FromIterator<(Local, Interval)> for LocalRanges {
    fn from_iter<I: IntoIterator<Item = (Local, Interval)>>(iter: I) -> LocalRanges {
        let mut ranges = LocalRanges::default();
        for (l, r) in iter {
            ranges.insert(l, r);
        }
        ranges
    }
}

#[cfg(test)]
mod tests {
    use super::{LocalRanges, SMALL};
    use crate::datastructures::ir::mir::Local;
    use crate::passes::hbc::ranges::interval::Interval;

    /// A map past the size of the sorted vector: the intervals `i` of the locals `2 * i`.
    fn chunked() -> LocalRanges {
        (0..=SMALL as u32).map(|i| (Local(2 * i), Interval::point(i.into()))).collect()
    }

    #[test]
    fn clones_share_chunks_until_written() {
        let mut a = chunked();
        let b = a.clone();
        a.insert(Local(1), Interval::point(-1));
        a.remove(&Local(2));
        assert_eq!(b, chunked());
        assert_eq!(a.get(&Local(1)), Some(&Interval::point(-1)));
        assert_eq!((a.get(&Local(2)), b.get(&Local(2))), (None, Some(&Interval::point(1))));
        assert_eq!(a.iter().count(), b.iter().count());
    }

    #[test]
    fn many_intervals_switch_to_chunks() {
        let entries: Vec<(Local, Interval)> =
            (0..3 * SMALL as u32).rev().map(|i| (Local(i * 3), Interval::point(i.into()))).collect();
        let a: LocalRanges = entries.iter().copied().collect();
        let mut sorted = entries;
        sorted.sort_by_key(|(l, _)| *l);
        assert_eq!(a.iter().collect::<Vec<_>>(), sorted);
        assert_eq!(a.get(&Local(3)), Some(&Interval::point(1)));
        assert_eq!(a.get(&Local(4)), None);
    }

    #[test]
    fn equality_ignores_how_intervals_are_stored() {
        let mut a = chunked();
        a.retain(|l, _| l.0 == 4);
        let b: LocalRanges = [(Local(4), Interval::point(2))].into_iter().collect();
        assert_eq!(a, b);
        a.remove(&Local(4));
        assert!(a.is_empty());
        assert_eq!(a, LocalRanges::default());
    }
}
