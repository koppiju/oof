//! Intervals of locals in a map that is cheap to clone.
//!
//! The overflow analysis clones its state for every block and every branch edge, and a function with many calls
//! tracks a local per call: with a hash map, every clone copied all intervals, which is quadratic in the size of the
//! function. [`LocalRanges`] stores the intervals in chunks of consecutive locals that clones share until one of
//! them writes into a chunk (copy on write), so a clone copies one pointer per chunk and a write copies one chunk.

use std::rc::Rc;

use super::interval::Interval;
use crate::datastructures::ir::mir::Local;

/// The number of consecutive locals in a chunk.
const CHUNK: usize = 16;

type Chunk = [Option<Interval>; CHUNK];

/// A map from locals to intervals. Iteration visits the locals in increasing order.
#[derive(Debug, Clone, Default)]
pub(super) struct LocalRanges {
    /// chunk `i` holds the intervals of the locals `i * CHUNK ..`; `None` where no local of the chunk has one
    chunks: Vec<Option<Rc<Chunk>>>,
}

impl LocalRanges {
    fn position(l: Local) -> (usize, usize) {
        let i = l.0 as usize;
        (i / CHUNK, i % CHUNK)
    }

    pub(super) fn get(&self, l: &Local) -> Option<&Interval> {
        let (c, k) = Self::position(*l);
        self.chunks.get(c)?.as_ref()?[k].as_ref()
    }

    pub(super) fn insert(&mut self, l: Local, range: Interval) {
        let (c, k) = Self::position(l);
        if self.chunks.len() <= c {
            self.chunks.resize(c + 1, None);
        }
        let chunk = self.chunks[c].get_or_insert_with(|| Rc::new([None; CHUNK]));
        Rc::make_mut(chunk)[k] = Some(range);
    }

    pub(super) fn remove(&mut self, l: &Local) {
        let (c, k) = Self::position(*l);
        let Some(Some(chunk)) = self.chunks.get_mut(c) else { return };
        if chunk[k].is_some() {
            Rc::make_mut(chunk)[k] = None;
        }
    }

    /// Keeps the intervals for which `keep` holds.
    pub(super) fn retain(&mut self, mut keep: impl FnMut(&Local, &Interval) -> bool) {
        for (c, slot) in self.chunks.iter_mut().enumerate() {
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

    pub(super) fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }

    /// The locals with an interval and their intervals, by increasing local.
    pub(super) fn iter(&self) -> impl Iterator<Item = (Local, Interval)> + '_ {
        self.chunks.iter().enumerate().flat_map(|(c, slot)| {
            slot.iter().flat_map(move |chunk| {
                chunk.iter().enumerate().filter_map(move |(k, r)| Some((Local((c * CHUNK + k) as u32), (*r)?)))
            })
        })
    }
}

/// Equal if they hold the same intervals (however the chunks are laid out).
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
    use super::{CHUNK, LocalRanges};
    use crate::datastructures::ir::mir::Local;
    use crate::passes::hbc::ranges::interval::Interval;

    #[test]
    fn clones_share_chunks_until_written() {
        let entries = [(Local(1), Interval::point(1)), (Local(40), Interval::point(40))];
        let mut a: LocalRanges = entries.into_iter().collect();
        let b = a.clone();
        a.insert(Local(2), Interval::point(2));
        a.remove(&Local(40));
        assert_eq!(b.iter().collect::<Vec<_>>(), entries);
        assert_eq!(a.iter().collect::<Vec<_>>(), [(Local(1), Interval::point(1)), (Local(2), Interval::point(2))]);
        assert_eq!(a.get(&Local(40)), None);
        assert_eq!(b.get(&Local(40)), Some(&Interval::point(40)));
    }

    #[test]
    fn equality_ignores_empty_chunks() {
        let mut a = LocalRanges::default();
        a.insert(Local(3 * CHUNK as u32), Interval::point(0));
        a.remove(&Local(3 * CHUNK as u32));
        assert!(a.is_empty());
        assert_eq!(a, LocalRanges::default());
        a.insert(Local(5), Interval::point(5));
        a.retain(|l, _| l.0 != 5);
        assert_eq!(a, LocalRanges::default());
    }
}
