//! The storage roots and their metadata (the interpreter's form of `oofrt_table.h`): which storage is a root of its
//! own — a heap object or element storage whose type has metadata, a local stored as a root, a rooted global — and,
//! per root, its link count and view state.
//!
//! A root is identified by its *key*, the address of its first byte (as in the C runtime). Heap and global roots are
//! whole allocations; the roots of locals lie in the stack allocations of the tasks, in their frames.

use std::collections::BTreeMap;

use super::memory::Addr;
use crate::utils::fx_hash::FxHashMap;

/// What hybrid borrow checking records per root.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct RootMeta {
    /// the number of counted links into the root
    pub(crate) count: i64,
    /// whether the count was ever below zero: a link was released that was not counted, and the count is wrong from
    /// then on, whatever its value (only an audited run asks, `eval/audit.rs`)
    pub(crate) fell_below_zero: bool,
    /// the view state, in the encoding of the C runtime (`oofrt.h`: lock views in the low half, the views of
    /// threads and the lock of shared-mutable storage in the high half)
    pub(crate) views: i64,
}

/// The links to each value of a block of `sal.heap` (`oofrt_table.h`, "Blocks of values").
#[derive(Debug)]
struct ValueLinks {
    /// the size of a value
    size: u64,
    /// by the position of a value in the block, the counted links to it, where there are or were any
    links: BTreeMap<u64, i64>,
}

/// The registered roots.
#[derive(Debug, Default)]
pub(crate) struct Roots {
    /// the roots that are whole allocations (heap objects, element storage, globals), by allocation id
    allocs: FxHashMap<u32, RootMeta>,
    /// the roots of locals: start address (in a stack allocation), mapped to the end address and the metadata
    stack: BTreeMap<u64, (u64, RootMeta)>,
    /// the blocks that count the links to each value, by allocation id
    values: FxHashMap<u32, ValueLinks>,
    /// the marks of the heap roots a destruction walk has frozen (`oofrt_table.h`, "Frozen storage"), by key
    frozen: BTreeMap<u64, String>,
    /// the values frozen while a destruction walks them in place, innermost last: start, size and mark
    spans: Vec<(u64, u64, String)>,
}

impl Roots {
    /// Registers the allocation starting at `start` as a root with no links and the view state `views`.
    pub(crate) fn enter_alloc(&mut self, start: Addr, views: i64) {
        self.allocs.insert(start.alloc(), RootMeta { views, ..RootMeta::default() });
    }

    /// The block starting at `start` (a registered root) has several values of `size` bytes, whose links are counted
    /// for each value.
    pub(crate) fn count_by_value(&mut self, start: Addr, size: u64) {
        self.values.insert(start.alloc(), ValueLinks { size, links: BTreeMap::new() });
    }

    /// Adds `delta` to the links to the value at `addr`, if its block counts them.
    pub(crate) fn count_value_link(&mut self, addr: Addr, delta: i64) {
        if let Some(values) = self.values.get_mut(&addr.alloc()) {
            *values.links.entry(addr.offset() / values.size).or_default() += delta;
        }
    }

    /// Whether counted links lead to the `size` bytes at `addr` (at least 1), which are values in raw memory: into the
    /// root there, unless its links are counted by value (`oofrt_check_values_unlinked`).
    pub(crate) fn values_linked(&self, addr: Addr, size: u64) -> bool {
        let linked = self.root_at(addr).and_then(|key| self.get(key)).is_some_and(|meta| meta.count != 0);
        linked && self.values.get(&addr.alloc()).is_none_or(|values| {
            let range = addr.offset() / values.size..=(addr.offset() + size - 1) / values.size;
            values.links.range(range).any(|(_, count)| *count != 0)
        })
    }

    /// Ends the root of the allocation starting at `start` (if it is one).
    pub(crate) fn leave_alloc(&mut self, start: Addr) {
        self.allocs.remove(&start.alloc());
        self.values.remove(&start.alloc());
        self.frozen.remove(&Addr::new(start.alloc(), 0).0);
    }

    /// Registers (again) the `size` bytes of a stack at `at` as the root of a local, with no links and the view
    /// state `views`.
    pub(crate) fn enter_local(&mut self, at: Addr, size: u64, views: i64) {
        self.stack.insert(at.0, (at.0 + size.max(1), RootMeta { views, ..RootMeta::default() }));
    }

    /// Ends the roots of the locals at or above `base` in its stack (a frame that returns).
    pub(crate) fn leave_frames_from(&mut self, base: Addr) {
        let end = Addr::new(base.alloc() + 1, 0).0;
        // the common case: no root lies in the frames left (most frames have none)
        if self.stack.range(base.0..end).next().is_none() {
            return;
        }
        let mut above = self.stack.split_off(&base.0);
        let mut other_stacks = above.split_off(&Addr::new(base.alloc() + 1, 0).0);
        self.stack.append(&mut other_stacks);
    }

    /// The key of the root containing `addr`, if any.
    pub(crate) fn root_at(&self, addr: Addr) -> Option<Addr> {
        if addr.is_null() {
            return None;
        }
        if self.allocs.contains_key(&addr.alloc()) {
            return Some(Addr::new(addr.alloc(), 0));
        }
        let (start, (end, _)) = self.stack.range(..=addr.0).next_back()?;
        (addr.0 < *end).then_some(Addr(*start))
    }

    /// The mark of the heap root with the key `key` if a destruction walk has frozen it.
    pub(crate) fn frozen(&self, key: Addr) -> Option<&str> {
        self.frozen.get(&key.0).map(String::as_str)
    }

    /// Freezes the heap root with the key `key` with the mark `mark` (`oofrt_freeze_at`).
    pub(crate) fn freeze(&mut self, key: Addr, mark: String) {
        self.frozen.insert(key.0, mark);
    }

    /// The mark of the `size` bytes at `addr` (at least 1) if a destruction walk has frozen any of them: their heap
    /// root, or a span (`oofrt_frozen_range`).
    pub(crate) fn frozen_at(&self, addr: Addr, size: u64) -> Option<&str> {
        let root = self.root_at(addr).and_then(|key| self.frozen(key));
        let mut spans = self.spans.iter().rev();
        let overlaps = |(lo, len, _): &&(u64, u64, String)| *lo < addr.0 + size && addr.0 < lo + len;
        root.or_else(|| spans.find(overlaps).map(|(_, _, m)| m.as_str()))
    }

    /// Freezes the `size` bytes at `at` with the mark `mark` until [`Self::thaw_span`] (`oofrt_freeze_span`).
    pub(crate) fn freeze_span(&mut self, at: Addr, size: u64, mark: String) {
        self.spans.push((at.0, size, mark));
    }

    /// Ends the innermost frozen span (`oofrt_thaw_span`).
    pub(crate) fn thaw_span(&mut self) {
        self.spans.pop();
    }

    /// The metadata of the root with the key `key`, if it is registered.
    pub(crate) fn get(&self, key: Addr) -> Option<&RootMeta> {
        self.allocs.get(&key.alloc()).or_else(|| self.stack.get(&key.0).map(|(_, m)| m))
    }

    /// The metadata of the root with the key `key`.
    pub(crate) fn meta(&mut self, key: Addr) -> &mut RootMeta {
        match self.allocs.get_mut(&key.alloc()) {
            Some(meta) => meta,
            None => self.stack.get_mut(&key.0).map(|(_, m)| m).expect("the key of a registered root"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::memory::Memory;

    fn stack(offset: u64) -> Addr {
        Addr::new(Memory::STACK, offset)
    }

    #[test]
    fn the_root_of_an_address_is_the_local_or_allocation_containing_it() {
        let mut r = Roots::default();
        r.enter_local(stack(16), 8, 0);
        r.enter_local(stack(32), 16, 0);
        r.enter_local(Addr::new(Memory::STACK + 1, 0), 8, 0);
        assert_eq!(r.root_at(stack(20)), Some(stack(16)));
        assert_eq!(r.root_at(stack(24)), None);
        assert_eq!(r.root_at(stack(47)), Some(stack(32)));
        r.enter_alloc(Addr::new(5, 0), 0);
        assert_eq!(r.root_at(Addr::new(5, 9)), Some(Addr::new(5, 0)));
        assert_eq!(r.root_at(Addr::new(6, 0)), None);
        r.meta(Addr::new(5, 0)).count += 1;
        assert_eq!(r.meta(Addr::new(5, 0)).count, 1);
        r.leave_frames_from(stack(32));
        assert_eq!(r.root_at(stack(40)), None);
        // the roots of other stacks stay
        assert!(r.root_at(Addr::new(Memory::STACK + 1, 4)).is_some());
        r.leave_alloc(Addr::new(5, 0));
        assert_eq!(r.root_at(Addr::new(5, 0)), None);
    }
}
