//! The storage roots and their metadata (the interpreter's form of `oofrt_table.h`): which storage is a root of its
//! own — a heap object or element storage whose type has metadata, a local stored as a root, a rooted global — and,
//! per root, its link count and view state.
//!
//! A root is identified by its *key*, the address of its first byte (as in the C runtime). Heap and global roots are
//! whole allocations; the roots of locals lie in the stack allocation, at the offsets of their frames.

use std::collections::BTreeMap;

use super::memory::{Addr, Memory};
use crate::utils::fx_hash::FxHashMap;

/// What hybrid borrow checking records per root.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct RootMeta {
    /// the number of counted links into the root
    pub(crate) count: i64,
    /// the view state, in the encoding of the C runtime (`oofrt.h`: lock views in the low half, the views of
    /// threads and the lock of shared-mutable storage in the high half)
    pub(crate) views: i64,
}

/// The registered roots.
#[derive(Debug, Default)]
pub(crate) struct Roots {
    /// the roots that are whole allocations (heap objects, element storage, globals), by allocation id
    allocs: FxHashMap<u32, RootMeta>,
    /// the roots of locals: start offset in the stack allocation, mapped to the end offset and the metadata
    stack: BTreeMap<u64, (u64, RootMeta)>,
}

impl Roots {
    /// Registers the allocation starting at `start` as a root with no links and the view state `views`.
    pub(crate) fn enter_alloc(&mut self, start: Addr, views: i64) {
        self.allocs.insert(start.alloc(), RootMeta { count: 0, views });
    }

    /// Ends the root of the allocation starting at `start` (if it is one).
    pub(crate) fn leave_alloc(&mut self, start: Addr) {
        self.allocs.remove(&start.alloc());
    }

    /// Registers (again) the `size` bytes of the stack at `offset` as the root of a local, with no links and the
    /// view state `views`.
    pub(crate) fn enter_local(&mut self, offset: u64, size: u64, views: i64) {
        self.stack.insert(offset, (offset + size.max(1), RootMeta { count: 0, views }));
    }

    /// Ends the roots of the locals at or above the stack offset `base` (a frame that returns).
    pub(crate) fn leave_frames_from(&mut self, base: u64) {
        let _ = self.stack.split_off(&base);
    }

    /// The key of the root containing `addr`, if any.
    pub(crate) fn root_at(&self, addr: Addr) -> Option<Addr> {
        if addr.is_null() {
            return None;
        }
        if addr.alloc() == Memory::STACK {
            let (start, (end, _)) = self.stack.range(..=addr.offset()).next_back()?;
            return (addr.offset() < *end).then(|| Addr::new(Memory::STACK, *start));
        }
        self.allocs.contains_key(&addr.alloc()).then(|| Addr::new(addr.alloc(), 0))
    }

    /// The metadata of the root with the key `key`.
    pub(crate) fn meta(&mut self, key: Addr) -> &mut RootMeta {
        let meta = match key.alloc() {
            Memory::STACK => self.stack.get_mut(&key.offset()).map(|(_, m)| m),
            id => self.allocs.get_mut(&id),
        };
        meta.expect("the key of a registered root")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_root_of_an_address_is_the_local_or_allocation_containing_it() {
        let mut r = Roots::default();
        r.enter_local(16, 8, 0);
        r.enter_local(32, 16, 0);
        assert_eq!(r.root_at(Addr::new(Memory::STACK, 20)), Some(Addr::new(Memory::STACK, 16)));
        assert_eq!(r.root_at(Addr::new(Memory::STACK, 24)), None);
        assert_eq!(r.root_at(Addr::new(Memory::STACK, 47)), Some(Addr::new(Memory::STACK, 32)));
        r.enter_alloc(Addr::new(5, 0), 0);
        assert_eq!(r.root_at(Addr::new(5, 9)), Some(Addr::new(5, 0)));
        assert_eq!(r.root_at(Addr::new(6, 0)), None);
        r.meta(Addr::new(5, 0)).count += 1;
        assert_eq!(r.meta(Addr::new(5, 0)).count, 1);
        r.leave_frames_from(32);
        assert_eq!(r.root_at(Addr::new(Memory::STACK, 40)), None);
        r.leave_alloc(Addr::new(5, 0));
        assert_eq!(r.root_at(Addr::new(5, 0)), None);
    }
}
