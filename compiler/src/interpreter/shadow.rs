//! The shadow of the link counts, for their audit (`eval/audit.rs`): which memory slots hold a live counted link
//! at this moment, and into which root each points.
//!
//! The link counts of the roots (`roots.rs`) change only where the program runs a retain or a release, so a retain
//! the compiler forgot leaves a count too low, and nothing in the counts shows it. The shadow is kept from what
//! happens to the *bytes* instead, without looking at retains at all:
//!
//! - a value stored with its type records the slots of the links it contains ([`LinkShadow::record`], called by the
//!   machine, which knows types and roots);
//! - writing over a slot, freeing its allocation or leaving its frame forgets it, and bytes that are copied take
//!   their slots along ([`Memory`](super::memory::Memory) does this in its own operations, so no write is missed);
//! - moving a value out of a place and releasing a link forget the slots, although the bytes stay (the machine
//!   again).
//!
//! **Invariant:** every slot of [`LinkShadow`] starts at the address of a link or slice value that was stored with
//! its type, has not been overwritten, moved out, released or freed since, and pointed into its root when it was
//! stored. The number kept per root is the number of slots recorded for the root's present registration.
//!
//! A root's key can be registered again (a local's storage in the next call, or in the next turn of a loop). The
//! slots still recorded for the earlier registration are stale then: they are told apart by the registration number
//! and count for nothing.

use std::collections::BTreeMap;

use super::memory::Addr;

/// What a slot's link points into: the root's key and the registration of the root it was recorded for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Target {
    root: Addr,
    registration: u32,
}

/// The registration of a root and the number of slots recorded for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Linked {
    registration: u32,
    slots: u32,
}

/// The slots that hold a live counted link, by address, and the number of them per root, by key. (Ordered maps:
/// the keys of heap roots differ only in their upper half, which the hash of the compiler's hash maps ignores.)
#[derive(Debug, Default)]
pub(crate) struct LinkShadow {
    slots: BTreeMap<u64, Target>,
    roots: BTreeMap<u64, Linked>,
    registrations: u32,
}

impl LinkShadow {
    /// The root with the key `root` is registered (again): no slot points into it yet.
    pub(crate) fn root_registered(&mut self, root: Addr) {
        self.registrations += 1;
        self.roots.insert(root.0, Linked { registration: self.registrations, slots: 0 });
    }

    /// The slot at `slot` now holds a link into the registered root `root` (whatever it held before).
    pub(crate) fn record(&mut self, slot: Addr, root: Addr) {
        self.forget(slot, 1);
        if let Some(linked) = self.roots.get_mut(&root.0) {
            linked.slots += 1;
            self.slots.insert(slot.0, Target { root, registration: linked.registration });
        }
    }

    /// The slots starting in the `len` bytes at `addr` hold no live link any more.
    #[inline]
    pub(crate) fn forget(&mut self, addr: Addr, len: u64) {
        if self.slots.is_empty() {
            return;
        }
        let end = addr.0.saturating_add(len);
        while let Some((&slot, &target)) = self.slots.range(addr.0..end).next() {
            self.slots.remove(&slot);
            self.unlink(target);
        }
    }

    /// The allocation `id` is freed: its slots are gone, and so is the root it was.
    pub(crate) fn forget_alloc(&mut self, id: u32) {
        self.forget(Addr::new(id, 0), 1 << 32);
        self.roots.remove(&Addr::new(id, 0).0);
    }

    /// The `len` bytes at `src` were copied to `dst` (the ranges may overlap): the slots go with them. The bytes
    /// left behind count as moved out, as if the copy were a move: after shifting elements up or down, or relocating
    /// them, exactly the slots of the destination hold the links.
    pub(crate) fn relocate(&mut self, dst: Addr, src: Addr, len: u64) {
        if self.slots.is_empty() || dst == src {
            return;
        }
        let end = src.0.saturating_add(len);
        let moved: Vec<(u64, Target)> = self.slots.range(src.0..end).map(|(slot, target)| (*slot, *target)).collect();
        for (slot, _) in &moved {
            self.slots.remove(slot);
        }
        // the links of the destination are overwritten; those that moved keep counting
        self.forget(dst, len);
        for (slot, target) in moved {
            self.slots.insert(dst.0.wrapping_add(slot - src.0), target);
        }
    }

    /// The number of slots that hold a link into the root `root`.
    pub(crate) fn linked(&self, root: Addr) -> i64 {
        self.roots.get(&root.0).map_or(0, |l| i64::from(l.slots))
    }

    /// The keys of the roots that a slot holds a link into, in ascending order.
    pub(crate) fn linked_roots(&self) -> Vec<Addr> {
        self.roots.iter().filter(|(_, l)| l.slots > 0).map(|(root, _)| Addr(*root)).collect()
    }

    /// The addresses of the slots that hold a link into the root `root`, in ascending order (for a report).
    pub(crate) fn slots_into(&self, root: Addr) -> Vec<Addr> {
        let Some(linked) = self.roots.get(&root.0) else { return Vec::new() };
        let target = Target { root, registration: linked.registration };
        self.slots.iter().filter(|(_, t)| **t == target).map(|(slot, _)| Addr(*slot)).collect()
    }

    /// A slot with the target `target` is gone: its root has one link less, unless the slot was stale.
    fn unlink(&mut self, target: Target) {
        if let Some(linked) = self.roots.get_mut(&target.root.0)
            && linked.registration == target.registration
        {
            linked.slots -= 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(alloc: u32, offset: u64) -> Addr {
        Addr::new(alloc, offset)
    }

    /// A shadow with the roots of the allocations 7 and 8 registered.
    fn shadow() -> (LinkShadow, Addr, Addr) {
        let mut s = LinkShadow::default();
        let (a, b) = (at(7, 0), at(8, 0));
        s.root_registered(a);
        s.root_registered(b);
        (s, a, b)
    }

    #[test]
    fn recorded_slots_count_for_their_root_until_they_are_forgotten() {
        let (mut s, a, b) = shadow();
        s.record(at(1, 16), a);
        s.record(at(1, 24), a);
        s.record(at(1, 32), b);
        assert_eq!((s.linked(a), s.linked(b)), (2, 1));
        assert_eq!(s.slots_into(a), vec![at(1, 16), at(1, 24)]);
        assert_eq!(s.linked_roots(), vec![a, b]);
        // a write of 8 bytes at offset 20 starts in no slot; one over the offsets 24..40 covers two
        s.forget(at(1, 20), 4);
        assert_eq!(s.linked(a), 2);
        s.forget(at(1, 24), 16);
        assert_eq!((s.linked(a), s.linked(b)), (1, 0));
        assert_eq!(s.linked_roots(), vec![a]);
    }

    #[test]
    fn a_slot_recorded_again_points_into_the_new_root_only() {
        let (mut s, a, b) = shadow();
        s.record(at(1, 16), a);
        s.record(at(1, 16), b);
        assert_eq!((s.linked(a), s.linked(b)), (0, 1));
    }

    #[test]
    fn links_into_unregistered_storage_are_not_recorded() {
        let (mut s, a, _) = shadow();
        s.record(at(1, 16), at(9, 0));
        assert_eq!(s.linked(at(9, 0)), 0);
        s.forget(at(1, 0), 64);
        assert_eq!(s.linked(a), 0);
    }

    #[test]
    fn a_root_registered_again_starts_without_links_and_stale_slots_do_not_count() {
        let (mut s, a, _) = shadow();
        s.record(at(1, 16), a);
        s.root_registered(a);
        assert_eq!(s.linked(a), 0);
        assert!(s.slots_into(a).is_empty());
        s.record(at(1, 24), a);
        // forgetting the stale slot leaves the number of the new registration alone
        s.forget(at(1, 16), 8);
        assert_eq!(s.linked(a), 1);
    }

    #[test]
    fn freeing_an_allocation_forgets_its_slots_and_its_root() {
        let (mut s, a, b) = shadow();
        s.record(at(7, 8), b);
        s.record(at(1, 16), a);
        s.forget_alloc(7);
        assert_eq!((s.linked(a), s.linked(b)), (0, 0));
        // the slot into the freed root is stale: forgetting it changes nothing
        s.forget(at(1, 16), 8);
        assert_eq!(s.linked(a), 0);
    }

    #[test]
    fn copied_bytes_take_their_slots_along() {
        let (mut s, a, b) = shadow();
        // elements of 8 bytes at the offsets 0, 8, 16 of allocation 3; the one at 8 links into `a`, the one at 16 into `b`
        s.record(at(3, 8), a);
        s.record(at(3, 16), b);
        // shifting the last two elements down by one: the last position is left without a link
        s.relocate(at(3, 0), at(3, 8), 16);
        assert_eq!(s.slots_into(a), vec![at(3, 0)]);
        assert_eq!(s.slots_into(b), vec![at(3, 8)]);
        // relocating all of them into another allocation
        s.relocate(at(4, 0), at(3, 0), 24);
        assert_eq!(s.slots_into(a), vec![at(4, 0)]);
        assert_eq!((s.linked(a), s.linked(b)), (1, 1));
        // copying over a slot forgets the link that was there
        s.record(at(5, 0), a);
        s.relocate(at(5, 0), at(4, 8), 8);
        assert_eq!((s.linked(a), s.slots_into(b)), (1, vec![at(5, 0)]));
    }
}
