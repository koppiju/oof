//! Sums beside lengths: `x + y` of 64-bit unsigned values cannot overflow where each operand is at most the length
//! of a sequence whose elements occupy memory, or a constant no larger than the room above such a length
//! ([`super::super::length_bound`]): the sum is at most `MAX_LEN + ROOM_ABOVE_LEN = u64::MAX`, or for two lengths
//! `2 * MAX_LEN < u64::MAX`. With the order facts this proves the offsets of positions in a text (`colon + 1` for a
//! `colon < t.len`), the steps of indices (`i += 2` after `i + 1 < t.len`) and the sums of lengths
//! (`a.len + b.len`).

use super::super::length_bound::{ROOM_ABOVE_LEN, bounded_length, has_room_above_lengths};
use super::order::Order;
use super::{Bounds, Val};
use crate::datastructures::ir::mir::Place;
use crate::datastructures::types::ty::{TyId, TyKind};

/// How large an operand of a sum may be, by the facts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Size {
    /// at most a bounded length
    Length,
    /// a constant of at most [`ROOM_ABOVE_LEN`]
    Small,
}

impl Bounds<'_> {
    /// Whether `x + y` of the type `ty` cannot overflow by the length bound: `ty` is a 64-bit unsigned integer and the
    /// operands are two values at most bounded lengths, or one such value and a constant of at most
    /// [`ROOM_ABOVE_LEN`].
    pub(super) fn sum_beside_lengths(&self, order: &Order, ty: TyId, x: &Val, y: &Val) -> bool {
        let TyKind::Int(int) = self.rel.kind(ty) else { return false };
        if !has_room_above_lengths(*int) {
            return false;
        }
        let (Some(a), Some(b)) = (self.size(order, x), self.size(order, y)) else { return false };
        // (two constants may add up to `2 * ROOM_ABOVE_LEN`, which does not fit)
        a == Size::Length || b == Size::Length
    }

    /// The size class of an operand: a constant up to [`ROOM_ABOVE_LEN`], or a value at most the length of a
    /// sequence whose length is bounded.
    fn size(&self, order: &Order, v: &Val) -> Option<Size> {
        if let Some(c) = order.constant_of(v) {
            return (c <= ROOM_ABOVE_LEN).then_some(Size::Small);
        }
        let bounded = |seq: &Place| {
            self.rel.place_ty(&self.body.locals, seq).is_some_and(|t| bounded_length(self.rel, t))
        };
        order.lengths_at_least(v).into_iter().any(bounded).then_some(Size::Length)
    }
}
