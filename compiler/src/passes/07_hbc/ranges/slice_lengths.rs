//! The lengths of slices: a stable local that holds a slice (`[]T`, `[]mut T`) has an interval too, that of its length.
//!
//! The length is part of the slice, so it changes only where another slice is assigned to the local, and a test of the
//! length holds until then: after `if xs.len > 1000 { return 0 }` the loop `for x in xs` has at most 1000 rounds,
//! although it reads the length again in each of them. For that, a local that got the length (`n = len(xs)`) is ordered
//! like a copy of it, and a comparison that narrows its interval narrows that of the slice as well
//! ([`Ranges::narrow_lengths`]). A slice is never an operand of arithmetic, so its interval is read here only.

use super::interval::Interval;
use super::refined::Intervals;
use super::{Ranges, State, Val};
use crate::datastructures::ir::mir::{Local, Operand, Place, Rvalue};
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::passes::hbc::length_bound::{MAX_LEN, bounded_length};

impl Ranges<'_> {
    /// The interval of the length of the sequence at `p`, if more is known than that it is a `usize`.
    pub(super) fn length(&self, s: &State, p: &Place) -> Option<Interval> {
        let ty = self.rel.place_ty(&self.body.locals, p)?;
        if let TyKind::Array { len, .. } = self.rel.kind(ty) {
            return Some(Interval::point(len.value().into()));
        }
        let of_local = self.slice_local(p).map(|l| self.local(s, l, IntTy::Usize));
        let hi = [
            self.view_lengths.of_place(p).map(i128::from),
            bounded_length(self.rel, ty).then_some(MAX_LEN as i128),
            of_local.map(|r| r.hi),
        ];
        Interval::new(of_local.map_or(0, |r| r.lo), hi.into_iter().flatten().min()?)
    }

    /// The interval of the length of the slice that `rv` is.
    pub(super) fn length_of_slice(&self, s: &State, rv: &Rvalue) -> Option<Interval> {
        match rv {
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => self.length(s, p),
            // `lo <= hi <= len` holds: it is checked, or was proven
            Rvalue::SliceOf { place, lo, hi, .. } => {
                let sequence = self.rel.sliced_sequence(&self.body.locals, place);
                let len = self.length(s, &sequence).unwrap_or(Interval::of(IntTy::Usize));
                let ((_, lo), hi) = (self.operand(s, lo)?, hi.as_ref().map(|hi| self.operand(s, hi)));
                let end = hi.map_or(Some(len), |hi| Some(Interval { hi: hi?.1.hi.min(len.hi), ..hi?.1 }))?;
                Interval::new((end.lo - lo.hi).max(0), end.hi - lo.lo)
            }
            _ => None,
        }
    }

    /// The local with the interval of a length that the place is.
    pub(super) fn slice_local(&self, p: &Place) -> Option<Local> {
        p.whole_local().filter(|l| self.slices[l.0 as usize])
    }

    /// Narrows the intervals of the lengths that the local `v` is a copy of to that of `v`, which a comparison has just
    /// narrowed; `false` if no value remains.
    pub(super) fn narrow_lengths(&self, s: &State, ranges: &mut impl Intervals, v: Val) -> bool {
        let Val::Local(l) = v else { return true };
        let range = self.interval(ranges, v);
        let copied = |x: &Local| self.slices[x.0 as usize] && s.orders.contains(&(*x, l));
        s.orders.above(l).filter(copied).all(|x| self.restrict(ranges, Val::Local(x), range.lo, range.hi))
    }
}
