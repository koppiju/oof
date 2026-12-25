//! The length bound: a sequence whose elements occupy memory has at most [`MAX_LEN`] elements, so arithmetic on
//! lengths and on values below them has room left in a 64-bit unsigned integer.
//!
//! *Why.* The elements of a sequence lie in one object: a growable array's buffer, a fixed array, or (for a slice) a
//! part of one of them (oof has no way to build a slice from a raw pointer and a length). A growable array starts
//! empty and grows only in `oofrt_buffer_reserve_one`, which refuses a capacity above `PTRDIFF_MAX / size` elements
//! (an out-of-memory panic), so `len <= cap <= PTRDIFF_MAX` and neither the doubling nor `cap * size` wraps; the
//! texts formatting writes into are limited to `PTRDIFF_MAX` bytes the same way. A fixed array has a constant
//! length, and a program with an array type above 2^60 - 1 bytes is rejected (`llvm::type_sizes`; the analyses
//! here run before that check, but nothing they prove about such a program is used). The bound is used only for
//! elements that occupy at least one byte ([`occupies_memory`]).
//! (Mechanized in `LengthBound.lean`: `length_bound`, `growth_does_not_wrap`, `slice_bound`,
//! `sum_beside_length_fits`, `sum_of_lengths_fits`.)
//!
//! *Unsafe code.* Safe code builds sequences only through the runtime, but unsafe code can write a slice or growable
//! array handle into memory (through a raw pointer, or into memory C code owns) and reach it by a link. The bound
//! then relies on the obligation that such a handle describes existing memory: at most `isize::MAX` elements taking at
//! most `isize::MAX` bytes (obligation 10 of the reference's chapter on unsafe code, like Rust's
//! `slice::from_raw_parts`). A handle that breaks it is undefined behavior; no mode checks it, and a removed check
//! of `s.len + 1` may then wrap.
//!
//! Consequences used by the overflow analyses (64-bit unsigned results only):
//! - a length lies in `0..=MAX_LEN` (the range analysis, [`super::ranges`]);
//! - `x + y` cannot overflow where `x` and `y` are each at most a bounded length or a constant up to
//!   `2^64 - 1 - MAX_LEN` (the order facts of the bounds analysis, [`super::bounds`]).

use super::types::TypeRel;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};

/// The largest length of a sequence whose elements occupy memory: `isize::MAX`.
pub(crate) const MAX_LEN: u128 = i64::MAX as u128;

/// The largest constant that may be added to a value of at most [`MAX_LEN`] in a 64-bit unsigned integer.
pub(crate) const ROOM_ABOVE_LEN: u128 = u64::MAX as u128 - MAX_LEN;

/// Whether the length of a sequence of type `seq` (an array, growable array or slice, also behind links and owners)
/// is bounded by [`MAX_LEN`]: its elements occupy memory.
pub(crate) fn bounded_length(rel: &TypeRel, seq: TyId) -> bool {
    match rel.kind(seq) {
        TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { elem, .. } => occupies_memory(rel, *elem),
        TyKind::Link { target, .. } | TyKind::Owner { target, .. } => bounded_length(rel, *target),
        _ => false,
    }
}

/// Whether every value of the type occupies at least one byte: scalars, pointers (links, owners, raw pointers,
/// growable arrays and slices are represented by pointers) and structs with fields (no field is of a type without
/// memory, `u0` or one equivalent to it).
fn occupies_memory(rel: &TypeRel, ty: TyId) -> bool {
    match rel.kind(ty) {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Float(_)
        | TyKind::Link { .. }
        | TyKind::Owner { .. }
        | TyKind::Raw { .. }
        | TyKind::Buffer(_)
        | TyKind::Slice { .. } => true,
        TyKind::Struct { def, .. } => rel.tcx.typed.structs.get(def).is_some_and(|s| !s.fields.is_empty()),
        _ => false,
    }
}

/// Whether `int` is a 64-bit unsigned type, whose range holds a length and [`ROOM_ABOVE_LEN`] more.
pub(crate) fn has_room_above_lengths(int: IntTy) -> bool {
    !int.is_signed() && int.bits() == 64
}
