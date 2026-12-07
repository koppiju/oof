//! Sizes of types that do not depend on the code generator's representation choices.
//!
//! The C backend decides the layout of aggregates, links, slices, optionals and owners (e.g. whether a link carries
//! its root, D121), so `sizeof` of those types is only known once the C type is emitted: the code generator writes
//! `sizeof(<C type>)` for them. The sizes here are the ones that are the same for every representation choice on
//! all supported (64-bit) targets, so passes before the code generator may fold them (constant expressions, MIR).

use super::ty::{FloatTy, TyId, TyKind, Types};

impl Types {
    /// The size in bytes of a value of `ty` if it does not depend on the code generator's layout: scalars, raw and
    /// function pointers, and non-empty arrays of such types. `None` for every other type (including zero-length
    /// arrays and arrays of empty types, which the backend gives a one-byte placeholder member).
    pub fn fixed_size(&self, ty: TyId) -> Option<u64> {
        Some(match self.kind(ty) {
            TyKind::Unit | TyKind::Never => 0,
            TyKind::Bool | TyKind::Char => 1,
            TyKind::Int(it) => u64::from(it.bits() / 8),
            TyKind::Float(FloatTy::F32) => 4,
            TyKind::Float(FloatTy::F64) => 8,
            TyKind::EnumSet(_) => 4,
            TyKind::Raw { .. } | TyKind::Fn(_) => 8,
            TyKind::Sync { inner, .. } => self.fixed_size(*inner)?,
            TyKind::Array { elem, len } => match self.fixed_size(*elem)? {
                0 => return None,
                _ if *len == 0 => return None,
                size => size.checked_mul(*len)?,
            },
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalars_raw_pointers_and_arrays_have_fixed_sizes() {
        let (mut t, c) = Types::new();
        assert_eq!(t.fixed_size(c.unit), Some(0));
        assert_eq!(t.fixed_size(c.bool), Some(1));
        assert_eq!(t.fixed_size(c.u16), Some(2));
        assert_eq!(t.fixed_size(c.isize), Some(8));
        assert_eq!(t.fixed_size(c.f32), Some(4));
        let raw = t.intern(TyKind::Raw { mutable: false, own: true, target: c.str });
        assert_eq!(t.fixed_size(raw), Some(8));
        let arr = t.intern(TyKind::Array { elem: c.u32, len: 3 });
        assert_eq!(t.fixed_size(arr), Some(12));
        let sync = t.intern(TyKind::Sync { writable: true, inner: c.i64 });
        assert_eq!(t.fixed_size(sync), Some(8));
    }

    #[test]
    fn layout_dependent_types_have_no_fixed_size() {
        let (mut t, c) = Types::new();
        let link = t.intern(TyKind::Link { mutable: false, target: c.u8 });
        let empty = t.intern(TyKind::Array { elem: c.u8, len: 0 });
        let units = t.intern(TyKind::Array { elem: c.unit, len: 4 });
        let links = t.intern(TyKind::Array { elem: link, len: 2 });
        for ty in [c.str, link, empty, units, links, t.intern(TyKind::Optional(c.u8))] {
            assert_eq!(t.fixed_size(ty), None);
        }
    }
}
