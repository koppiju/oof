//! Whether the values of a struct or enum are copied or moved (`docs/language-reference/src/ownership/copy-move.md`).
//!
//! The type checker decides it once for each declaration (`type_checker::copying`): by its attribute (`@copy`,
//! `@affine`, `@linear`), otherwise by its members and its destructor. All later passes ask
//! [`Typed::is_copy`](super::sigs::Typed::is_copy), which reads the answer, so an inferred copy type is treated exactly
//! like one that is declared `@copy`.
//!
//! Two forms are asked for: whether a type is a copy type, and whether it is *copied silently*, i.e. it also neither gives
//! write access nor stores a raw pointer ([`Handles`]). An inferred copy type needs the second form, for its members and
//! for its type arguments.

use super::ty::{TyId, TyKind, Types};

/// Whether the values of a struct or enum are copied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Copying {
    /// Declared `@copy`: always copied. Handles in its own fields were allowed there, but not the ones that a type argument
    /// brings into it (`Pair[#mut u8]`), so it passes on the handles of these types: the type parameters whose values it
    /// stores, or, in an instance, the arguments for them.
    Declared(Vec<TyId>),
    /// Copied if all these types are copied silently: type parameters of the declaration (`struct Box[T](T v)` is a copy type
    /// for each such `T`), or, in an instance, the arguments for them. Empty: always.
    Where(Vec<TyId>),
    /// Copied if all these types, its parts, are copy types: a struct or enum that the compiler made for a tuple or an error
    /// union, which is copied like the type it stands for.
    Parts(Vec<TyId>),
    /// always moved
    Never(WhyMoved),
}

/// Why the values of a struct or enum are moved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WhyMoved {
    /// declared `@affine`
    Affine,
    /// declared `@linear`
    Linear,
    Destructor,
    /// these members (fields, or the payloads of all variants, by their index) are not copied silently
    Members(Vec<usize>),
}

impl Copying {
    /// An inferred copy type, whatever the type arguments are.
    pub const ALWAYS: Copying = Copying::Where(Vec::new());

    /// The types whose handles a copied value may hold because of its type arguments, or as its parts.
    pub fn stored(&self) -> &[TyId] {
        match self {
            Copying::Declared(types) | Copying::Where(types) | Copying::Parts(types) => types,
            Copying::Never(_) => &[],
        }
    }
}

/// Whether copies of a copy type are handles that reach the same memory for writing or freeing: two of them are easily made by
/// accident, and code that wraps one often relies on being its only user (it frees a `#T`, or writes through a `&mut T`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Handles {
    /// a link or slice with write access, or any raw pointer
    Itself,
    /// if one of these parts is one
    Parts(Vec<TyId>),
}

impl Handles {
    /// Looks at the outermost level of `ty` only, and not into structs and enums: [`Copying::stored`] has their parts.
    pub fn of(types: &Types, ty: TyId) -> Handles {
        match types.kind(ty) {
            // writes to `sync` storage happen in `lock` blocks only
            TyKind::Link { mutable: true, target } if !matches!(types.kind(*target), TyKind::Sync { .. }) => Handles::Itself,
            TyKind::Slice { mutable: true, .. } | TyKind::Raw { .. } => Handles::Itself,
            TyKind::Array { elem: t, .. } | TyKind::Optional(t) => Handles::Parts(vec![*t]),
            TyKind::Result { ok, err } => Handles::Parts(vec![*ok, *err]),
            TyKind::Tuple(elems) => Handles::Parts(elems.to_vec()),
            TyKind::EnumSet(set) => Handles::Parts(set.values.clone()),
            _ => Handles::Parts(Vec::new()),
        }
    }
}
