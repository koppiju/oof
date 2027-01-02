//! Whether the values of a struct or enum are copied or moved (`docs/language-reference/src/ownership/copy-move.md`).
//!
//! The type checker decides it once for each declaration (`type_checker::copying`): by its attribute (`@copy`,
//! `@affine`, `@linear`), otherwise by its members and its destructor. All later passes ask
//! [`Typed::is_copy`](super::sigs::Typed::is_copy), which reads the answer, so an inferred copy type is treated exactly
//! like one that is declared `@copy`.

use super::ty::TyId;

/// Whether the values of a struct or enum are copied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Copying {
    /// Copied if all these types are copy types: type parameters of the declaration (`struct Box[T](T v)` is a copy type for
    /// each `T` that is one), or, in an instance, the arguments for them. Empty: always.
    Where(Vec<TyId>),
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
    /// Copied, whatever the type arguments are.
    pub const ALWAYS: Copying = Copying::Where(Vec::new());
}
