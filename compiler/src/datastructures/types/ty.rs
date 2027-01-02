//! Semantic types and the type interner.

use std::ops::Deref;
use std::sync::Arc;

use super::def::DefId;
use crate::datastructures::capabilities::Caps;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use super::conditions::{ArithOp, CondExpr, ParamNames};
use super::consts::{ArrayLen, ConstVal};

/// An interned type: an index into [`Types`]; equal types have equal ids.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TyId(pub u32);

/// The integer types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
}

impl IntTy {
    /// Whether the type is signed.
    pub fn is_signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize)
    }

    /// width in bits; pointer-sized integers are 64 bit on all supported targets
    pub fn bits(self) -> u32 {
        match self {
            IntTy::U8 | IntTy::I8 => 8,
            IntTy::U16 | IntTy::I16 => 16,
            IntTy::U32 | IntTy::I32 => 32,
            IntTy::U64 | IntTy::I64 | IntTy::Usize | IntTy::Isize => 64,
        }
    }

    /// The name of the type in source code.
    pub fn name(self) -> &'static str {
        match self {
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::Usize => "usize",
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::Isize => "isize",
        }
    }

    /// smallest and largest value as i128
    pub fn range(self) -> (i128, i128) {
        let bits = self.bits();
        if self.is_signed() {
            (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
        } else {
            (0, (1i128 << bits) - 1)
        }
    }
}

/// The floating-point types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FloatTy {
    F32,
    F64,
}

impl FloatTy {
    /// The value of the type that the literal `v` has: `v` rounded to the nearest one (`0.1` as an `f32` is
    /// 0.100000001490116..). Whatever reasons about a constant of a program must use this value, not the digits that
    /// are written: `0.0999999999999` and `0.1` are the same `f32`.
    pub fn round(self, v: f64) -> f64 {
        match self {
            FloatTy::F32 => f64::from(v as f32),
            FloatTy::F64 => v,
        }
    }
}

/// An inference variable of the type checker (an integer or float literal whose type is not decided yet).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InferVar(pub u32);

/// The names of the primitive types (`docs/language-reference/src/types/primitive.md`), including `never`, the type
/// of expressions and functions that do not return. They are ordinary identifiers to the lexer.
pub const PRIMITIVE_TYPE_NAMES: [&str; 16] =
    ["u0", "u1", "char", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "f32", "f64", "never"];

/// The element types of a tuple type, which it can be used as, and the names of the elements: `(u32, u1)` or
/// `(u32 x, u32 y)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TupleTy {
    elems: Vec<TyId>,
    /// one name for each element, or `None` if the elements have no names
    names: Option<Arc<[String]>>,
}

impl TupleTy {
    pub fn unnamed(elems: Vec<TyId>) -> TupleTy {
        TupleTy { elems, names: None }
    }

    /// The tuple type of the `elems` with the `names`, one for each or none.
    pub fn new(elems: Vec<TyId>, names: Vec<String>) -> TupleTy {
        debug_assert!(names.is_empty() || names.len() == elems.len());
        TupleTy { elems, names: (!names.is_empty()).then(|| names.into()) }
    }

    /// A tuple type with the names of this one and other element types.
    pub fn with_elems(&self, elems: Vec<TyId>) -> TupleTy {
        TupleTy { elems, names: self.names.clone() }
    }

    /// The names of the elements; none for an unnamed tuple type.
    pub fn names(&self) -> &[String] {
        self.names.as_deref().unwrap_or_default()
    }

    /// The name that stands for the element `index` in conditions and messages: its name, or its index.
    pub fn shown_name(&self, index: usize) -> String {
        self.names().get(index).cloned().unwrap_or_else(|| index.to_string())
    }

    /// The index of the element that `name` denotes: `0`, `1`, .. or its name.
    pub fn index_of(&self, name: &str) -> Option<usize> {
        let index = name.parse().ok().filter(|i| *i < self.elems.len());
        index.or_else(|| self.names().iter().position(|n| n == name))
    }

    /// Whether `other` has as many elements, with the same names.
    pub fn same_shape(&self, other: &TupleTy) -> bool {
        self.elems.len() == other.elems.len() && self.names == other.names
    }

    /// Whether a value of this type may become one of the type `other` without `as`, as far as the names decide it:
    /// not if both have names, and different ones.
    pub fn names_fit(&self, other: &TupleTy) -> bool {
        self.names.is_none() || other.names.is_none() || self.names == other.names
    }
}

impl Deref for TupleTy {
    type Target = [TyId];

    fn deref(&self) -> &[TyId] {
        &self.elems
    }
}

impl IntoIterator for TupleTy {
    type Item = TyId;
    type IntoIter = std::vec::IntoIter<TyId>;

    fn into_iter(self) -> Self::IntoIter {
        self.elems.into_iter()
    }
}

impl<'a> IntoIterator for &'a TupleTy {
    type Item = &'a TyId;
    type IntoIter = std::slice::Iter<'a, TyId>;

    fn into_iter(self) -> Self::IntoIter {
        self.elems.iter()
    }
}

/// The kinds of types. Component types are referenced by their interned ids.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TyKind {
    /// `u0`
    Unit,
    Bool,
    Char,
    Int(IntTy),
    Float(FloatTy),
    Struct { def: DefId, args: Vec<TyId> },
    Enum { def: DefId, args: Vec<TyId> },
    /// a type created by `ext` (D150): a nominal type with the representation of another type
    /// ([`super::sigs::ExtSig`]). Only the type checker sees it: monomorphization replaces it by its representation.
    Ext { def: DefId, args: Vec<TyId> },
    /// an *enum set type* (D228): a set of variants of enums, written as an enum,
    /// `A | B` or `A & B` (`docs/language-reference/src/items/enums.md#enum-sets`). A value is one of the
    /// variants, represented by its variant id ([`super::sigs::VariantIds`])
    EnumSet(EnumSetTy),
    /// `Result[T, E]` (D228, the prelude enum `Result(Ok(T), Err(E))` as the compiler knows it): a success value of
    /// type `ok` or an error of type `err`. `T f(..) !E` is the same signature as `Result[T, E] f(..)`; the
    /// function's signature holds `T` and `E` apart (`FnSig::error_ty`). This is the one-word *outcome* of a call:
    /// the calls (HIR) and the results of calls and return places of fallible functions (MIR) have it. A result
    /// stored as a value is the prelude enum (`TyKind::Enum`); `Coercion::StoreResult` converts an outcome into it.
    Result { ok: TyId, err: TyId },
    Array { elem: TyId, len: ArrayLen },
    /// `(A, B, ..)` with at least two elements (D153): a structural product type, laid out like a struct of the
    /// elements. Only the type checker sees it: monomorphization replaces it by a struct of its own
    /// ([`super::sigs::StructSig::is_tuple`]).
    /// The elements may have names, `(A x, B y)`, which are part of the type.
    Tuple(TupleTy),
    Optional(TyId),
    /// `*T` (`mutable: false`, the target is read-only and everything reached through it is frozen) and `*mut T`
    /// (`mutable: true`). The mutability is a property of the type, not of the place holding the owner; it only
    /// matters to the type checker: later passes treat both alike (same representation).
    Owner { mutable: bool, target: TyId },
    /// `[T]`
    Buffer(TyId),
    /// `&T`, `&mut T`
    Link { mutable: bool, target: TyId },
    /// `[]T`, `[]mut T`
    Slice { mutable: bool, elem: TyId },
    /// `#T`, `#mut T`, and the owning raw pointer `#own T` (`own`, always `mutable`; D128): linear, while the
    /// others are copy types
    Raw { mutable: bool, own: bool, target: TyId },
    Fn(FnTy),
    /// `Future[T]`: the result of a `thread::spawn { .. }` block (see `docs/language-reference/src/concurrency.md`); a move type
    Future(TyId),
    /// `sync T` / `mut sync T`: storage holding a `T` that tasks share (D244,
    /// `docs/language-reference/src/concurrency.md#shared-variables`). Only the target of a link or owner has this
    /// type (`&sync T`, `&mut sync T`, `*sync T`, `*mut sync T`): such a place is a storage root of its own that
    /// carries a reader-writer lock and is accessed in `lock` blocks; read locks only, unless it is `writable`. The
    /// capability lives here, not in the link or owner (which is always read-only, so that the analyses never treat
    /// a link to shared storage as an exclusive `&mut`). Laid out like `T`.
    Sync { writable: bool, inner: TyId },
    /// a generic parameter (index into the enclosing item's generics): a type parameter, or a const parameter
    /// (D164, [`super::consts`]) whose argument is a const type
    Param { index: u32, name: String },
    /// the value of a const argument (`3` in `Matrix[f64, 3, 3]`, D164)
    ConstValue(ConstVal),
    /// `lhs op rhs` of const arguments of which one is a parameter (`N + 1`); substitution folds it into a value
    ConstExpr { op: ArithOp, lhs: TyId, rhs: TyId },
    /// type of diverging expressions (`return`, `break`, panics); coerces to every type
    Never,
    /// an untyped integer literal not yet fixed by its context
    IntVar(InferVar),
    /// an untyped float literal not yet fixed by its context
    FloatVar(InferVar),
    /// produced after an error has been reported; compatible with everything
    Error,
}

impl TyKind {
    /// The types this one is made of.
    pub fn components(&self) -> Vec<TyId> {
        match self {
            TyKind::Struct { args, .. } | TyKind::Enum { args, .. } | TyKind::Ext { args, .. } => args.clone(),
            TyKind::EnumSet(set) => set.values.clone(),
            TyKind::Result { ok, err } => vec![*ok, *err],
            TyKind::Tuple(elems) => elems.to_vec(),
            TyKind::Array { elem: t, .. }
            | TyKind::Optional(t)
            | TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Link { target: t, .. }
            | TyKind::Slice { elem: t, .. }
            | TyKind::Raw { target: t, .. }
            | TyKind::Future(t)
            | TyKind::Sync { inner: t, .. } => vec![*t],
            TyKind::Fn(f) => f.params.iter().copied().chain([f.ret]).chain(f.error_ty).collect(),
            TyKind::ConstExpr { lhs, rhs, .. } => vec![*lhs, *rhs],
            TyKind::Unit
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Param { .. }
            | TyKind::ConstValue(_)
            | TyKind::Never
            | TyKind::IntVar(_)
            | TyKind::FloatVar(_)
            | TyKind::Error => Vec::new(),
        }
    }
}

/// A function type: its parameters, result and error type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FnTy {
    pub is_unsafe: bool,
    pub params: Vec<TyId>,
    pub ret: TyId,
    /// the error type of a fallible function (`fn R (A) !E`); `None` for infallible functions
    pub error_ty: Option<TyId>,
    /// the preconditions of the parameters (D86): empty if there are none, else one entry per parameter. Part of the
    /// type: a function without a precondition converts to a type with one, not the reverse (`coerce`)
    pub conds: Vec<Option<CondExpr>>,
    /// the names of the parameters, to show the conditions (not part of the type's identity)
    pub names: ParamNames,
    /// the capabilities every function of the type has (`@nowait fn u0 (u8)`, D170). Part of the type: a function
    /// type converts to one with fewer capabilities, not the reverse (`coerce`)
    pub caps: Caps,
}

impl FnTy {
    /// A function type without conditions.
    pub fn plain(is_unsafe: bool, params: Vec<TyId>, ret: TyId, error_ty: Option<TyId>) -> FnTy {
        FnTy { is_unsafe, params, ret, error_ty, conds: Vec::new(), names: ParamNames::default(), caps: Caps::NONE }
    }

    /// The conjuncts of all preconditions.
    pub fn precondition_conjuncts(&self) -> Vec<&CondExpr> {
        self.conds.iter().flatten().flat_map(CondExpr::conjuncts).collect()
    }
}

/// An enum set type (`docs/language-reference/src/items/enums.md#enum-sets`): the union of its *atoms* (sorted,
/// without duplicates), enums that are not generic. Sets are named as written; two sets with the same variants are
/// different types that convert into each other. The type checker writes a single enum as the enum type itself; only
/// the representation of the error of a failed call uses a set of one enum (MIR, `error_word_ty`).
///
/// A *union enum* (`enum X = A | B`, D234) is the nominal form: the same atoms and the same representation, but a
/// type of its own (`nominal` is its declaration), so it is distinct from the structural set `A | B` and from every
/// other union enum with the same members.
///
/// An *error union* (D249, `docs/language-reference/src/errors.md#error-unions`) also has members that are no enums,
/// its `values` (`![char] | u32 | ParseErr`): a value of such a set is a value of one of its members, held like a
/// set that holds the values of enums with payloads (monomorphization makes it an enum with one variant per member).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EnumSetTy {
    pub atoms: Vec<DefId>,
    /// the declaration of a union enum; `None` for a structural set type
    pub nominal: Option<DefId>,
    /// the members that are no enums (sorted, without duplicates; empty unless the set is an error union)
    pub values: Vec<TyId>,
}

impl EnumSetTy {
    /// The structural set type of the `atoms` (sorted, without duplicates).
    pub fn of(atoms: Vec<DefId>) -> Self {
        EnumSetTy { atoms, nominal: None, values: Vec::new() }
    }

    /// The error union of the enums `atoms` and the other types `values` (each sorted, without duplicates).
    pub fn union(atoms: Vec<DefId>, values: Vec<TyId>) -> Self {
        EnumSetTy { atoms, nominal: None, values }
    }

    /// Whether a value of the set is held as the value of its member, together with which member it is: some atom is
    /// an enum with payloads or a destructor (`needs_value`, `EnumSig::needs_value_in_sets`), or there is a member that is no enum. A value of any other set is its
    /// variant id. The type checker and monomorphization both decide by this.
    pub fn holds_values(&self, needs_value: impl Fn(DefId) -> bool) -> bool {
        !self.values.is_empty() || self.atoms.iter().any(|a| needs_value(*a))
    }
}

/// Interns types so that structurally equal types have equal ids.
#[derive(Debug, Clone, Default)]
pub struct Types {
    kinds: Vec<TyKind>,
    map: FxHashMap<TyKind, TyId>,
}

/// Ids of frequently used types, created when the interner is created.
#[derive(Debug, Clone, Copy)]
pub struct Common {
    pub unit: TyId,
    pub bool: TyId,
    pub char: TyId,
    pub u8: TyId,
    pub u16: TyId,
    pub u32: TyId,
    pub u64: TyId,
    pub usize: TyId,
    pub i8: TyId,
    pub i16: TyId,
    pub i32: TyId,
    pub i64: TyId,
    pub isize: TyId,
    pub f32: TyId,
    pub f64: TyId,
    pub never: TyId,
    pub error: TyId,
    /// `[]char`, the slice a string literal converts to where a slice is expected (and the type of the templates
    /// of formatting calls)
    pub str: TyId,
}

impl Types {
    /// The table of types with the common primitive types interned.
    pub fn new() -> (Types, Common) {
        let mut t = Types::default();
        let char = t.intern(TyKind::Char);
        let common = Common {
            unit: t.intern(TyKind::Unit),
            bool: t.intern(TyKind::Bool),
            char,
            u8: t.intern(TyKind::Int(IntTy::U8)),
            u16: t.intern(TyKind::Int(IntTy::U16)),
            u32: t.intern(TyKind::Int(IntTy::U32)),
            u64: t.intern(TyKind::Int(IntTy::U64)),
            usize: t.intern(TyKind::Int(IntTy::Usize)),
            i8: t.intern(TyKind::Int(IntTy::I8)),
            i16: t.intern(TyKind::Int(IntTy::I16)),
            i32: t.intern(TyKind::Int(IntTy::I32)),
            i64: t.intern(TyKind::Int(IntTy::I64)),
            isize: t.intern(TyKind::Int(IntTy::Isize)),
            f32: t.intern(TyKind::Float(FloatTy::F32)),
            f64: t.intern(TyKind::Float(FloatTy::F64)),
            never: t.intern(TyKind::Never),
            error: t.intern(TyKind::Error),
            str: t.intern(TyKind::Slice { mutable: false, elem: char }),
        };
        (t, common)
    }

    /// The id of the type `kind`, interning it if it is new.
    pub fn intern(&mut self, kind: TyKind) -> TyId {
        if let Some(id) = self.map.get(&kind) {
            return *id;
        }
        let id = TyId(self.kinds.len() as u32);
        self.kinds.push(kind.clone());
        self.map.insert(kind, id);
        id
    }

    /// `&[char; len]`, the type of a string literal of `len` bytes (D136): a link to static storage, which holds a
    /// NUL byte after the `len` bytes for C (not part of the type).
    /// The id of an interned type, without interning it.
    pub fn find(&self, kind: &TyKind) -> Option<TyId> {
        self.map.get(kind).copied()
    }

    /// The storage that code holding a link, slice or raw pointer of the kind `pointer` may write through it: the
    /// target of a `mut` one, and the shared storage behind a `&mut sync T`, which is written in `lock` blocks.
    ///
    /// The type of the latter is a read-only link, as the capability lies in its target ([`TyKind::Sync`]): looking at
    /// `mutable` alone misses it. Whoever asks whether a value can change behind a link asks here; `mutable` alone is
    /// right only for exclusive access (`&mut T`), which no link to shared storage gives.
    pub fn writable_target(&self, pointer: &TyKind) -> Option<TyId> {
        match pointer {
            TyKind::Raw { mutable, target, .. } => mutable.then_some(*target),
            TyKind::Link { mutable, target } | TyKind::Slice { mutable, elem: target } => {
                let locked = matches!(self.kind(*target), TyKind::Sync { writable: true, .. });
                (*mutable || locked).then_some(*target)
            }
            _ => None,
        }
    }

    /// The type of the error word of a failed call whose error type is `error` (D228), if the word carries the error
    /// as its variant id: the set type `error` itself or, for an enum without payloads, the set of that enum (interned
    /// with the variant ids, see `VariantIds`). `None` for the other error types, which the outcome holds as values.
    pub fn error_word(&self, error: TyId) -> Option<TyId> {
        match self.kind(error) {
            TyKind::EnumSet(_) => Some(error),
            TyKind::Enum { def, .. } => self.find(&TyKind::EnumSet(EnumSetTy::of(vec![*def]))),
            _ => None,
        }
    }

    /// The type of the value by which the outcome of a failed call carries an error of the concrete type `error`, next
    /// to its error word; `None` if the word itself is the error ([`Self::error_word`]). The layout of an outcome
    /// follows from this and the type of its success value alone.
    pub fn carried_error(&self, error: TyId) -> Option<TyId> {
        self.error_word(error).is_none().then_some(error)
    }

    /// Whether errors of the concrete types `a` and `b` are the same bits in the outcome of a failed call: both are
    /// variant ids, which are numbered for the whole program, or values of one type. Two types that merely have the
    /// same size are not enough: the tags of two sets with values number different members.
    pub fn same_error_storage(&self, a: TyId, b: TyId) -> bool {
        self.carried_error(a) == self.carried_error(b)
    }

    /// The type of a string literal of `len` characters: a link to an array of `char`.
    pub fn str_literal(&mut self, common: &Common, len: usize) -> TyId {
        let array = self.array(common.char, len as u64);
        self.intern(TyKind::Link { mutable: false, target: array })
    }

    /// The types that are the error type or have it among their components (`[]{error}`), which only code with a
    /// reported error has; the fields of structs and enums are not followed.
    pub fn with_errors(&self) -> FxHashSet<TyId> {
        let mut out: FxHashSet<TyId> = FxHashSet::default();
        // (the components of a type are interned before it)
        for (kind, id) in self.kinds.iter().zip(0..) {
            if *kind == TyKind::Error || kind.components().iter().any(|c| out.contains(c)) {
                out.insert(TyId(id));
            }
        }
        out
    }

    /// Number of interned types; type ids are `0..len()`.
    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    /// The kind of the type `id`.
    pub fn kind(&self, id: TyId) -> &TyKind {
        &self.kinds[id.0 as usize]
    }

    /// `ty`, or the type argument for it if it is a type parameter of the declaration that `args` are for.
    pub fn param_arg(&self, ty: TyId, args: &[TyId]) -> TyId {
        match self.kind(ty) {
            TyKind::Param { index, .. } => args.get(*index as usize).copied().unwrap_or(ty),
            _ => ty,
        }
    }

    /// The integer type `int`.
    pub fn int(&mut self, int: IntTy) -> TyId {
        self.intern(TyKind::Int(int))
    }

    /// The link type `&target` (`&mut target` if `mutable`).
    pub fn link(&mut self, mutable: bool, target: TyId) -> TyId {
        self.intern(TyKind::Link { mutable, target })
    }

    /// The array type `[elem; len]`.
    pub fn array(&mut self, elem: TyId, len: u64) -> TyId {
        self.intern(TyKind::Array { elem, len: ArrayLen::Known(len) })
    }

    /// The optional type `?inner`.
    pub fn optional(&mut self, inner: TyId) -> TyId {
        self.intern(TyKind::Optional(inner))
    }

    /// The owner type `*target` (`*mut target` if `mutable`).
    pub fn owner(&mut self, mutable: bool, target: TyId) -> TyId {
        self.intern(TyKind::Owner { mutable, target })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interning_is_structural() {
        let (mut t, c) = Types::new();
        let a = t.link(true, c.i32);
        let b = t.intern(TyKind::Link { mutable: true, target: c.i32 });
        assert_eq!(a, b);
        assert_ne!(a, t.link(false, c.i32));
        assert_ne!(t.owner(true, c.i32), t.owner(false, c.i32));
        assert_eq!(t.intern(TyKind::Int(IntTy::U8)), c.u8);
    }

    #[test]
    fn int_ranges() {
        assert_eq!(IntTy::U8.range(), (0, 255));
        assert_eq!(IntTy::I8.range(), (-128, 127));
        assert_eq!(IntTy::U64.range().1, u64::MAX as i128);
    }
}
