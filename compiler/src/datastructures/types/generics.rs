//! Generic parameters, traits and trait implementations (`docs/language-reference/src/types/generics.md`,
//! `docs/language-reference/src/items/traits.md`).
//!
//! The type checker checks generic items once, with their type parameters as [`TyKind::Param`] types, and records
//! here what monomorphization (pass 5) needs to instantiate them: the generic parameters of every generic item, the
//! signatures and bodies of generic functions, the traits and their implementations, and the language items (the
//! intrinsic traits `Copy` and `Clone`, the comparison traits `Eq` and `Ord`).
//!
//! **Numbering of type parameters.** `TyKind::Param { index, .. }` is an index into the [`Generics`] of the item
//! whose signature or body contains it. The parameters an item inherits come first: the parameters of the enclosing
//! `impl` for its members, and `Self` (index 0) for the members of a trait. A type argument list for an item always
//! covers all of its parameters, inherited ones included.

use std::collections::{HashMap, HashSet};

use super::consts::{ArrayLen, ConstBound, ConstVal};
use crate::datastructures::span::Span;
use super::def::{DefId, ModuleId};
use super::numeric::NumMarkers;
use super::sigs::{ExtSig, FnSig};
use super::ty::{TyId, TyKind, Types};
use crate::datastructures::ir::hir;

/// A declared generic parameter: a type parameter with its trait bounds, or a const parameter (D164) with its type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericParam {
    pub name: String,
    /// the traits the type argument must implement
    pub bounds: Vec<DefId>,
    /// the type of a const parameter's value (an integer type, `u1` or `char`); `None` for a type parameter
    pub kind: Option<TyId>,
    /// the name in the declaration (in the module of the declaring item; empty for the parameters the compiler
    /// synthesizes, like `Self` of a trait)
    pub span: Span,
}

impl GenericParam {
    /// A type parameter.
    pub fn ty(name: impl Into<String>, bounds: Vec<DefId>) -> Self {
        GenericParam { name: name.into(), bounds, kind: None, span: Span::default() }
    }

    /// Whether it is a const parameter.
    pub fn is_const(&self) -> bool {
        self.kind.is_some()
    }
}

/// The generic parameters of an item, inherited ones first.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    /// the number of leading parameters inherited from the enclosing `impl` (or `Self` of a trait)
    pub inherited: usize,
    /// the conditions on the const parameters (D164): their bounds and the implicit conditions of computed array
    /// lengths, inherited ones included
    pub const_bounds: Vec<ConstBound>,
}

impl Generics {
    /// Whether any parameter is a const parameter.
    pub fn has_const_params(&self) -> bool {
        self.params.iter().any(GenericParam::is_const)
    }

    /// The number of type parameters.
    pub fn len(&self) -> usize {
        self.params.len()
    }

    pub fn is_empty(&self) -> bool {
        self.params.is_empty()
    }

    /// The item's own parameters (after the inherited ones).
    pub fn own(&self) -> &[GenericParam] {
        &self.params[self.inherited..]
    }
}

/// A trait declaration.
///
/// A generic trait (`trait Iterator[T]`) has type parameters after `Self` (D225): the members' generics are `Self`,
/// the declared parameters, then one *hidden* parameter per member whose return type names a trait
/// (`Iterator[T] .iter()`): each impl chooses that type, which must implement the named trait (an opaque return
/// type, see [`OpaqueRet`]). An impl gives the declared parameters in its header (`impl Iterator[u32] for Counter`)
/// and the hidden ones by the return types of its functions. A type implements a generic trait once per set of
/// declared arguments (`FromError[FsErr]` and `FromError[NetErr]` are two impls); the hidden arguments are a
/// function of the impl, like associated types.
#[derive(Debug, Clone)]
pub struct TraitSig {
    /// the member functions in declaration order
    pub members: Vec<DefId>,
    /// the members with a body (provided functions)
    pub provided: HashSet<DefId>,
    /// the number of declared type parameters (without `Self` and the hidden parameters)
    pub params: usize,
    /// the hidden parameters, one per member with a trait as its return type
    pub opaque: Vec<OpaqueRet>,
}

impl TraitSig {
    /// The number of trait arguments of an impl: the declared and the hidden parameters.
    pub fn arity(&self) -> usize {
        self.params + self.opaque.len()
    }
}

/// The return type `Tr[args] .m()` of a trait member: some type implementing `Tr[args]` that each impl chooses, a
/// hidden type parameter of the trait.
#[derive(Debug, Clone)]
pub struct OpaqueRet {
    /// the member
    pub member: DefId,
    /// the index of the hidden parameter among the member's generics (`Self` is 0)
    pub index: usize,
    /// the trait the chosen type implements
    pub trait_: DefId,
    /// its arguments, in terms of the trait's parameters (lowered with the signatures)
    pub args: Vec<TyId>,
}

/// An `impl Trait for T` block.
#[derive(Debug, Clone)]
pub struct TraitImpl {
    /// the definition of the `impl` item
    pub def: DefId,
    pub module: ModuleId,
    pub trait_: DefId,
    /// the impl's own type parameters (`impl Eq for Box[T: Eq]`)
    pub generics: Generics,
    /// the implementing type, in terms of the impl's type parameters
    pub self_ty: TyId,
    /// the arguments of a generic trait (declared, then hidden parameters; see [`TraitSig`]), in terms of the impl's
    /// type parameters
    pub trait_args: Vec<TyId>,
    /// trait member → the function of this impl implementing it; provided members that are not overridden are
    /// absent
    pub members: HashMap<DefId, DefId>,
}

/// The traits the language itself knows about (`docs/language-reference/src/items/traits.md#intrinsic-traits`,
/// `docs/language-reference/src/expr/operators.md#comparison-operators`). They are declared in the embedded standard library
/// (`std.prelude`, `std.cmp`); `None` if a program does not load them (never in a complete program).
#[derive(Debug, Clone, Copy, Default)]
pub struct LangItems {
    /// `Result[T, E]` (D228), which the compiler knows as `TyKind::Result`
    pub result: Option<DefId>,
    /// `Fallible[T, E]` and its `Result[T, E] into_result(Self self)`: what `catch`, `!` and `!!` handle (D228)
    pub fallible: Option<DefId>,
    pub into_result: Option<DefId>,
    /// `FromError[E]` and its `Self from_error(E error)`: what `!` returns through in a function that returns no
    /// `Result` (D228)
    pub from_error: Option<DefId>,
    pub from_error_fn: Option<DefId>,
    pub copy: Option<DefId>,
    /// the marker of the types whose values may be destroyed implicitly everywhere (D82b)
    pub affine: Option<DefId>,
    pub clone: Option<DefId>,
    /// `Clone::clone`
    pub clone_fn: Option<DefId>,
    pub eq: Option<DefId>,
    /// `Eq::eq`
    pub eq_fn: Option<DefId>,
    pub ord: Option<DefId>,
    /// `Ord::cmp`
    pub cmp_fn: Option<DefId>,
    /// the enum `std.cmp::Ordering` (`Less`, `Equal`, `Greater`)
    pub ordering: Option<DefId>,
    /// `std.range::Range[T]`, the value of a range expression `lo..hi` outside of a `for` loop head, an index and `in`
    pub range: Option<DefId>,
    /// `std.test::any`, which makes a mutable global an input of a test (if the program uses `std.test`)
    pub test_any: Option<DefId>,
    /// `std.cmp::slice_contains`, the membership test `x in s` of arrays and slices (D129)
    pub slice_contains: Option<DefId>,
    /// `std.hash::Hash` and its member `hash`, and `std.hash::Hasher::write_u64` (for the variant of an enum), if
    /// the program uses `std.hash`
    pub hash: Option<DefId>,
    pub hash_fn: Option<DefId>,
    pub hasher_write_u64: Option<DefId>,
    /// `std.prelude::buffer_swap_remove`, the method `swap_remove` of growable arrays
    pub buffer_swap_remove: Option<DefId>,
    /// `std.cmp::optional_eq`, `==` of optionals whose payload implements `Eq` through the trait
    pub optional_eq: Option<DefId>,
    /// `std.cmp::slice_eq` and `std.cmp::slice_order`, the comparisons of arrays and slices (D167)
    pub slice_eq: Option<DefId>,
    pub slice_order: Option<DefId>,
    /// `std.fmt::Fmt` and its member `fmt` (D115)
    pub fmt: Option<DefId>,
    pub fmt_fn: Option<DefId>,
    /// `std.fmt::Formatter`, the struct f-strings are written to
    pub formatter: Option<DefId>,
    /// `std.fmt::text_formatter` and `std.fmt::text_finish`, which `.to_str()` of an f-string calls
    pub text_formatter: Option<DefId>,
    pub text_finish: Option<DefId>,
    /// `std.fmt::error_trace`, which `e.trace()` and `{e:trace}` of a caught error call (D227)
    pub error_trace: Option<DefId>,
    /// `std.io::finish_try_print`, which ends `io::try_print` and its friends: it reports the first write error of
    /// the print as its error
    pub finish_try_print: Option<DefId>,
    /// the numeric marker traits of `cix.num`
    pub num: NumMarkers,
    /// the iterator traits of `std.prelude`, which `for` loops use (D225)
    pub iter: IterItems,
    /// the indexing traits of `std.prelude`, which `x[k]` on a user type calls (D-2026-12-21h)
    pub index: IndexItems,
}

/// The positions of the fields of `std.range::Range[T](T lo, T hi, u1 inclusive)`, which the compiler reads to
/// iterate over a range value and to slice with one.
pub mod range_fields {
    pub const LO: u32 = 0;
    pub const HI: u32 = 1;
    pub const INCLUSIVE: u32 = 2;
}

/// The iterator traits of `std.prelude` and their members, which a `for` loop over a type that is not a range or a
/// built-in sequence calls (D225).
#[derive(Debug, Clone, Copy, Default)]
pub struct IterItems {
    /// `Iterator[T]` and its `?T mut.next()`
    pub iterator: Option<DefId>,
    pub next: Option<DefId>,
    /// `Iterable[T]` and its `Iterator[T] .iter()`
    pub iterable: Option<DefId>,
    pub iter: Option<DefId>,
    /// `IterableMut[T]` and its `Iterator[T] mut.iter_mut()`
    pub iterable_mut: Option<DefId>,
    pub iter_mut: Option<DefId>,
    /// `IntoIterator[T]` and its `Iterator[T] into_iter(Self c)`
    pub into_iterator: Option<DefId>,
    pub into_iter: Option<DefId>,
}

/// The indexing traits of `std.prelude` and their members: `x[k]` on a value of a type that is not a built-in
/// sequence is `*x.index(k)`, and `*x.index_mut(k)` where the element is changed.
#[derive(Debug, Clone, Copy, Default)]
pub struct IndexItems {
    /// `Index[K, V]` and its `&V .index(K key)`
    pub index: Option<DefId>,
    pub index_fn: Option<DefId>,
    /// `IndexMut[K, V]` and its `&mut V mut.index_mut(K key)`
    pub index_mut: Option<DefId>,
    pub index_mut_fn: Option<DefId>,
}

impl LangItems {
    /// The library functions the compiler calls for operators and methods of built-in types (they need not be
    /// named anywhere in the source).
    pub fn functions(&self) -> impl Iterator<Item = DefId> {
        let fns = [
            self.slice_contains,
            self.hasher_write_u64,
            self.buffer_swap_remove,
            self.optional_eq,
            self.slice_eq,
            self.slice_order,
            self.text_formatter,
            self.text_finish,
            self.error_trace,
            self.finish_try_print,
        ];
        fns.into_iter().flatten()
    }
}

/// The generic part of the front end's output, consumed by monomorphization. After monomorphization, the
/// program contains no generic items and this table is empty.
#[derive(Debug, Clone, Default)]
pub struct GenericItems {
    /// the type parameters of every generic struct, enum and function (including members of generic impls and all
    /// trait members)
    pub generics: HashMap<DefId, Generics>,
    /// the signatures of the generic functions and of all trait members (in terms of their type parameters)
    pub fns: HashMap<DefId, FnSig>,
    /// the bodies of the generic functions and of the provided trait functions
    pub bodies: HashMap<DefId, hir::Body>,
    pub traits: HashMap<DefId, TraitSig>,
    pub impls: Vec<TraitImpl>,
    /// the move types declared `@impl(Clone)` (field-wise clone, `docs/language-reference/src/items/structs.md#impl`)
    pub derived_clone: HashSet<DefId>,
    /// the structs and enums declared `@impl(Fmt)` (field-wise formatting `Point(x: 1, y: 2)`, D115, D143)
    pub derived_fmt: HashSet<DefId>,
    /// the structs and enums declared `@impl(Eq)` (field-wise comparison, D143)
    pub derived_eq: HashSet<DefId>,
    /// the structs and enums declared `@impl(Hash)` (field-wise hashing, `std.hash`)
    pub derived_hash: HashSet<DefId>,
    /// the structs and enums declared `@impl(Ord)` (lexicographic over the fields)
    pub derived_ord: HashSet<DefId>,
    pub lang: LangItems,
}

impl GenericItems {
    /// The trait of a trait member function.
    pub fn trait_of_member(&self, f: DefId) -> Option<DefId> {
        self.traits.iter().find(|(_, t)| t.members.contains(&f)).map(|(d, _)| *d)
    }
}

impl Types {
    /// The types `Param 0 .. Param n` of the generics `g` (the identity substitution).
    pub fn identity_args(&mut self, g: &Generics) -> Vec<TyId> {
        g.params
            .iter()
            .enumerate()
            .map(|(i, p)| self.intern(TyKind::Param { index: i as u32, name: p.name.clone() }))
            .collect()
    }

    /// Replaces every type parameter `Param { index: i }` in `ty` by `args[i]` (simultaneously). Parameters without
    /// an argument are kept.
    pub fn subst(&mut self, ty: TyId, args: &[TyId]) -> TyId {
        if args.is_empty() {
            return ty;
        }
        self.map_ty(ty, &mut |types, t| match types.kind(t) {
            TyKind::Param { index, .. } => args.get(*index as usize).copied(),
            _ => None,
        })
    }

    /// `ty` with every `ext` type replaced by its representation (with the type arguments substituted), also inside
    /// representations. The type checker rejects `ext` types whose representation contains themselves, so this
    /// terminates.
    pub fn erase_exts(&mut self, exts: &HashMap<DefId, ExtSig>, ty: TyId) -> TyId {
        self.map_ty(ty, &mut |types, t| match types.kind(t) {
            TyKind::Ext { def, args } => {
                let (repr, args) = (exts.get(def)?.repr, args.clone());
                let repr = types.subst(repr, &args);
                Some(types.erase_exts(exts, repr))
            }
            _ => None,
        })
    }

    /// Whether `ty` contains a type parameter.
    pub fn has_params(&self, ty: TyId) -> bool {
        let mut found = false;
        self.visit_ty(ty, &mut |k| found |= matches!(k, TyKind::Param { .. }));
        found
    }

    /// Rebuilds `ty` bottom-up: `f` may replace a type (returning `Some`), otherwise its components are mapped.
    pub fn map_ty(&mut self, ty: TyId, f: &mut dyn FnMut(&mut Types, TyId) -> Option<TyId>) -> TyId {
        if let Some(t) = f(self, ty) {
            return t;
        }
        let kind = self.kind(ty).clone();
        let mut m = |types: &mut Types, t: TyId| types.map_ty(t, f);
        let new = match kind {
            TyKind::Struct { def, args } => TyKind::Struct { def, args: args.iter().map(|a| m(self, *a)).collect() },
            TyKind::Enum { def, args } => TyKind::Enum { def, args: args.iter().map(|a| m(self, *a)).collect() },
            TyKind::Ext { def, args } => TyKind::Ext { def, args: args.iter().map(|a| m(self, *a)).collect() },
            TyKind::Result { ok, err } => TyKind::Result { ok: m(self, ok), err: m(self, err) },
            TyKind::Array { elem, len } => {
                let elem = m(self, elem);
                let len = match len {
                    ArrayLen::Generic(l) => {
                        let l = m(self, l);
                        self.array_len_of(l).unwrap_or(ArrayLen::Generic(l))
                    }
                    known => known,
                };
                TyKind::Array { elem, len }
            }
            TyKind::ConstExpr { op, lhs, rhs } => {
                let (lhs, rhs) = (m(self, lhs), m(self, rhs));
                // an undefined result stays an expression: the conditions of the item report it
                return self.const_expr(op, lhs, rhs).unwrap_or_else(|_| self.intern(TyKind::ConstExpr { op, lhs, rhs }));
            }
            TyKind::Tuple(elems) => TyKind::Tuple(elems.iter().map(|e| m(self, *e)).collect()),
            TyKind::EnumSet(set) if !set.values.is_empty() => {
                let mut values: Vec<TyId> = set.values.iter().map(|v| m(self, *v)).collect();
                values.sort();
                values.dedup();
                TyKind::EnumSet(super::ty::EnumSetTy { values, ..set })
            }
            TyKind::Optional(t) => TyKind::Optional(m(self, t)),
            TyKind::Owner { mutable, target } => TyKind::Owner { mutable, target: m(self, target) },
            TyKind::Buffer(t) => TyKind::Buffer(m(self, t)),
            TyKind::Future(t) => TyKind::Future(m(self, t)),
            TyKind::Link { mutable, target } => TyKind::Link { mutable, target: m(self, target) },
            TyKind::Sync { writable, inner } => TyKind::Sync { writable, inner: m(self, inner) },
            TyKind::Slice { mutable, elem } => TyKind::Slice { mutable, elem: m(self, elem) },
            TyKind::Raw { mutable, own, target } => TyKind::Raw { mutable, own, target: m(self, target) },
            TyKind::Fn(fty) => {
                let params = fty.params.iter().map(|p| m(self, *p)).collect();
                let ret = m(self, fty.ret);
                let error_ty = fty.error_ty.map(|e| m(self, e));
                TyKind::Fn(super::ty::FnTy { params, ret, error_ty, ..fty })
            }
            // the types without parts: a new kind of type has to be entered here or above
            TyKind::EnumSet(_)
            | TyKind::Unit
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Param { .. }
            | TyKind::ConstValue(_)
            | TyKind::Never
            | TyKind::IntVar(_)
            | TyKind::FloatVar(_)
            | TyKind::Error => return ty,
        };
        self.intern(new)
    }

    /// The arguments of the type parameters of `pattern` (an impl's self type, `Pair[T, u8]`) for which it denotes
    /// `actual` (`Pair[i32, u8]` gives `[i32]`; D131), or `None` if `pattern` does not cover `actual`. A parameter
    /// occurring twice must match equal types; error types in `actual` match anything. (The type checker, whose types
    /// may hold untyped literals, asks `Checker::instance_args`.)
    /// Parameters that do not occur in `pattern` stay `None`.
    pub fn instance_args(&self, pattern: TyId, actual: TyId) -> Option<Vec<Option<TyId>>> {
        let mut args = Vec::new();
        self.match_instance(pattern, actual, true, &mut args).then_some(args)
    }

    /// [`Self::instance_args`] where error types in `actual` match only themselves.
    pub fn exact_instance_args(&self, pattern: TyId, actual: TyId) -> Option<Vec<Option<TyId>>> {
        let mut args = Vec::new();
        self.match_instance(pattern, actual, false, &mut args).then_some(args)
    }

    /// Matches `pattern` against `actual`, binding the parameters of `pattern` in `args`; `lenient`: error
    /// types in `actual` match anything.
    fn match_instance(&self, pattern: TyId, actual: TyId, lenient: bool, args: &mut Vec<Option<TyId>>) -> bool {
        let (pk, ak) = (self.kind(pattern), self.kind(actual));
        if let TyKind::Param { index, .. } = pk {
            let i = *index as usize;
            if args.len() <= i {
                args.resize(i + 1, None);
            }
            return match args[i] {
                Some(bound) => bound == actual,
                None => {
                    args[i] = Some(actual);
                    true
                }
            };
        }
        if lenient && matches!(ak, TyKind::Error | TyKind::Never) {
            return true;
        }
        let mut m = |p: &TyId, a: &TyId| self.match_instance(*p, *a, lenient, args);
        match (pk, ak) {
            (TyKind::Struct { def: d1, args: a1 }, TyKind::Struct { def: d2, args: a2 })
            | (TyKind::Enum { def: d1, args: a1 }, TyKind::Enum { def: d2, args: a2 })
            | (TyKind::Ext { def: d1, args: a1 }, TyKind::Ext { def: d2, args: a2 }) => {
                d1 == d2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(p, a)| m(p, a))
            }
            (TyKind::Array { elem: p, len: lp }, TyKind::Array { elem: a, len: la }) => {
                self.match_len(*lp, *la, lenient, args) && self.match_instance(*p, *a, lenient, args)
            }
            (TyKind::Tuple(ps), TyKind::Tuple(az)) => ps.len() == az.len() && ps.iter().zip(az).all(|(p, a)| m(p, a)),
            (TyKind::Optional(p), TyKind::Optional(a))
            | (TyKind::Buffer(p), TyKind::Buffer(a))
            | (TyKind::Future(p), TyKind::Future(a)) => m(p, a),
            (TyKind::Sync { writable: wp, inner: p }, TyKind::Sync { writable: wa, inner: a }) => wp == wa && m(p, a),
            (TyKind::Owner { mutable: mp, target: p }, TyKind::Owner { mutable: ma, target: a })
            | (TyKind::Link { mutable: mp, target: p }, TyKind::Link { mutable: ma, target: a })
            | (TyKind::Slice { mutable: mp, elem: p }, TyKind::Slice { mutable: ma, elem: a }) => mp == ma && m(p, a),
            (TyKind::Raw { mutable: mp, own: op, target: p }, TyKind::Raw { mutable: ma, own: oa, target: a }) => {
                mp == ma && op == oa && m(p, a)
            }
            (TyKind::Fn(fp), TyKind::Fn(fa)) => {
                fp.is_unsafe == fa.is_unsafe
                    && fp.caps == fa.caps
                    && fp.error_ty == fa.error_ty
                    && fp.params.len() == fa.params.len()
                    && m(&fp.ret, &fa.ret)
                    && fp.params.iter().zip(&fa.params).all(|(p, a)| m(p, a))
            }
            _ => pattern == actual,
        }
    }

    /// Matches the array length `pattern` against `actual`: a length that is a const parameter binds it to the
    /// actual length as a const value ([`Types::len_type`]); other generic lengths match only themselves.
    fn match_len(&self, pattern: ArrayLen, actual: ArrayLen, lenient: bool, args: &mut Vec<Option<TyId>>) -> bool {
        match (pattern, actual) {
            (ArrayLen::Generic(p), _) if matches!(self.kind(p), TyKind::Param { .. }) => {
                self.len_type(actual).is_some_and(|a| self.match_instance(p, a, lenient, args))
            }
            _ => pattern == actual,
        }
    }

    /// The const type of the array length `len`, without interning: `None` for a number that no const argument has
    /// had yet. (Matching needs no new value then: a pattern with a const parameter as its length comes from a
    /// signature or impl header, and the type checker interns the lengths it infers, [`Types::array_len_type`].)
    pub fn len_type(&self, len: ArrayLen) -> Option<TyId> {
        match len {
            ArrayLen::Known(n) => self.find(&TyKind::ConstValue(ConstVal::int(n as i128))),
            ArrayLen::Generic(t) => Some(t),
        }
    }

    /// The const type of the array length `len`, interned.
    pub fn array_len_type(&mut self, len: ArrayLen) -> TyId {
        match len {
            ArrayLen::Known(n) => self.const_value(ConstVal::int(n as i128)),
            ArrayLen::Generic(t) => t,
        }
    }

    /// Calls `f` on the kind of `ty` and of every type it contains.
    pub fn visit_ty(&self, ty: TyId, f: &mut dyn FnMut(&TyKind)) {
        let kind = self.kind(ty);
        f(kind);
        match kind {
            TyKind::Struct { args, .. }
            | TyKind::Enum { args, .. }
            | TyKind::Ext { args, .. }
            | TyKind::Tuple(args)
            | TyKind::EnumSet(super::ty::EnumSetTy { values: args, .. }) => args.iter().for_each(|a| self.visit_ty(*a, f)),
            TyKind::Result { ok: a, err: b } | TyKind::ConstExpr { lhs: a, rhs: b, .. } => {
                self.visit_ty(*a, f);
                self.visit_ty(*b, f);
            }
            TyKind::Array { elem, len } => {
                self.visit_ty(*elem, f);
                if let ArrayLen::Generic(l) = len {
                    self.visit_ty(*l, f);
                }
            }
            TyKind::Optional(t)
            | TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Future(t)
            | TyKind::Link { target: t, .. }
            | TyKind::Sync { inner: t, .. }
            | TyKind::Slice { elem: t, .. }
            | TyKind::Raw { target: t, .. } => self.visit_ty(*t, f),
            TyKind::Fn(fty) => {
                fty.params.iter().for_each(|p| self.visit_ty(*p, f));
                self.visit_ty(fty.ret, f);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subst_replaces_params_simultaneously() {
        let (mut t, c) = Types::new();
        let p0 = t.intern(TyKind::Param { index: 0, name: "A".into() });
        let p1 = t.intern(TyKind::Param { index: 1, name: "B".into() });
        let pair = t.intern(TyKind::Struct { def: DefId(7), args: vec![p0, p1] });
        let link = t.link(false, pair);
        // swapping the parameters must not substitute twice
        let swapped = t.subst(link, &[p1, p0]);
        let expected_pair = t.intern(TyKind::Struct { def: DefId(7), args: vec![p1, p0] });
        assert_eq!(swapped, t.link(false, expected_pair));
        let concrete = t.subst(link, &[c.i32, c.bool]);
        assert!(!t.has_params(concrete));
        assert!(t.has_params(link));
    }
}
