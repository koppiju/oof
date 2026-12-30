//! Which types implement a trait, and through which impl (`docs/language-reference/src/items/traits.md`): through an `impl`
//! that covers the type and whose bounds hold, or by the language, for the types that it knows and for those declared
//! `@impl(Tr)`.
//!
//! The type checker accepts a program by this, and monomorphization decides by it which function a call runs. If the two
//! disagreed, a function would run for a type that it was not checked for: `impl Fmt for G[T: int]` for a `G[*mut Node]`
//! would make an owner out of a number. So there is one decision, and each pass says through [`TraitWorld`] how its types
//! are read (as [`super::matching`] does for the headers of impls alone).

use std::collections::HashMap;

use super::def::{DefId, ModuleId};
use super::generics::{LangItems, TraitImpl};
use super::goals::Goals;
use super::ty::{TyId, TyKind, Types};

/// Where the values of a type may be destroyed implicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Affinity {
    /// everywhere: the type is affine
    Everywhere,
    /// only inside this module (a private `@implicit` destructor)
    Module(ModuleId),
    /// nowhere: the type is linear
    Nowhere,
}

impl Affinity {
    /// Where values of a type that holds values of both affinities may be destroyed implicitly: where both may.
    fn meet(self, other: Affinity) -> Affinity {
        match (self, other) {
            (Affinity::Everywhere, a) | (a, Affinity::Everywhere) => a,
            (Affinity::Module(m), Affinity::Module(n)) if m == n => Affinity::Module(m),
            _ => Affinity::Nowhere,
        }
    }

    pub fn holds_in(self, module: ModuleId) -> bool {
        match self {
            Affinity::Everywhere => true,
            Affinity::Module(m) => m == module,
            Affinity::Nowhere => false,
        }
    }
}

/// What the declaration of a struct or enum says about the implicit destruction of its values.
pub enum DeclaredAffinity {
    /// the same for every instance (it has a destructor)
    Same(Affinity),
    /// that of the type arguments with these indexes (`@linear(R)`; none: affine)
    OfArgs(Vec<usize>),
}

/// An impl, by its index in [`TraitWorld::trait_impls`], with the type arguments for which it is meant.
pub type ImplInstance = (usize, Vec<TyId>);

/// An impl of a trait that belongs to a type by its header.
pub enum Belonging {
    /// its bounds hold: it implements the trait for the type with these type arguments
    Serves(Vec<TyId>),
    /// a bound does not hold: the type does not implement the trait
    Unmet,
}

/// The impls of a program by their trait and the struct, enum or `ext` type that they are for. A decision asks only those
/// that may fit: a program can have an impl of `Fmt` for each of its types, and going through all of them for every type
/// takes quadratic time.
#[derive(Default)]
pub struct ImplIndex {
    /// the number of impls entered
    len: usize,
    /// the impls of a trait for the named type, or those for other types and type parameters (`None`), in ascending order
    by_head: HashMap<(DefId, Option<DefId>), Vec<usize>>,
    by_trait: HashMap<DefId, Vec<usize>>,
}

impl ImplIndex {
    /// Enters the impls that were added to `impls` since the last call.
    pub fn update(&mut self, types: &Types, impls: &[TraitImpl]) {
        for (i, imp) in impls.iter().enumerate().skip(self.len) {
            let head = named(types.kind(imp.self_ty));
            self.by_head.entry((imp.trait_, head)).or_default().push(i);
            self.by_trait.entry(imp.trait_).or_default().push(i);
        }
        self.len = impls.len();
    }

    /// The impls of `tr` whose header may be for a type of the kind `kind`, in ascending order.
    pub fn candidates(&self, tr: DefId, kind: &TyKind) -> Vec<usize> {
        let of_head = |head| self.by_head.get(&(tr, head)).into_iter().flatten().copied();
        match kind {
            TyKind::Struct { .. } | TyKind::Enum { .. } | TyKind::Ext { .. } => {
                let mut found: Vec<usize> = of_head(named(kind)).chain(of_head(None)).collect();
                found.sort_unstable();
                found
            }
            TyKind::Unit
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Array { .. }
            | TyKind::Tuple(_)
            | TyKind::Optional(_)
            | TyKind::Owner { .. }
            | TyKind::Buffer(_)
            | TyKind::Link { .. }
            | TyKind::Slice { .. }
            | TyKind::Raw { .. }
            | TyKind::Fn(_) => of_head(None).collect(),
            // not known yet, or with another reading: every impl is asked
            _ => self.by_trait.get(&tr).cloned().unwrap_or_default(),
        }
    }
}

/// The struct, enum or `ext` type of the kind `kind`. The header of an impl for one is for its instances only
/// ([`super::matching`]).
fn named(kind: &TyKind) -> Option<DefId> {
    match kind {
        TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } => Some(*def),
        _ => None,
    }
}

/// How a pass reads the types of its program.
pub trait TraitWorld {
    fn lang(&self) -> LangItems;
    fn trait_impls(&self) -> &[TraitImpl];
    /// The impls of `tr` whose header may be for `ty` ([`ImplIndex::candidates`]).
    fn candidates(&mut self, ty: TyId, tr: DefId) -> Vec<usize>;

    /// Whether the struct or enum `def` is declared `@impl(tr)`.
    fn derives(&mut self, def: DefId, tr: DefId) -> bool;
    /// Whether the enum `def` has payloads.
    fn is_sum_type(&self, def: DefId) -> bool;
    /// Whether sets with the enum `def` hold values ([`EnumSig::needs_value_in_sets`](super::sigs::EnumSig)).
    fn needs_value_in_sets(&self, def: DefId) -> bool;
    fn declared_affinity(&self, def: DefId) -> DeclaredAffinity;

    /// `ty` as far as it is inferred.
    fn resolved(&mut self, ty: TyId) -> TyId {
        ty
    }
    /// The kind of `ty`, as types are written in the program.
    fn kind_of(&mut self, ty: TyId) -> TyKind;
    /// The type of the enum `def`, which has no type parameters.
    fn enum_ty(&mut self, def: DefId) -> TyId;
    /// The representation of the `ext` type `ty` (one level), or `None` for other types.
    fn ext_repr(&mut self, ty: TyId) -> Option<TyId>;
    /// The types of the fields of the struct `ty`, or of the payloads of all variants of the enum `ty`.
    fn members(&mut self, ty: TyId) -> Vec<TyId>;
    fn is_copy(&mut self, ty: TyId) -> bool;

    /// Whether `ty` implements `tr`, if it is a type that is not known here (a type parameter) and the bounds in scope say
    /// so. `None` for a known type.
    fn unknown_implements(&mut self, _ty: TyId, _tr: DefId) -> Option<bool> {
        None
    }
    /// Whether `ty` is not known, but certainly a number (a literal, a type parameter with a numeric bound).
    fn is_unknown_number(&mut self, _ty: TyId) -> bool {
        false
    }

    /// The type arguments of the impl `index` with which its self type is `ty`, or `None` if it is not for any. The bounds
    /// are not checked.
    fn impl_args(&mut self, index: usize, ty: TyId) -> Option<Vec<TyId>>;
    /// Whether the impl `index` is for `ty`, or for an instance of it if it has type parameters, by its header.
    fn may_belong(&mut self, index: usize, ty: TyId) -> bool {
        self.impl_args(index, ty).is_some()
    }

    /// The goals being decided, and what is known of others.
    fn goals(&mut self) -> &mut Goals;
}

/// Whether `ty` implements the trait `tr`. Recursive types (`@impl(Clone) struct Tree(?*Tree left)`) are handled
/// coinductively: a goal that is already being decided is assumed to hold ([`Goals`]).
pub fn implements<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId) -> bool {
    let ty = w.resolved(ty);
    if let Some(answer) = w.goals().answer_or_open((ty, tr)) {
        return answer;
    }
    let holds = decide(w, ty, tr);
    w.goals().close(holds);
    holds
}

fn decide<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId) -> bool {
    // there is no value of `never` that a function of the trait could be called for (and errors are reported already)
    if matches!(w.kind_of(ty), TyKind::Error | TyKind::Never) {
        return true;
    }
    if let Some(known) = w.unknown_implements(ty, tr) {
        return known;
    }
    let lang = w.lang();
    if Some(tr) == lang.copy {
        return w.is_copy(ty);
    }
    // closed membership: only the machine number types themselves, not `ext` types of them
    if let Some(class) = lang.num.class_of(tr) {
        return class.admits(&w.kind_of(ty));
    }
    if Some(tr) == lang.affine {
        return affinity(w, ty) == Affinity::Everywhere;
    }
    // an `ext` type inherits the impls of its representation unless it has one of its own (D150)
    if let Some(repr) = w.ext_repr(ty) {
        return serving_impl(w, ty, tr, 0).is_some() || !may_have_own_impl(w, ty, tr) && implements(w, repr, tr);
    }
    provides(w, ty, tr) || serving_impl(w, ty, tr, 0).is_some()
}

/// The first impl of `tr` that implements it for `ty` among the impls from the index `from` on, with its type arguments. A
/// type has one per set of arguments of a generic trait (`FromError[FsErr]`, `FromError[NetErr]`), and at most one of
/// another trait.
pub fn serving_impl<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId, from: usize) -> Option<ImplInstance> {
    w.candidates(ty, tr).into_iter().filter(|i| *i >= from).find_map(|i| match belonging(w, i, ty)? {
        Belonging::Serves(args) => Some((i, args)),
        Belonging::Unmet => None,
    })
}

/// How the impl `index` belongs to `ty`; `None` if its header is for other types.
pub fn belonging<W: TraitWorld>(w: &mut W, index: usize, ty: TyId) -> Option<Belonging> {
    let args = w.impl_args(index, ty)?;
    let bounds: Vec<Vec<DefId>> = w.trait_impls()[index].generics.params.iter().map(|p| p.bounds.clone()).collect();
    let hold = bounds.into_iter().zip(&args).all(|(bounds, arg)| bounds.into_iter().all(|b| implements(w, *arg, b)));
    Some(if hold { Belonging::Serves(args) } else { Belonging::Unmet })
}

/// Whether `ty`, or an instance of it if it has type parameters, may have an impl of `tr` of its own.
pub fn may_have_own_impl<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId) -> bool {
    w.candidates(ty, tr).into_iter().any(|i| w.may_belong(i, ty))
}

/// Whether the language implements `tr` for `ty`, which is no `ext` type.
pub fn provides<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId) -> bool {
    let lang = w.lang();
    match Some(tr) {
        t if t == lang.clone => provides_clone(w, ty, tr),
        t if t == lang.fmt => provides_fmt(w, ty, tr),
        t if t == lang.eq => has_eq(w, ty) || provides_eq(w, ty, tr) || compares_sequence(w, ty, tr),
        t if t == lang.ord => has_ord(w, ty) || is_derived(w, ty, tr) || compares_sequence(w, ty, tr),
        t if t == lang.hash => is_derived(w, ty, tr),
        _ => false,
    }
}

/// `Clone` (`docs/language-reference/src/items/traits.md#clone`): copy types, owners and growable arrays of clone types,
/// arrays of clone types, optionals of copy types and of owners of clone types (an inline payload cannot be linked, so
/// other optionals cannot be cloned), move types declared `@impl(Clone)` whose fields are clone types, and tuples of clone
/// types (D153).
fn provides_clone<W: TraitWorld>(w: &mut W, ty: TyId, clone: DefId) -> bool {
    if w.is_copy(ty) {
        return true;
    }
    match w.kind_of(ty) {
        TyKind::Owner { target: t, .. } | TyKind::Buffer(t) | TyKind::Array { elem: t, .. } => implements(w, t, clone),
        TyKind::Optional(t) => match w.kind_of(t) {
            TyKind::Owner { target, .. } => implements(w, target, clone),
            _ => false,
        },
        TyKind::Tuple(elems) => all_implement(w, elems.to_vec(), clone),
        _ => is_derived(w, ty, clone),
    }
}

/// `Fmt`: numbers, `u1`, `char`, raw pointers (their address), strings (`[]char`, `[N]char`, `[char]`), arrays, slices and
/// growable arrays of `Fmt` elements (D203), enums without payloads and enum sets (D154, D228), optionals and owners of
/// `Fmt` types (D156), the structs and enums declared `@impl(Fmt)` whose fields are formattable members, the tuples whose
/// elements are formattable members (D153: a link element is written shallowly as `&T`, as in a derived `Fmt`), and the
/// ranges of `Fmt` values.
fn provides_fmt<W: TraitWorld>(w: &mut W, ty: TyId, fmt: DefId) -> bool {
    match w.kind_of(ty) {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) => true,
        // a set holding values is written by the `Fmt` of its members (D228, D249)
        TyKind::EnumSet(set) if set.holds_values(|a| w.needs_value_in_sets(a)) => {
            let atoms: Vec<TyId> = set.atoms.iter().map(|a| w.enum_ty(*a)).collect();
            all_implement(w, atoms, fmt) && all_implement(w, set.values, fmt)
        }
        TyKind::EnumSet(_) => true,
        // its address, `0x7ffc..`: formatting never reads through a raw pointer
        TyKind::Raw { .. } => true,
        // text, or `[a, b, c]` (D203)
        TyKind::Slice { elem, .. } | TyKind::Array { elem, .. } | TyKind::Buffer(elem) => implements(w, elem, fmt),
        TyKind::Optional(t) | TyKind::Owner { target: t, .. } => implements(w, t, fmt),
        TyKind::Tuple(elems) => elems.into_iter().all(|e| is_fmt_member(w, e, fmt)),
        // `2..5` (`std.range`)
        TyKind::Struct { def, args } if Some(def) == w.lang().range => all_implement(w, args, fmt),
        TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
            w.derives(def, fmt) && w.members(ty).into_iter().all(|m| is_fmt_member(w, m, fmt))
        }
        _ => false,
    }
}

/// Whether a field or payload of type `ty` can be written by a derived `Fmt` (D156): a type implementing `Fmt`, a link
/// (written shallowly as `&Name`, so that back links cannot recurse), or an optional or owner of such a member.
pub fn is_fmt_member<W: TraitWorld>(w: &mut W, ty: TyId, fmt: DefId) -> bool {
    match w.kind_of(ty) {
        TyKind::Link { .. } => true,
        TyKind::Optional(t) | TyKind::Owner { target: t, .. } => is_fmt_member(w, t, fmt),
        _ => implements(w, ty, fmt),
    }
}

/// `Eq` beyond the built-in `==`: the structs and enums declared `@impl(Eq)` whose fields (payload fields) implement it
/// (D143), and tuples of such types (D153).
fn provides_eq<W: TraitWorld>(w: &mut W, ty: TyId, eq: DefId) -> bool {
    match w.kind_of(ty) {
        TyKind::Tuple(elems) => all_implement(w, elems.to_vec(), eq),
        _ => is_derived(w, ty, eq),
    }
}

/// Whether `ty` is a struct or enum declared `@impl(tr)` whose fields (payload fields) implement `tr`.
fn is_derived<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId) -> bool {
    let (TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) = w.kind_of(ty) else { return false };
    w.derives(def, tr) && {
        let members = w.members(ty);
        all_implement(w, members, tr)
    }
}

fn all_implement<W: TraitWorld>(w: &mut W, tys: Vec<TyId>, tr: DefId) -> bool {
    tys.into_iter().all(|t| implements(w, t, tr))
}

/// `Eq` and `Ord` of sequences: the arrays, growable arrays and slices whose elements can be compared by the operator,
/// which compares them element by element (`==`) or lexicographically (`<`, a prefix first;
/// `docs/language-reference/src/expr/operators.md#comparison-operators`). Text (`[char]`, `[]char`) is one of them.
fn compares_sequence<W: TraitWorld>(w: &mut W, ty: TyId, tr: DefId) -> bool {
    let lang = w.lang();
    let ordering = Some(tr) == lang.ord;
    let compared = if ordering { lang.slice_order } else { lang.slice_eq };
    match w.kind_of(ty) {
        TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { elem, .. } if compared.is_some() => {
            compares_elements(w, elem, ordering)
        }
        _ => false,
    }
}

/// Whether sequences (arrays, growable arrays, slices) of elements of type `elem` can be compared element by element: with
/// `==` (`ordering` false) if the elements are `Eq`, with `<` (`ordering` true) if they are `Ord`. The comparison operators
/// on sequences and the language's impls of `Eq` and `Ord` for them both ask this, so that a sequence type implements the trait
/// exactly when the operator is defined for it.
pub fn compares_elements<W: TraitWorld>(w: &mut W, elem: TyId, ordering: bool) -> bool {
    let lang = w.lang();
    match ordering {
        false => has_eq(w, elem) || lang.eq.is_some_and(|e| implements(w, elem, e)),
        true => has_ord(w, elem) || lang.ord.is_some_and(|o| implements(w, elem, o)),
    }
}

/// Whether `==` and `!=` are built in for `ty`.
pub fn has_eq<W: TraitWorld>(w: &mut W, ty: TyId) -> bool {
    if w.is_unknown_number(ty) {
        return true;
    }
    if let Some(r) = primitive_repr(w, ty) {
        return has_eq(w, r);
    }
    match w.kind_of(ty) {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) => true,
        TyKind::Error | TyKind::Never => true,
        TyKind::Enum { def, .. } => !w.is_sum_type(def),
        TyKind::EnumSet(set) => !set.holds_values(|a| w.needs_value_in_sets(a)),
        TyKind::Raw { .. } | TyKind::Fn(_) => true,
        TyKind::Optional(inner) => has_eq(w, inner),
        _ => false,
    }
}

/// Whether `<`, `<=`, `>`, `>=` are built in for `ty`.
pub fn has_ord<W: TraitWorld>(w: &mut W, ty: TyId) -> bool {
    if w.is_unknown_number(ty) {
        return true;
    }
    if let Some(r) = primitive_repr(w, ty) {
        return has_ord(w, r);
    }
    matches!(
        w.kind_of(ty),
        TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Raw { .. } | TyKind::Error | TyKind::Never
    )
}

/// The primitive type that the `ext` type `ty` is made from, if it is one.
pub fn primitive_repr<W: TraitWorld>(w: &mut W, ty: TyId) -> Option<TyId> {
    let mut t = w.ext_repr(ty)?;
    while let Some(inner) = w.ext_repr(t) {
        t = inner;
    }
    matches!(w.kind_of(t), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_)).then_some(t)
}

/// Where values of the type may be destroyed implicitly. A type parameter is affine if its bounds say so; a struct or enum
/// is affine as its destructor says (its fields are the destructor's business).
pub fn affinity<W: TraitWorld>(w: &mut W, ty: TyId) -> Affinity {
    match w.kind_of(ty) {
        TyKind::Future(_) | TyKind::Raw { own: true, .. } => Affinity::Nowhere,
        TyKind::Param { .. } => match w.lang().affine.and_then(|a| w.unknown_implements(ty, a)) {
            Some(true) => Affinity::Everywhere,
            _ => Affinity::Nowhere,
        },
        TyKind::Ext { .. } => w.ext_repr(ty).map_or(Affinity::Everywhere, |r| affinity(w, r)),
        TyKind::Struct { def, args } | TyKind::Enum { def, args } => match w.declared_affinity(def) {
            DeclaredAffinity::Same(a) => a,
            DeclaredAffinity::OfArgs(params) => {
                let args = params.into_iter().filter_map(|i| args.get(i).copied()).collect();
                common_affinity(w, args)
            }
        },
        TyKind::Owner { target: t, .. }
        | TyKind::Buffer(t)
        | TyKind::Optional(t)
        | TyKind::Sync { inner: t, .. }
        | TyKind::Array { elem: t, .. }
        | TyKind::Result { ok: t, .. } => affinity(w, t),
        // linear if an element is linear (D153)
        TyKind::Tuple(elems) => common_affinity(w, elems.to_vec()),
        // a value of one of the members
        TyKind::EnumSet(set) => {
            let atoms = set.atoms.iter().map(|a| w.enum_ty(*a)).collect();
            common_affinity(w, atoms).meet(common_affinity(w, set.values))
        }
        _ => Affinity::Everywhere,
    }
}

/// Where values that hold one of each of `tys` may be destroyed implicitly.
fn common_affinity<W: TraitWorld>(w: &mut W, tys: Vec<TyId>) -> Affinity {
    tys.into_iter().map(|t| affinity(w, t)).fold(Affinity::Everywhere, Affinity::meet)
}

/// The impls that [`ImplIndex`] keeps in one place, by what their headers are for.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq)]
pub enum Headers {
    /// a struct, an enum or an `ext` type
    Named,
    /// a type parameter or any other type
    Other,
}

/// The pairs of a type and an impl whose header is for the type, but which the index does not name for it: there must be none, or
/// a type would silently lose an impl. Also the number of pairs whose header is for the type. The impls with `hidden` headers
/// count as missing in the index.
#[cfg(test)]
pub fn index_gaps<W: TraitWorld>(w: &mut W, types: std::ops::Range<u32>, hidden: Option<Headers>) -> (Vec<(TyId, usize)>, usize) {
    let (mut gaps, mut fitting) = (Vec::new(), 0);
    for ty in types.map(TyId) {
        for i in 0..w.trait_impls().len() {
            if w.impl_args(i, ty).is_some() || w.may_belong(i, ty) {
                fitting += 1;
                let (tr, header) = (w.trait_impls()[i].trait_, w.trait_impls()[i].self_ty);
                let header = if named(&w.kind_of(header)).is_some() { Headers::Named } else { Headers::Other };
                if hidden == Some(header) || !w.candidates(ty, tr).contains(&i) {
                    gaps.push((ty, i));
                }
            }
        }
    }
    (gaps, fitting)
}

#[cfg(test)]
mod tests {
    use super::Headers;
    use crate::datastructures::dependencies::Dependencies;
    use crate::datastructures::library::{LibraryFns, PreludeModules};
    use crate::driver::front_end;
    use crate::passes::resolver::DiskSources;
    use crate::passes::{monomorphization, type_checker};

    /// The index names every impl that the search through all of them finds, in both passes: for every type of every test
    /// program, rejected ones included, and every impl. `OOF_INDEX_PROGRAMS` names a file that lists more programs.
    #[test]
    fn the_index_names_every_impl_that_fits() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
        let mut files: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
        if let Some(list) = std::env::var_os("OOF_INDEX_PROGRAMS") {
            files.extend(std::fs::read_to_string(list).unwrap().lines().map(Into::into));
        }
        files.retain(|f| f.extension().is_some_and(|e| e == "oof"));
        files.sort();
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(4));
        let fitting: [usize; 2] = std::thread::scope(|s| {
            let parts = files.chunks(files.len().div_ceil(threads));
            let parts: Vec<_> = parts.map(|part| s.spawn(|| part.iter().map(|f| fitting_impls(f)).collect::<Vec<_>>())).collect();
            let counts = parts.into_iter().flat_map(|p| p.join().unwrap());
            counts.fold([0, 0], |[a, b], [c, d]| [a + c, b + d])
        });
        println!("{} programs, pairs of a type and an impl that fits (checker, monomorphization): {fitting:?}", files.len());
        assert!(fitting.iter().all(|n| *n > 1000), "{fitting:?}");
    }

    /// The comparison above finds a missing entry, in both passes and for each kind of header.
    #[test]
    fn an_impl_that_the_index_does_not_name_is_found() {
        let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/impls_with_bounds_through_generic_bodies.oof");
        for hidden in [Headers::Named, Headers::Other] {
            let front = front_end(&file, &Dependencies::default(), &DiskSources, LibraryFns::Reached, PreludeModules::Used);
            let (mut program, typed) = (front.program, front.typed.expect("a program without errors"));
            assert!(!type_checker::index_gaps(&program, &typed, Some(hidden)).0.is_empty());
            assert!(!monomorphization::index_gaps(&mut program, typed, Some(hidden)).0.is_empty());
        }
    }

    /// Compares index and search for the program `file`; the number of pairs that fit in each pass.
    fn fitting_impls(file: &std::path::Path) -> [usize; 2] {
        let front = front_end(file, &Dependencies::default(), &DiskSources, LibraryFns::Reached, PreludeModules::Used);
        let rejected = front.has_errors();
        let Some(typed) = front.typed else { return [0, 0] };
        let (gaps, checked) = type_checker::index_gaps(&front.program, &typed, None);
        assert!(gaps.is_empty(), "type checker, {}: {gaps:?}", file.display());
        if rejected {
            return [checked, 0];
        }
        let mut program = front.program;
        let (gaps, concrete) = monomorphization::index_gaps(&mut program, typed, None);
        assert!(gaps.is_empty(), "monomorphization, {}: {gaps:?}", file.display());
        [checked, concrete]
    }
}
