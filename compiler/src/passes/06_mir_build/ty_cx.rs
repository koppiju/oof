//! Type queries on MIR places, shared by lowering, drop elaboration, hybrid borrow checking and the code generator.

use std::sync::OnceLock;

use crate::datastructures::ir::mir::{self, Local, Operand, Place, Projection, Rvalue};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::display::{ItemName, render_ty};
use crate::datastructures::types::sigs::{DestructorOwners, FieldSig, FnSig, Typed, VariantSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashSet;
use crate::utils::items;

/// Read-only access to the front end's type information.
pub(crate) struct TyCx<'a> {
    pub program: &'a Program,
    pub typed: &'a Typed,
    /// the owners of the destructors, built on the first request (`typed` cannot change while it is borrowed)
    destructor_owners: OnceLock<DestructorOwners>,
    /// whether type parameters count as copy types (see [`Self::assuming_copy_params`])
    copy_params: bool,
}

/// Type of a place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PTy {
    Ty(TyId),
    /// variant `vi` of the enum `def` (after `Downcast`)
    Variant { def: DefId, vi: u32 },
    /// target of a slice or buffer (elements of type `elem`)
    Unsized { elem: TyId },
}

/// Whether values of the kind are dereferenced implicitly by field, index and downcast projections.
fn is_pointer(k: &TyKind) -> bool {
    matches!(k, TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. })
}

/// What makes everything reached through a place read-only ([`TyCx::freezer`]).
#[derive(Debug, Clone, Copy)]
pub enum Freezer {
    /// a read-only owner, immutable link, slice or raw pointer of this type on the path
    Handle(TyId),
    /// the global the path starts at, which all threads use without a lock
    Global(DefId),
}

impl<'a> TyCx<'a> {
    pub fn new(program: &'a Program, typed: &'a Typed) -> TyCx<'a> {
        TyCx { program, typed, destructor_owners: OnceLock::new(), copy_params: false }
    }

    /// The same context, but type parameters (left in the check instances of generic items) count as copy types
    /// rather than move types: the most permissive assumption about transfers (`generic_check`).
    pub fn assuming_copy_params(self) -> TyCx<'a> {
        TyCx { copy_params: true, ..self }
    }

    /// The structs and enums by their destructors (for questions about many functions: [`Typed::destructor_owner`]
    /// searches all types).
    pub fn destructor_owners(&self) -> &DestructorOwners {
        self.destructor_owners.get_or_init(|| DestructorOwners::of(self.typed))
    }

    pub fn kind(&self, ty: TyId) -> &'a TyKind {
        self.typed.types.kind(ty)
    }

    pub fn def_module(&self, def: DefId) -> ModuleId {
        items::def_module(self.program, def)
    }

    /// Whether `this.len` in the postcondition of a function with the signature `sig` is the length at the start of the
    /// call: in a method of a slice type `[]T` with a shared receiver. Such a method works on the slice it is called
    /// with, like a function with a parameter `[]T`. It gets a link to it though, and a function it calls may assign
    /// another slice to the variable the link leads to.
    pub fn receiver_len_at_start(&self, sig: &FnSig) -> bool {
        let shared_slice = |t: TyId| matches!(self.kind(t), TyKind::Slice { mutable: false, .. });
        sig.receiver == Some(false) && sig.self_ty.is_some_and(shared_slice)
    }

    /// Whether `def` belongs to `std.mem`, whose functions destroy and move values at raw pointers for their callers.
    pub fn in_raw_memory_module(&self, def: DefId) -> bool {
        self.program.module(self.def_module(def)).name == "std.mem"
    }

    /// Whether `place` is the target `*p` of a raw pointer `p`.
    pub fn is_raw_target(&self, locals: &[mir::LocalDecl], place: &Place) -> bool {
        let Some((Projection::Deref, base)) = place.projection.split_last() else { return false };
        let pointer = Place { projection: base.to_vec(), ..place.clone() };
        self.place_ty_id(locals, &pointer).is_some_and(|ty| matches!(self.kind(ty), TyKind::Raw { .. }))
    }

    /// The source form of a type for diagnostics.
    pub fn ty_str(&self, ty: TyId) -> String {
        render_ty(ty, &mut |t| self.kind(t).clone(), &|d| ItemName::of(self.program.def(d).name.clone()))
    }

    /// Types without a runtime value (`u0`, never, and shared-mutable storage holding those).
    pub fn is_zst(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Unit | TyKind::Never => true,
            TyKind::Sync { inner, .. } => self.is_zst(*inner),
            _ => false,
        }
    }

    /// Whether values of the type are copied (rather than moved) on transfer.
    pub fn is_copy(&self, ty: TyId) -> bool {
        self.typed.is_copy_assuming(ty, self.copy_params)
    }

    /// Whether a struct with a field of this type can be an inferred copy type.
    pub fn copied_silently(&self, ty: TyId) -> bool {
        self.typed.copied_silently_assuming(ty, self.copy_params)
    }

    /// Types of the fields of a struct type (empty for other types).
    pub fn struct_fields(&self, ty: TyId) -> Vec<TyId> {
        match self.kind(ty) {
            TyKind::Struct { def, .. } => self.struct_def_fields(*def),
            _ => vec![],
        }
    }

    /// The unpacking statement that takes a value `value` of the struct `def` apart entirely (`x, y := value`; a
    /// struct with one field needs `..`, since an unpacking has several targets). The elements of a tuple, whose
    /// fields are numbered, are bound to `a`, `b`, ...
    pub fn unpacking(&self, def: DefId, value: &str) -> String {
        let name = |(i, f): (usize, &FieldSig)| match self.typed.structs[&def].is_tuple {
            true => char::from(b'a' + (i % 26) as u8).to_string(),
            false => f.name.clone(),
        };
        let mut names: Vec<String> =
            self.typed.structs.get(&def).map(|s| s.fields.iter().enumerate().map(name).collect()).unwrap_or_default();
        if names.len() < 2 {
            names.push("..".into());
        }
        format!("{} := {value}", names.join(", "))
    }

    /// Types of the fields of the struct `def`.
    pub fn struct_def_fields(&self, def: DefId) -> Vec<TyId> {
        self.typed.structs.get(&def).map(|s| s.fields.iter().map(|f| f.ty).collect()).unwrap_or_default()
    }

    /// The types stored in a value of the type: fields, payloads, elements of non-empty arrays, the value and the
    /// error of a result, and (with `through_owners`) the targets of owners and growable arrays.
    pub fn children(&self, ty: TyId, through_owners: bool) -> Vec<TyId> {
        match self.kind(ty) {
            TyKind::Struct { .. } => self.struct_fields(ty),
            TyKind::Enum { def, .. } => self
                .typed
                .enums
                .get(def)
                .map(|e| e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect())
                .unwrap_or_default(),
            TyKind::Array { elem, len } if len.value() > 0 => vec![*elem],
            TyKind::Optional(t) | TyKind::Sync { inner: t, .. } => vec![*t],
            TyKind::Result { ok, err } => vec![*ok, *err],
            TyKind::Owner { target: t, .. } | TyKind::Buffer(t) if through_owners => vec![*t],
            _ => vec![],
        }
    }

    /// The storage that may be written through a link, slice or raw pointer of the kind `pointer`
    /// ([`Types::writable_target`](crate::datastructures::types::ty::Types::writable_target)).
    pub fn writable_target(&self, pointer: &TyKind) -> Option<TyId> {
        self.typed.types.writable_target(pointer)
    }

    /// The place that may be written through the link, slice or raw address that `dest = rv` stores: that of a `mut`
    /// one ([`Rvalue::mutably_linked_place`]), and the shared storage a `&mut sync T` links to, of which the rvalue
    /// alone does not tell.
    pub fn writably_linked_place<'b>(&self, locals: &[mir::LocalDecl], dest: &Place, rv: &'b Rvalue) -> Option<&'b Place> {
        let writes_shared = || {
            let ty = self.place_ty_id(locals, dest);
            ty.is_some_and(|t| self.writable_target(self.kind(t)).is_some())
        };
        rv.mutably_linked_place().or_else(|| rv.linked_place().filter(|_| writes_shared()))
    }

    /// Whether `pred` holds for the kind of the type or of a type stored in it (see [`Self::children`]).
    pub fn reaches(&self, ty: TyId, through_owners: bool, pred: &dyn Fn(&TyKind) -> bool) -> bool {
        self.find_stored(ty, through_owners, pred).is_some()
    }

    /// The first type (depth-first: the type itself, then the types stored in it, see [`Self::children`]) whose kind
    /// satisfies `pred`.
    pub fn find_stored(&self, ty: TyId, through_owners: bool, pred: &dyn Fn(&TyKind) -> bool) -> Option<TyId> {
        self.find_from(ty, through_owners, pred, &mut FxHashSet::default())
    }

    fn find_from(
        &self,
        ty: TyId,
        through_owners: bool,
        pred: &dyn Fn(&TyKind) -> bool,
        seen: &mut FxHashSet<TyId>,
    ) -> Option<TyId> {
        if !seen.insert(ty) {
            return None;
        }
        if pred(self.kind(ty)) {
            return Some(ty);
        }
        self.children(ty, through_owners).into_iter().find_map(|c| self.find_from(c, through_owners, pred, seen))
    }

    /// Whether a value of the type may hold (inline or in objects it owns) a value that is never destroyed
    /// implicitly: a value of a type with an explicit destructor, a future or an owning raw pointer.
    pub fn may_hold_linear(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| match k {
            TyKind::Future(_) | TyKind::Raw { own: true, .. } => true,
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                self.typed.destructor(*def).is_some_and(|d| !d.implicit)
            }
            _ => false,
        })
    }

    /// Whether destroying a value of the type can be observed by the program: it runs a written destructor or joins
    /// a future (inline, in any variant, or in the objects and elements it owns). The answer errs on the safe side:
    /// a type parameter, an `ext` type (both replaced by monomorphization) and an owning raw pointer (whose target
    /// is destroyed by code of the program) count as observable. A function value owns nothing (closures are
    /// lifted, D169), and links, slices and non-owning raw pointers destroy nothing they point to.
    ///
    /// The single place that decides whether an overwrite detaches the old value before storing the new one
    /// (book: `hbc/destruction.md`): a wrong `false` lets a destructor see its place half destroyed.
    pub fn destruction_observable(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| match k {
            TyKind::Future(_) | TyKind::Param { .. } | TyKind::Ext { .. } | TyKind::Raw { own: true, .. } => true,
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.typed.destructor(*def).is_some(),
            _ => false,
        })
    }

    /// Whether a value of the type may hold (in itself, or in storage it owns) a pointer of the kind of `pointer`, a
    /// link, slice or raw pointer. The types of the two are not compared, only what they are: a link may be seen as
    /// one of another type (`&mut T` as `&T`, `&[]mut T` as `&[]T`). Raw pointers may be seen as anything.
    pub fn may_hold_pointer(&self, ty: TyId, pointer: &TyKind) -> bool {
        self.reaches(ty, true, &|k| match k {
            TyKind::Param { .. } | TyKind::Ext { .. } | TyKind::Raw { .. } => true,
            TyKind::Link { .. } => matches!(pointer, TyKind::Link { .. } | TyKind::Raw { .. }),
            TyKind::Slice { .. } => matches!(pointer, TyKind::Slice { .. } | TyKind::Raw { .. }),
            _ => false,
        })
    }

    /// Whether a value of the type may own storage outside itself (an object, the elements of a growable array), into
    /// which links may lead when it is destroyed. Types not known yet count as owners.
    pub fn owns_storage(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| {
            matches!(
                k,
                TyKind::Owner { .. }
                    | TyKind::Buffer(_)
                    | TyKind::Future(_)
                    | TyKind::Param { .. }
                    | TyKind::Ext { .. }
                    | TyKind::Raw { own: true, .. }
            )
        })
    }

    /// Whether destroying a value of the type does anything at all (destructors, links to release, heap storage
    /// to check and free), or is subject to the rules for linear types (futures and owning raw pointers; drop
    /// elaboration reports their implicit destruction).
    pub fn needs_destroy(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| match k {
            TyKind::Owner { .. }
            | TyKind::Buffer(_)
            | TyKind::Link { .. }
            | TyKind::Slice { .. }
            | TyKind::Future(_)
            | TyKind::Raw { own: true, .. } => {
                true
            }
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.typed.destructor(*def).is_some(),
            _ => false,
        })
    }

    /// Whether a link to a part of a value of the type may lead to something else once another value of the type is
    /// stored in its place, although the storage lives on: the part belongs to a value that is destroyed
    /// ([`Self::needs_destroy`]), or it is a payload, which only some values of the type have (that of an enum variant, of
    /// an optional or of a result).
    pub fn parts_may_end(&self, ty: TyId) -> bool {
        let has_payload = |k: &TyKind| match k {
            TyKind::Optional(_) | TyKind::Result { .. } => true,
            TyKind::Enum { def, .. } => {
                self.typed.enums.get(def).is_some_and(|e| e.variants.iter().any(|v| !v.fields.is_empty()))
            }
            _ => false,
        };
        self.needs_destroy(ty) || self.reaches(ty, false, &has_payload)
    }

    /// Whether a value of the type stores (inline or in objects it owns) a link or slice to storage that is not
    /// shared-mutable (`docs/language-reference/src/concurrency.md`, "Isolation").
    pub fn stores_plain_links(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| match k {
            TyKind::Link { target, .. } => !matches!(self.kind(*target), TyKind::Sync { .. }),
            TyKind::Slice { .. } => true,
            _ => false,
        })
    }

    /// Whether a value of the type stores (inline or in objects it owns) a mutable link or slice to storage that is
    /// not shared-mutable.
    pub fn stores_mut_links(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| match k {
            TyKind::Link { mutable: true, target } => !matches!(self.kind(*target), TyKind::Sync { .. }),
            TyKind::Slice { mutable, .. } => *mutable,
            _ => false,
        })
    }

    /// Whether a value of the type stores a future (inline or in objects it owns).
    pub fn stores_futures(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| matches!(k, TyKind::Future(_)))
    }

    /// Whether destroying a value of the type destroys heap storage (which needs a lifetime check).
    pub fn needs_check(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| matches!(k, TyKind::Owner { .. } | TyKind::Buffer(_)))
    }

    /// Whether a value of the type stores, outside of read-only owners, a mutable owner `*mut U` or a mutable link
    /// or slice (except links to shared-mutable storage): inline or in the elements of growable arrays. Such a
    /// value cannot be moved or copied out of a frozen place, as it would give write access to what the frozen
    /// value reaches (book: `types/indirection.md`, "Frozen values").
    pub fn stores_mutable_handles(&self, ty: TyId) -> bool {
        fn go(cx: &TyCx, ty: TyId, seen: &mut FxHashSet<TyId>) -> bool {
            if !seen.insert(ty) {
                return false;
            }
            match cx.kind(ty) {
                TyKind::Owner { mutable, .. } => *mutable,
                TyKind::Link { mutable, target } => *mutable && !matches!(cx.kind(*target), TyKind::Sync { .. }),
                TyKind::Slice { mutable, .. } => *mutable,
                TyKind::Buffer(elem) => go(cx, *elem, seen),
                _ => cx.children(ty, false).into_iter().any(|c| go(cx, c, seen)),
            }
        }
        go(self, ty, &mut FxHashSet::default())
    }

    /// Whether `a` and `b` are equal except that owners, links or slices in `b` may be read-only where they are
    /// mutable in `a` (the type checker gives the parts of frozen values their frozen types).
    pub fn same_but_frozen(&self, a: TyId, b: TyId) -> bool {
        if a == b {
            return true;
        }
        match (self.kind(a), self.kind(b)) {
            (TyKind::Owner { mutable: ma, target: x }, TyKind::Owner { mutable: mb, target: y })
            | (TyKind::Link { mutable: ma, target: x }, TyKind::Link { mutable: mb, target: y })
            | (TyKind::Slice { mutable: ma, elem: x }, TyKind::Slice { mutable: mb, elem: y }) => {
                (ma == mb || *ma) && x == y
            }
            (TyKind::Optional(x), TyKind::Optional(y)) => self.same_but_frozen(*x, *y),
            _ => false,
        }
    }

    /// What freezes `place` (book: `types/indirection.md`, "Frozen values"): the last read-only owner, immutable link,
    /// slice or raw pointer dereferenced on its path, or the global it starts at if that is read-only. Freezing is
    /// deep, also through mutable links; only links to shared-mutable storage and mutable raw pointers (`unsafe`)
    /// end it.
    pub fn freezer(&self, locals: &[mir::LocalDecl], place: &Place) -> Option<Freezer> {
        self.freezer_behind(locals, place, 0)
    }

    /// As [`Self::freezer`], but what the first `ignored` projections of `place` (with every dereference explicit) go
    /// through does not freeze it.
    pub fn freezer_behind(&self, locals: &[mir::LocalDecl], place: &Place, ignored: usize) -> Option<Freezer> {
        let p = self.explicit_derefs(locals, place);
        let mut t = PTy::Ty(self.base_ty(locals, &p));
        let mut frozen = p.global.filter(|g| ignored == 0 && self.typed.is_read_only_global(*g)).map(Freezer::Global);
        for (i, proj) in p.projection.iter().enumerate() {
            if let (Projection::Deref, PTy::Ty(ty)) = (proj, t)
                && i >= ignored
            {
                match self.kind(ty) {
                    TyKind::Owner { target, .. } | TyKind::Link { target, .. }
                        if matches!(self.kind(*target), TyKind::Sync { .. }) =>
                    {
                        frozen = None
                    }
                    TyKind::Owner { mutable: false, .. }
                    | TyKind::Link { mutable: false, .. }
                    | TyKind::Slice { mutable: false, .. }
                    | TyKind::Raw { mutable: false, .. } => frozen = Some(Freezer::Handle(ty)),
                    TyKind::Raw { mutable: true, .. } => frozen = None,
                    _ => {}
                }
            }
            t = self.project_ty(t, proj);
        }
        frozen
    }

    /// `the read-only owner `*T``, `the immutable link `&T``, ...: what freezes a place (see [`Self::freezer`]).
    pub fn describe_freezer(&self, freezer: Freezer) -> String {
        let ty = match freezer {
            Freezer::Handle(ty) => ty,
            Freezer::Global(g) => return format!("the read-only global variable `{}`", self.program.def(g).name),
        };
        let what = match self.kind(ty) {
            TyKind::Owner { .. } => "the read-only owner",
            TyKind::Slice { .. } => "the immutable slice",
            TyKind::Raw { .. } => "the immutable raw pointer",
            _ => "the immutable link",
        };
        format!("{what} `{}`", self.ty_str(ty))
    }

    /// Whether destroying a value of the type does nothing but release links: it stores links (inline), but no
    /// owners, growable arrays, futures, and no struct or enum with a destructor. Local variables of such types end
    /// at their last use (D124, `mir_build::last_use`).
    pub fn destroys_only_links(&self, ty: TyId) -> bool {
        self.has_link(ty)
            && !self.reaches(ty, true, &|k| match k {
                TyKind::Owner { .. } | TyKind::Buffer(_) | TyKind::Future(_) => true,
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.typed.destructor(*def).is_some(),
                _ => false,
            })
    }

    /// Whether a value of the type may hold a link (inline or in objects it owns): links, slices, raw pointers,
    /// functions (closures), futures, shared-mutable storage, and unresolved type parameters. A call whose result has
    /// none of these returns no link derived from its arguments (`mir_build::last_use`).
    pub fn may_hold_links(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| {
            matches!(
                k,
                TyKind::Link { .. }
                    | TyKind::Slice { .. }
                    | TyKind::Raw { .. }
                    | TyKind::Fn(_)
                    | TyKind::Future(_)
                    | TyKind::Sync { .. }
                    | TyKind::Param { .. }
            )
        })
    }

    /// Whether a callee given a value of the type may store a link into storage that outlives the call: the value
    /// holds (inline or in objects it owns) a mutable link, slice or owner, a raw pointer, a function (closure), a
    /// future, shared-mutable storage or an unresolved type parameter. Everything reached through read-only links,
    /// slices and owners is frozen (book: `types/indirection.md`, "Frozen values").
    pub fn may_store_links(&self, ty: TyId) -> bool {
        self.reaches(ty, true, &|k| {
            matches!(k, TyKind::Link { target, .. } if matches!(self.kind(*target), TyKind::Sync { .. }))
                || matches!(
                k,
                TyKind::Link { mutable: true, .. }
                    | TyKind::Slice { mutable: true, .. }
                    | TyKind::Owner { mutable: true, .. }
                    | TyKind::Raw { .. }
                    | TyKind::Fn(_)
                    | TyKind::Future(_)
                    | TyKind::Sync { .. }
                    | TyKind::Param { .. }
            )
        })
    }

    /// Whether a value of the type stores a link (by value, not behind owners).
    pub fn has_link(&self, ty: TyId) -> bool {
        self.reaches(ty, false, &|k| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. }))
    }

    /// Whether a value of the type stores owners: inline, or in the elements of growable arrays stored inline.
    /// Moving such a value changes the ownership parents of the owned objects. An array whose elements store
    /// growable arrays counts as well: its element storage records the root holding its handle (book:
    /// `hbc/ownership-forest.md`, "Ownership parents"), which matters once handles can be stored into it.
    pub fn holds_owners(&self, ty: TyId) -> bool {
        fn go(cx: &TyCx, ty: TyId, seen: &mut FxHashSet<TyId>) -> bool {
            if !seen.insert(ty) {
                return false;
            }
            match cx.kind(ty) {
                TyKind::Owner { .. } => true,
                TyKind::Buffer(elem) => {
                    cx.reaches(*elem, false, &|k| matches!(k, TyKind::Buffer(_))) || go(cx, *elem, seen)
                }
                _ => cx.children(ty, false).into_iter().any(|c| go(cx, c, seen)),
            }
        }
        go(self, ty, &mut FxHashSet::default())
    }

    /// The type of the global `def`, also of one without a value yet ([`Typed::unknown_statics`]).
    pub fn static_ty(&self, def: DefId) -> TyId {
        let known = self.typed.statics.get(&def).map(|(t, _)| *t);
        known.or_else(|| self.typed.unknown_statics.get(&def).copied()).unwrap_or(self.typed.common.error)
    }

    /// Type of the base of a place: its global or its local.
    pub fn base_ty(&self, locals: &[mir::LocalDecl], place: &Place) -> TyId {
        match place.global {
            Some(g) => self.static_ty(g),
            None => locals[place.local.0 as usize].ty,
        }
    }

    pub fn place_ty(&self, locals: &[mir::LocalDecl], place: &Place) -> PTy {
        place.projection.iter().fold(PTy::Ty(self.base_ty(locals, place)), |t, p| self.project_ty(t, p))
    }

    pub fn project_ty(&self, t: PTy, p: &Projection) -> PTy {
        let err = PTy::Ty(self.typed.common.error);
        // field, index and downcast projections dereference links, owners and raw pointers implicitly
        let through_pointer = |ty: TyId| {
            if is_pointer(self.kind(ty)) {
                let d = self.project_ty(t, &Projection::Deref);
                self.project_ty(d, p)
            } else {
                err
            }
        };
        match (p, t) {
            // shared-mutable storage is accessed like its contents (through the binding of a `lock` block)
            (_, PTy::Ty(ty)) if !matches!(p, Projection::Deref) && matches!(self.kind(ty), TyKind::Sync { .. }) => {
                let TyKind::Sync { inner, .. } = self.kind(ty) else { unreachable!() };
                self.project_ty(PTy::Ty(*inner), p)
            }
            (Projection::Field(i), PTy::Ty(ty)) => match self.kind(ty) {
                TyKind::Struct { def, .. } => self
                    .typed
                    .structs
                    .get(def)
                    .and_then(|s| s.fields.get(*i as usize))
                    .map(|f| PTy::Ty(f.ty))
                    .unwrap_or(err),
                _ => through_pointer(ty),
            },
            (Projection::Field(i), PTy::Variant { def, vi }) => self
                .typed
                .enums
                .get(&def)
                .and_then(|e| e.variants.get(vi as usize))
                .and_then(|v| v.fields.get(*i as usize))
                .map(|f| PTy::Ty(*f))
                .unwrap_or(err),
            (Projection::Index(_) | Projection::ConstIndex(_), PTy::Ty(ty)) => match self.kind(ty) {
                TyKind::Array { elem, .. } | TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => PTy::Ty(*elem),
                _ => through_pointer(ty),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PTy::Unsized { elem }) => PTy::Ty(elem),
            (Projection::Deref, PTy::Ty(ty)) => match self.kind(ty) {
                TyKind::Owner { target: t, .. }
                | TyKind::Link { target: t, .. }
                | TyKind::Raw { target: t, .. } => PTy::Ty(*t),
                TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => PTy::Unsized { elem: *elem },
                TyKind::Optional(inner) => self.project_ty(PTy::Ty(*inner), p),
                _ => err,
            },
            (Projection::Payload, PTy::Ty(ty)) => match self.kind(ty) {
                TyKind::Optional(inner) | TyKind::Result { ok: inner, .. } => PTy::Ty(*inner),
                _ => err,
            },
            (Projection::Downcast(vi), PTy::Ty(ty)) => match self.kind(ty) {
                TyKind::Enum { def, .. } => PTy::Variant { def: *def, vi: *vi },
                _ => through_pointer(ty),
            },
            (Projection::ErrorValue, PTy::Ty(ty)) => match self.kind(ty) {
                TyKind::Result { err: error, .. } => PTy::Ty(*error),
                _ => err,
            },
            _ => err,
        }
    }

    pub fn place_ty_id(&self, locals: &[mir::LocalDecl], place: &Place) -> Option<TyId> {
        match self.place_ty(locals, place) {
            PTy::Ty(t) => Some(t),
            _ => None,
        }
    }

    /// The kind of the (sized) type of a place.
    pub fn place_kind(&self, locals: &[mir::LocalDecl], place: &Place) -> Option<&'a TyKind> {
        self.place_ty_id(locals, place).map(|t| self.kind(t))
    }

    /// `(struct, field)` if the last projection of `place` is a field of a struct.
    pub fn struct_field_of(&self, locals: &[mir::LocalDecl], place: &Place) -> Option<(DefId, u32)> {
        let Some(Projection::Field(i)) = place.projection.last() else { return None };
        let mut parent = place.clone();
        parent.projection.pop();
        match self.place_kind(locals, &parent)? {
            TyKind::Struct { def, .. } => Some((*def, *i)),
            _ => None,
        }
    }

    /// Number of leading projections of `place` that keep it inside storage whose state is tracked statically:
    /// fields of structs and targets of owners (book: `hbc/destruction.md`, "Partially moved objects"). The target of an
    /// owner of a `sync` object is not tracked: nothing can be moved out of it but with its owner, and the destruction
    /// must see the whole object to check it before the destructors of its parts run.
    pub fn tracked_prefix_len(&self, locals: &[mir::LocalDecl], place: &Place) -> usize {
        self.tracked_projections(locals[place.local.0 as usize].ty, &place.projection)
    }

    /// [`Self::tracked_prefix_len`] for the place that `projections` lead to from a local of type `ty`.
    pub fn tracked_projections(&self, ty: TyId, projections: &[Projection]) -> usize {
        let mut t = PTy::Ty(ty);
        for (i, p) in projections.iter().enumerate() {
            let tracked = match (p, t) {
                (Projection::Field(_), PTy::Ty(ty)) => matches!(self.kind(ty), TyKind::Struct { .. }),
                (Projection::Deref, PTy::Ty(ty)) => match self.kind(ty) {
                    TyKind::Owner { target, .. } => !matches!(self.kind(*target), TyKind::Sync { .. }),
                    _ => false,
                },
                _ => false,
            };
            if !tracked {
                return i;
            }
            t = self.project_ty(t, p);
        }
        projections.len()
    }

    /// Whether the projection `p` of a place of type `ty` goes through the pointer in it without a `Deref`: a field or
    /// an element of the target of a link, owner or raw pointer, an element of a slice or growable array.
    fn derefs_implicitly(&self, ty: TyId, p: &Projection) -> bool {
        let index = matches!(p, Projection::Index(_) | Projection::ConstIndex(_));
        match self.kind(ty) {
            k if is_pointer(k) => index || matches!(p, Projection::Field(_) | Projection::Downcast(_)),
            TyKind::Slice { .. } | TyKind::Buffer(_) => index,
            _ => false,
        }
    }

    /// Whether the path of `place` dereferences a pointer, explicitly or implicitly (see [`Self::explicit_derefs`]):
    /// its storage then lies outside of its local or global.
    pub fn through_pointer(&self, locals: &[mir::LocalDecl], place: &Place) -> bool {
        if place.has_explicit_deref() {
            return true;
        }
        let mut t = PTy::Ty(self.base_ty(locals, place));
        for p in &place.projection {
            if matches!(t, PTy::Ty(ty) if self.derefs_implicitly(ty, p)) {
                return true;
            }
            t = self.project_ty(t, p);
        }
        false
    }

    /// `place` with every implicit dereference made explicit: field and index projections through links, owners
    /// and raw pointers, and index projections into slices and growable arrays, get a `Deref` before them.
    pub fn explicit_derefs(&self, locals: &[mir::LocalDecl], place: &Place) -> Place {
        let mut out = Place { local: place.local, projection: Vec::new(), global: place.global };
        let mut t = PTy::Ty(self.base_ty(locals, place));
        for p in &place.projection {
            while let PTy::Ty(ty) = t {
                if !self.derefs_implicitly(ty, p) {
                    break;
                }
                out.projection.push(Projection::Deref);
                t = self.project_ty(t, &Projection::Deref);
            }
            out.projection.push(p.clone());
            t = self.project_ty(t, p);
        }
        out
    }

    /// The type of the last link, slice or raw pointer dereferenced (explicitly or implicitly) on the way to `place`,
    /// if any. It decides whether the place is mutable: owners and growable arrays pass on the mutability of the
    /// place holding them (book: `hbc/owners.md`), links decide it themselves.
    pub fn last_link(&self, locals: &[mir::LocalDecl], place: &Place) -> Option<TyId> {
        let p = self.explicit_derefs(locals, place);
        let mut t = PTy::Ty(self.base_ty(locals, &p));
        let mut last = None;
        for proj in &p.projection {
            if let (Projection::Deref, PTy::Ty(ty)) = (proj, t)
                && matches!(self.kind(ty), TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { .. })
            {
                last = Some(ty);
            }
            t = self.project_ty(t, proj);
        }
        last
    }

    /// The place whose storage root is the *ownership container* of `place`: the root that owns an owner stored
    /// at `place` (book: `hbc/ownership-forest.md`, "Ownership parents"). Owners stored in the elements of a growable
    /// array belong to the root holding the array's handle, so element storage is skipped (it is relocated when
    /// the array grows; the handle's root is stable). `None` if the container is a frame (a local variable,
    /// temporary or parameter of this function) or a global: those are ownership roots.
    pub fn ownership_container(&self, locals: &[mir::LocalDecl], place: &Place) -> Option<Place> {
        let mut p = self.explicit_derefs(locals, place);
        loop {
            let k = p.projection.iter().rposition(|x| matches!(x, Projection::Deref))?;
            let handle = Place { local: p.local, projection: p.projection[..k].to_vec(), global: p.global };
            match self.place_kind(locals, &handle) {
                Some(TyKind::Buffer(_)) => p = handle,
                _ => return Some(p),
            }
        }
    }

    /// Whether the storage root containing `place` is the local itself (no dereference on the way), i.e. whether
    /// a link to the place links into the local's frame storage (mirrors the code generator's header decision).
    pub fn root_is_local(&self, locals: &[mir::LocalDecl], place: &Place) -> bool {
        if place.global.is_some() {
            return false;
        }
        let mut t = PTy::Ty(locals[place.local.0 as usize].ty);
        for p in &place.projection {
            match (p, t) {
                (Projection::Deref, _) => return false,
                (Projection::Field(_) | Projection::Index(_) | Projection::ConstIndex(_) | Projection::Downcast(_), PTy::Ty(ty))
                    if is_pointer(self.kind(ty)) || matches!(self.kind(ty), TyKind::Slice { .. } | TyKind::Buffer(_)) =>
                {
                    return false
                }
                (_, PTy::Unsized { .. }) => return false,
                _ => {}
            }
            t = self.project_ty(t, p);
        }
        true
    }

    /// Name of field `i` of a value of type `ty`: a struct, or a link or owner to one.
    fn field_name(&self, ty: TyId, i: u32) -> Option<String> {
        let ty = match self.kind(ty) {
            TyKind::Link { target, .. } | TyKind::Owner { target, .. } => *target,
            _ => ty,
        };
        match self.kind(ty) {
            TyKind::Struct { def, .. } => {
                self.typed.structs.get(def).and_then(|s| s.fields.get(i as usize)).map(|f| f.name.clone())
            }
            _ => None,
        }
    }

    /// Variant `vi` of the enum `def`.
    fn variant(&self, def: DefId, vi: u32) -> Option<&'a VariantSig> {
        self.typed.enums.get(&def)?.variants.get(vi as usize)
    }

    /// Human-readable rendering of a place for instrumentation descriptions and diagnostics.
    pub fn place_desc(&self, locals: &[mir::LocalDecl], place: &Place) -> String {
        let mut s = match place.global {
            Some(g) if (g.0 as usize) < self.program.defs.len() => self.program.def(g).name.clone(),
            Some(g) => format!("global{}", g.0),
            None => match locals[place.local.0 as usize].shown_name() {
                Some(n) => n.to_string(),
                None if place.local == mir::RETURN_PLACE => "the return value".to_string(),
                None => TEMPORARY.to_string(),
            },
        };
        let mut t = PTy::Ty(self.base_ty(locals, place));
        for p in &place.projection {
            match p {
                Projection::Field(i) => {
                    let name = match t {
                        PTy::Ty(ty) => self.field_name(ty, *i),
                        PTy::Variant { def, vi } => {
                            self.variant(def, vi).and_then(|v| v.field_names.get(*i as usize).cloned())
                        }
                        _ => None,
                    };
                    s = format!("{s}.{}", name.unwrap_or_else(|| i.to_string()));
                }
                // the payload of variant `V` reads `e.V.field`
                Projection::Downcast(vi) => {
                    let variant = match t {
                        PTy::Ty(ty) => match self.kind(ty) {
                            TyKind::Enum { def, .. } => self.variant(*def, *vi).map(|v| v.name.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    s = format!("{s}.{}", variant.unwrap_or_else(|| vi.to_string()));
                }
                // dereferences are implicit in source syntax for field accesses; `*` is kept only at the end
                Projection::Deref => {}
                Projection::Index(_) => s.push_str("[..]"),
                Projection::ConstIndex(i) => s = format!("{s}[{i}]"),
                // the success value of a fallible result is implicit
                Projection::Payload if matches!(t, PTy::Ty(ty) if matches!(self.kind(ty), TyKind::Result { .. })) => {}
                // the payload of an optional is unwrapped with `?!`
                Projection::Payload => s.push_str("?!"),
                Projection::ErrorValue => s.push_str(".error"),
            }
            t = self.project_ty(t, p);
        }
        if matches!(place.projection.last(), Some(Projection::Deref)) {
            s = format!("*{s}");
        }
        s
    }

    /// A reference to `place` for messages: `` `head.next` ``, or for a place in a temporary of `body` where its
    /// value goes: "the new `Node[i32]` in `head.next`" for a value moved into a new object that is stored in
    /// `head.next`, "the argument of the call to `max`", "`prev` of" it for a field; "a temporary value" if its
    /// value goes nowhere the program names.
    pub fn place_ref_in(&self, body: &mir::Body, place: &Place) -> String {
        self.temp_place_ref(&Temporaries::Scan(body), place)
    }

    /// [`Self::place_ref_in`] with the questions about the temporaries of the body answered by `temps`.
    pub fn temp_place_ref(&self, temps: &Temporaries, place: &Place) -> String {
        let body = temps.body();
        let decl = &body.locals[place.local.0 as usize];
        if place.global.is_some() || decl.shown_name().is_some() || place.local == mir::RETURN_PLACE {
            return format!("`{}`", self.place_desc(&body.locals, place));
        }
        if let Some(text) = self.sequence_ref(body, place) {
            return format!("`{text}`");
        }
        let whole = self
            .temp_destination(temps, place.local)
            .or_else(|| {
                let callee = self.call_argument(temps, place.local)?;
                Some(format!("the argument of the call to {callee}"))
            })
            .unwrap_or_else(|| TEMPORARY_VALUE.to_string());
        temporary_ref(&self.place_desc(&body.locals, place), &whole).unwrap_or(whole)
    }

    /// The place as the program writes it if it lies in the sequence that a loop holds: `rows[1]`, `rows[1][..]` for an
    /// element.
    pub fn sequence_ref(&self, body: &mir::Body, place: &Place) -> Option<String> {
        let sequence = body.loop_sequences.get(&place.local).filter(|_| place.global.is_none())?;
        let desc = self.place_desc(&body.locals, place);
        let path = desc.strip_prefix('*').unwrap_or(&desc).strip_prefix(TEMPORARY)?;
        Some(format!("{sequence}{path}"))
    }

    /// A reference to `place` for messages written before the body is complete: `` `head.next` ``, or "a temporary
    /// value" (`` `x` of a temporary value`` for a field) for a place in a temporary.
    pub fn place_ref(&self, locals: &[mir::LocalDecl], place: &Place) -> String {
        let desc = self.place_desc(locals, place);
        temporary_ref(&desc, TEMPORARY_VALUE).unwrap_or_else(|| format!("`{desc}`"))
    }

    /// What the whole temporary `t` is passed to as an argument of a call in the body: "`max`", "a function pointer"
    /// for an indirect call, or "the task" for a task start (which captures it).
    pub fn call_argument(&self, temps: &Temporaries, t: Local) -> Option<String> {
        Some(match temps.callee(t)? {
            mir::Callee::Fn(def) => format!("`{}`", items::item_path(self.program, *def)),
            mir::Callee::Indirect(_) => "a function pointer".to_string(),
            mir::Callee::Spawn(_) => "the task".to_string(),
            mir::Callee::Intrinsic { .. } => unreachable!("calls of intrinsics take no temporaries for messages"),
        })
    }

    /// The link the temporary `t` of the body holds, for messages: "to `x`" for `t = &x`, "`l`" for a copy of the
    /// named link `l`.
    pub fn held_link(&self, temps: &Temporaries, t: Local) -> Option<String> {
        let body = temps.body();
        let named = |p: &Place| p.global.is_some() || body.locals[p.local.0 as usize].written_name().is_some();
        temps.assignments(t).find_map(|rv| match rv {
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => {
                Some(format!("to {}", self.temp_place_ref(temps, place)))
            }
            Rvalue::Use(Operand::Copy(p)) if named(p) => Some(format!("`{}`", self.place_desc(&body.locals, p))),
            _ => None,
        })
    }

    /// Where the value of the temporary `t` goes: moved into a new object (followed to the place the owner is stored
    /// in) or into a named place.
    fn temp_destination(&self, temps: &Temporaries, t: Local) -> Option<String> {
        let body = temps.body();
        let mut cur = t;
        let mut new_object: Option<TyId> = None;
        for _ in 0..8 {
            let (dest, rv) = temps.moved_into(cur)?;
            if let Rvalue::New(_) = rv {
                new_object = new_object.or(Some(body.locals[cur.0 as usize].ty));
            }
            let named = dest.global.is_some() || body.locals[dest.local.0 as usize].written_name().is_some();
            if named || dest.local == mir::RETURN_PLACE {
                let at = self.place_desc(&body.locals, dest);
                return Some(match new_object {
                    Some(ty) => format!("the new `{}` in `{at}`", self.ty_str(ty)),
                    None => format!("`{at}`"),
                });
            }
            if !dest.projection.is_empty() {
                break;
            }
            cur = dest.local;
        }
        new_object.map(|ty| format!("the new `{}`", self.ty_str(ty)))
    }
}

/// What the messages about the temporaries of a body ask: the call a whole local is passed to, the assignments to
/// it and the assignment that moves it. `Scan` searches the body for each question (for a few messages), `Index`
/// answers from tables built in one pass over it (for messages about many temporaries); the answers are the same.
pub(crate) enum Temporaries<'b> {
    Scan(&'b mir::Body),
    Index(TempIndex<'b>),
}

/// The tables of [`Temporaries::Index`], by local.
pub(crate) struct TempIndex<'b> {
    body: &'b mir::Body,
    /// the callee of the first call (in block order) that is no intrinsic and takes the whole local as argument
    callee: Vec<Option<&'b mir::Callee>>,
    /// the right-hand sides of the assignments to the whole local, in order
    assigned: Vec<Vec<&'b Rvalue>>,
    /// the first assignment that moves the whole local as an operand: its destination and right-hand side
    moved_into: Vec<Option<(&'b Place, &'b Rvalue)>>,
}

impl<'b> Temporaries<'b> {
    /// The tables for the questions about `body`.
    pub fn index(body: &'b mir::Body) -> Temporaries<'b> {
        let n = body.locals.len();
        let (callee, assigned, moved_into) = (vec![None; n], vec![Vec::new(); n], vec![None; n]);
        let mut index = TempIndex { body, callee, assigned, moved_into };
        let whole = |p: &Place| p.whole_local().map(|l| l.0 as usize);
        for bb in &body.blocks {
            for st in &bb.statements {
                let mir::StatementKind::Assign(dest, rv) = &st.kind else { continue };
                if let Some(d) = whole(dest) {
                    index.assigned[d].push(rv);
                }
                let moved = rv.operands().into_iter().filter_map(|o| match o {
                    Operand::Move(p) => whole(p),
                    _ => None,
                });
                for t in moved {
                    index.moved_into[t].get_or_insert((dest, rv));
                }
            }
            if let mir::TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind
                && !matches!(callee, mir::Callee::Intrinsic { .. })
            {
                for t in args.iter().filter_map(|a| a.place().and_then(whole)) {
                    index.callee[t].get_or_insert(callee);
                }
            }
        }
        Temporaries::Index(index)
    }

    fn body(&self) -> &'b mir::Body {
        match self {
            Temporaries::Scan(body) => body,
            Temporaries::Index(index) => index.body,
        }
    }

    /// The callee of the first call that is no intrinsic and takes the whole local `t` as argument.
    fn callee(&self, t: Local) -> Option<&'b mir::Callee> {
        match self {
            Temporaries::Scan(body) => body.blocks.iter().find_map(|b| {
                let mir::TerminatorKind::Call { callee, args, .. } = &b.terminator.kind else { return None };
                let intrinsic = matches!(callee, mir::Callee::Intrinsic { .. });
                (!intrinsic && args.iter().any(|a| is_whole_local(a, t))).then_some(callee)
            }),
            Temporaries::Index(index) => index.callee[t.0 as usize],
        }
    }

    /// The right-hand sides of the assignments to the whole local `t`, in order.
    fn assignments(&self, t: Local) -> Box<dyn Iterator<Item = &'b Rvalue> + '_> {
        match self {
            Temporaries::Scan(body) => Box::new(body.blocks.iter().flat_map(|b| &b.statements).filter_map(move |st| {
                let mir::StatementKind::Assign(dest, rv) = &st.kind else { return None };
                (dest.whole_local() == Some(t)).then_some(rv)
            })),
            Temporaries::Index(index) => Box::new(index.assigned[t.0 as usize].iter().copied()),
        }
    }

    /// The assignment that moves the whole temporary `t` (as an operand of its right-hand side): its destination and
    /// right-hand side.
    fn moved_into(&self, t: Local) -> Option<(&'b Place, &'b Rvalue)> {
        match self {
            Temporaries::Scan(body) => body.blocks.iter().flat_map(|b| &b.statements).find_map(|st| match &st.kind {
                mir::StatementKind::Assign(dest, rv) if rv.operands().iter().any(|o| is_moved_whole(o, t)) => {
                    Some((dest, rv))
                }
                _ => None,
            }),
            Temporaries::Index(index) => index.moved_into[t.0 as usize],
        }
    }
}

/// How [`TyCx::place_desc`] names a temporary (which [`TyCx::place_ref_in`] replaces by where its value goes).
const TEMPORARY: &str = "a temporary";

/// How [`TyCx::place_ref_in`] names a temporary whose value goes nowhere the program names.
pub(super) const TEMPORARY_VALUE: &str = "a temporary value";

/// The description `desc` of a place in a temporary (by [`TyCx::place_desc`]) with the temporary named `whole`:
/// `whole` itself, or "`next` of `whole`" for a field; `None` if `desc` is no place in a temporary.
fn temporary_ref(desc: &str, whole: &str) -> Option<String> {
    let path = desc.strip_prefix('*').unwrap_or(desc).strip_prefix(TEMPORARY)?.trim_start_matches('.');
    Some(match path {
        "" => whole.to_string(),
        path => format!("`{path}` of {whole}"),
    })
}

/// Whether `o` moves the whole local `t`.
fn is_moved_whole(o: &Operand, t: Local) -> bool {
    matches!(o, Operand::Move(p) if p.whole_local() == Some(t))
}

/// Whether `o` is the whole local `t` (copied or moved).
fn is_whole_local(o: &Operand, t: Local) -> bool {
    o.place().and_then(Place::whole_local) == Some(t)
}

#[cfg(test)]
mod tests {
    use super::temporary_ref;

    #[test]
    fn places_in_temporaries_are_named_by_their_whole() {
        let whole = "the argument of the call to `max`";
        assert_eq!(temporary_ref("a temporary", whole).as_deref(), Some(whole));
        assert_eq!(temporary_ref("*a temporary", whole).as_deref(), Some(whole));
        assert_eq!(temporary_ref("a temporary.prev", "the new `Node`").as_deref(), Some("`prev` of the new `Node`"));
        assert_eq!(temporary_ref("curr.next", whole), None);
    }
}
