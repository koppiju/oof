//! Enum set types (D228, `docs/language-reference/src/items/enums.md#enum-sets`): `A | B` and `A & B` over enums,
//! their contents and subset relation, and the error types of fallible functions.
//!
//! A set type is a set of *atoms* (`EnumSetTy`): enums that are not generic. Its values are the variants of its atoms;
//! a set of enums without payloads represents each by its variant id, so widening a set to a superset changes nothing
//! at run time. A set of a single enum is that enum: `A | A` is `A`, whose values keep
//! the enum's own representation (its discriminant); it converts to a set containing it by its variant id.

use std::collections::BTreeSet;

use super::{Checker, path_str};
use super::types::primitive;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::passes::resolver::Binding;

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // set types
    // --------------------------------------------------------------------------------------------

    /// The type `lhs op rhs` (written at `span`): the union or intersection of two enum set types.
    pub(super) fn lower_set_op(&mut self, op: ast::SetOp, lhs: &ast::Type, rhs: &ast::Type, span: Span) -> TyId {
        let (l, r) = (self.lower_ty(lhs), self.lower_ty(rhs));
        // one error for the operator: the second operand is checked once the first is fine
        let Some(a) = self.set_operand(l, lhs, op) else { return self.common.error };
        let Some(b) = self.set_operand(r, rhs, op) else { return self.common.error };
        let atoms = match op {
            ast::SetOp::Union => a.into_iter().chain(b).collect(),
            ast::SetOp::Intersection => {
                let common = self.atom_members(&a).intersection(&self.atom_members(&b)).copied().collect();
                let atoms = self.owners_of(&common);
                if atoms.is_empty() {
                    let (ls, rs) = (self.ty_str(l), self.ty_str(r));
                    let d = self
                        .err(span, format!("`{ls} & {rs}` has no values: the sets have no variant in common"))
                        .local_label(lhs.span, format!("the variants of `{ls}`"))
                        .local_label(rhs.span, format!("the variants of `{rs}`"))
                        .note("`A & B` contains the variants that are in both `A` and `B`; a variant belongs to one enum")
                        .hint("intersect sets that share an enum, e.g. `(A | B) & (B | C)` is `B`");
                    self.emit(d);
                    return self.common.error;
                }
                atoms
            }
        };
        self.set_of_atoms(atoms)
    }

    /// The atoms of an operand of type `ty` (written as `written`) of the set operator `op`; `None` after reporting
    /// that it is no enum set type.
    pub(super) fn set_operand(&mut self, ty: TyId, written: &ast::Type, op: ast::SetOp) -> Option<Vec<DefId>> {
        let sym = op.symbol();
        let ts = self.ty_str(ty);
        let (msg, why, hint) = match self.kind_of(ty) {
            TyKind::EnumSet(EnumSetTy { atoms, .. }) if !atoms.is_empty() => return Some(atoms),
            _ if let Some(atom) = self.as_atom(ty) => return Some(vec![atom]),
            TyKind::Error => return None,
            TyKind::Enum { args, .. } if args.is_empty() => (
                format!("the linear enum `{ts}` cannot be an operand of `{sym}` yet"),
                "a value of a set is only its variant: nothing could use up the linear value".to_string(),
                "match the values of the enum on their own".to_string(),
            ),
            TyKind::Enum { .. } => (
                format!("the generic enum `{ts}` cannot be an operand of `{sym}` yet"),
                "the variants of a generic enum have no fixed numbering in the program".to_string(),
                "declare an enum without type parameters".to_string(),
            ),
            _ if op == ast::SetOp::Union => (
                format!("`|` combines enums here, found `{ts}`"),
                "`A | B` is a set of the variants of enums; unions of other types are error types only (D249)"
                    .to_string(),
                format!("use the union as an error type (`!{ts} | ..`, `Result[T, {ts} | ..]`), or wrap the value in \
                         a variant of an enum"),
            ),
            _ => (
                format!("`{sym}` combines enums, found `{ts}`"),
                format!("`A {sym} B` is a set of the variants of enums"),
                "name an enum, or wrap the value in a variant of one".to_string(),
            ),
        };
        let d = self.err(written.span, msg).note(why).hint(hint);
        self.emit(d);
        None
    }

    /// The set type of the `atoms` (in any order, possibly repeated): a single enum is the enum type itself.
    pub(super) fn set_of_atoms(&mut self, mut atoms: Vec<DefId>) -> TyId {
        atoms.sort();
        atoms.dedup();
        match atoms.as_slice() {
            [def] => self.types.intern(TyKind::Enum { def: *def, args: vec![] }),
            _ => self.types.intern(TyKind::EnumSet(EnumSetTy::of(atoms))),
        }
    }

    /// The variants of the `atoms`.
    fn atom_members(&self, atoms: &[DefId]) -> BTreeSet<DefId> {
        atoms.iter().flat_map(|a| self.members_of_atom(*a)).collect()
    }

    /// The variants of the enum `atom`.
    fn members_of_atom(&self, atom: DefId) -> BTreeSet<DefId> {
        self.program.children(atom).iter().copied().collect()
    }

    /// The enum that `ty` is, if it can be an atom of a set: it has no type parameters and is not linear. A value of a set
    /// may be only a variant id (D228), which nothing could consume as a value of its enum. In an error union, a linear enum
    /// is one of the `values`. Sets are lowered before all destructors are known, so the declaration decides.
    pub(super) fn as_atom(&mut self, ty: TyId) -> Option<DefId> {
        match self.kind_of(ty) {
            TyKind::Enum { def, args } if args.is_empty() && !self.is_linear_decl(ty) => Some(def),
            _ => None,
        }
    }

    /// The atoms that declare the `members`: their enums and enumerations (a union of whole atoms has these as its
    /// atoms).
    fn owners_of(&self, members: &BTreeSet<DefId>) -> Vec<DefId> {
        members.iter().filter_map(|m| self.program.def(*m).parent).collect::<BTreeSet<_>>().into_iter().collect()
    }

    /// Whether values of type `ty` are variants with variant ids: an enum set type, or an enum without payloads
    /// that is not generic.
    pub(super) fn is_set_like(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::EnumSet(_) => true,
            TyKind::Enum { def, .. } => self.has_variant_ids(def),
            _ => false,
        }
    }

    /// The variant with a variant id that `path` names (`Enum::Variant`) where a value of type `expected` is expected.
    pub(super) fn numbered_variant(&mut self, path: &ast::Path, expected: Option<TyId>) -> Option<DefId> {
        match self.lookup_expected_path(path, expected)? {
            Binding::Def(d) if self.variant_ids.ids.binary_search(&d).is_ok() => Some(d),
            _ => None,
        }
    }

    /// Whether the variants of the enum `def` have variant ids (D228).
    pub(super) fn has_variant_ids(&self, def: DefId) -> bool {
        let first = self.program.children(def).first();
        first.is_some_and(|v| self.variant_ids.ids.binary_search(v).is_ok())
    }

    /// Whether `ty` is an enum set type with an enum with payloads or a destructor among its atoms, or an error union with members
    /// that are no enums (D249): its values are held as values of their members (monomorphization makes the set an
    /// enum with one variant per member), not as variant ids (D228).
    pub(in crate::passes::type_checker) fn set_holds_values(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::EnumSet(set) => set.holds_values(|a| self.needs_value_in_sets(a)),
            _ => false,
        }
    }

    /// The name of a member of the set `ty` whose values are more than a variant: an enum with payloads or a type that
    /// is no enum. `None` if the set holds no values.
    pub(super) fn value_member(&mut self, ty: TyId) -> Option<String> {
        let atom = self.set_atoms(ty).into_iter().find(|a| self.needs_value_in_sets(*a));
        match atom {
            Some(a) => Some(self.program.def(a).name.clone()),
            None => self.set_values(ty).first().copied().map(|v| self.ty_str(v)),
        }
    }

    /// Whether errors of type `ty` are held as values (not as variant ids in the error word): every error type but
    /// enum sets of enums without payloads and such enums themselves (D228).
    pub(in crate::passes::type_checker) fn holds_error_values(&mut self, ty: TyId) -> bool {
        !self.is_set_like(ty) || self.set_holds_values(ty)
    }

    /// The atoms of the enum set type `ty` (empty for other types).
    pub(in crate::passes::type_checker) fn set_atoms(&mut self, ty: TyId) -> Vec<DefId> {
        match self.kind_of(ty) {
            TyKind::EnumSet(EnumSetTy { atoms, .. }) => atoms,
            _ => Vec::new(),
        }
    }

    /// The smallest set type that both set-like types `a` and `b` convert to: the set of their atoms, where an enum
    /// is its own single atom (the common type of `a == b`).
    pub(super) fn set_join(&mut self, a: TyId, b: TyId) -> TyId {
        // a union enum is kept where the other operand converts into it (D234)
        if self.set_subset(a, b) {
            return b;
        }
        if self.set_subset(b, a) {
            return a;
        }
        let mut atoms = Vec::new();
        let mut values = Vec::new();
        for ty in [a, b] {
            match self.kind_of(ty) {
                TyKind::Enum { .. } => match self.as_atom(ty) {
                    Some(atom) => atoms.push(atom),
                    None => values.push(ty),
                },
                _ => {
                    atoms.extend(self.set_atoms(ty));
                    values.extend(self.set_values(ty));
                }
            }
        }
        self.union_of(atoms, values)
    }

    /// Whether a value of type `ty` is written by the name of its variant (`NotFound`; `{e:#}`:
    /// `FsErr::NotFound`) and padded like a string: a value of an enum set type, or of an enum without payloads
    /// with the `Fmt` the compiler provides (D228).
    pub(super) fn writes_variant_name(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::EnumSet(set) => !self.set_holds_values(ty) && set.atoms.iter().all(|a| self.derived_fmt.contains(a)),
            TyKind::Enum { def, .. } => self.derived_fmt.contains(&def) && self.has_variant_ids(def),
            _ => false,
        }
    }

    /// The variants of a set-like type (an enum set type or an enum with variant ids, or an enum with payloads);
    /// `None` for other types.
    pub(super) fn set_variants(&mut self, ty: TyId) -> Option<BTreeSet<DefId>> {
        match self.kind_of(ty) {
            TyKind::EnumSet(EnumSetTy { atoms, .. }) => Some(self.atom_members(&atoms)),
            TyKind::Enum { def, .. } if self.has_variant_ids(def) => Some(self.members_of_atom(def)),
            // an enum with payloads, as a member of sets that hold values
            TyKind::Enum { def, args } if args.is_empty() && self.is_sum_type(def) => Some(self.members_of_atom(def)),
            _ => None,
        }
    }

    /// Whether a value of the set-like type `a` converts into `b`
    /// (`docs/language-reference/src/items/enums.md#enum-sets`): every variant of `a` is one of `b`, and if `a` is a
    /// union enum, `b` is not one of its members (D234).
    /// For error unions (D249), the members of `a` that are no enums must be members of `b` too.
    pub(super) fn set_subset(&mut self, a: TyId, b: TyId) -> bool {
        match (self.set_variants(a), self.set_variants(b)) {
            (Some(x), Some(y)) => {
                let values_of_b = self.set_values(b);
                x.is_subset(&y)
                    && self.set_values(a).iter().all(|v| values_of_b.contains(v))
                    && self.union_converts(a, b)
            }
            _ => false,
        }
    }

    /// Whether the nominal types allow converting `a` into `b` (D234): a union enum converts into itself, into the
    /// union enums it is a member of and into enum set types; every other set-like type into any type with its
    /// variants.
    fn union_converts(&mut self, a: TyId, b: TyId) -> bool {
        let Some(union) = self.union_enum_of(a) else { return true };
        match self.kind_of(b) {
            TyKind::EnumSet(EnumSetTy { nominal: Some(target), .. }) => self.union_contains(target, union),
            TyKind::EnumSet(_) => true,
            _ => false,
        }
    }

    /// The type of the values of the variant `id`: its enum.
    pub(super) fn variant_ty(&mut self, id: DefId) -> TyId {
        let owner = self.program.def(id).parent.expect("a variant belongs to an enum");
        self.set_of_atoms(vec![owner])
    }

    /// `Enum::Variant` of the variant `id`.
    pub(super) fn variant_str(&self, id: DefId) -> String {
        let d = self.program.def(id);
        let set = d.parent.map(|p| self.program.def(p).name.as_str()).unwrap_or("?");
        format!("{}::{}", set, d.name)
    }

    // --------------------------------------------------------------------------------------------
    // error types of fallible functions
    // --------------------------------------------------------------------------------------------

    /// The error type of a function after `!` (`docs/language-reference/src/items/functions.md#error-clause`):
    /// any type (D228) that stores no links (not yet supported), or an error union of such types (D249). `None` if the clause is absent or denotes a set
    /// without variants (the function cannot fail), or after an error.
    pub(super) fn lower_error_type(&mut self, clause: Option<&ast::Type>) -> Option<TyId> {
        let t = clause?;
        if let ast::TypeKind::Path { path, .. } = &t.kind
            && self.unknown_error_type(path)
        {
            return None;
        }
        let ty = match &t.kind {
            ast::TypeKind::SetOp { op: ast::SetOp::Union, .. } => self.lower_error_union(t),
            ast::TypeKind::InferredErrors => {
                self.report_inferred_errors_here(t.span, "in a function type");
                return None;
            }
            _ => self.lower_ty(t),
        };
        match self.kind_of(ty) {
            TyKind::EnumSet(EnumSetTy { atoms, values, .. }) if atoms.is_empty() && values.is_empty() => None,
            TyKind::Error => None,
            _ if self.is_set_like(ty) => Some(ty),
            _ => self.check_error_value_type(ty, t.span).then_some(ty),
        }
    }

    /// Whether `ty` can be an error type held as a value (D228): not `u0` or `never`, and (for now) without links or
    /// slices, so that an error never outlives what it links. Reports why not.
    pub(super) fn check_error_value_type(&mut self, ty: TyId, span: Span) -> bool {
        let ts = self.ty_str(ty);
        let (why, hint) = if matches!(self.kind_of(ty), TyKind::Unit | TyKind::Never) {
            ("an error must be a value that tells what went wrong", "name an enum, a struct or text, e.g. `![char]`")
        } else if let Some(link) = self.link_in(ty, &mut Vec::new()) {
            let ls = self.ty_str(link);
            let d = self
                .err(span, format!("`{ts}` cannot be the error type of a function yet: it holds the link `{ls}`"))
                .note("an error leaves the function that raised it; error values that hold links are not supported yet")
                .hint("store owned data in the error, e.g. `[char]` instead of `[]char`");
            self.emit(d);
            return false;
        } else {
            return true;
        };
        let d = self.err(span, format!("`{ts}` cannot be the error type of a function")).note(why).hint(hint);
        self.emit(d);
        false
    }

    /// A link or slice type stored anywhere in a value of type `ty`: inline, behind owners, in growable arrays and in
    /// the fields and payloads of structs and enums. `visiting` holds the types being visited.
    fn link_in(&mut self, ty: TyId, visiting: &mut Vec<TyId>) -> Option<TyId> {
        if visiting.contains(&ty) {
            return None;
        }
        visiting.push(ty);
        let parts: Vec<TyId> = match self.kind_of(ty) {
            TyKind::Link { .. } | TyKind::Slice { .. } => return Some(ty),
            TyKind::Optional(t) | TyKind::Array { elem: t, .. } | TyKind::Buffer(t) | TyKind::Owner { target: t, .. } => {
                vec![t]
            }
            TyKind::Tuple(elems) => elems.to_vec(),
            TyKind::Struct { def, args } => {
                let fields: Vec<TyId> = self.structs.get(&def).iter().flat_map(|s| s.fields.iter().map(|f| f.ty)).collect();
                fields.into_iter().map(|f| self.types.subst(f, &args)).collect()
            }
            TyKind::Enum { def, args } => {
                let variants = self.enums.get(&def).into_iter().flat_map(|e| e.variants.iter());
                let payloads: Vec<TyId> = variants.flat_map(|v| v.fields.iter().copied()).collect();
                payloads.into_iter().map(|f| self.types.subst(f, &args)).collect()
            }
            _ => return None,
        };
        parts.into_iter().find_map(|p| self.link_in(p, visiting))
    }

    /// Whether an error of type `from` may leave as an error of type `to` (forwarded, raised, or converted with a
    /// function or result): the same type, or a subset of an enum set type.
    pub(super) fn error_fits(&mut self, from: TyId, to: TyId) -> bool {
        // a set holding values needs its values wrapped (`Coercion::EnumToSet`, `SetWiden`): converted, not fitting
        self.resolve(from) == self.resolve(to) || (self.set_subset(from, to) && !self.set_holds_values(to))
    }

    /// Whether the outcomes of two functions that fail with errors of types `a` and `b` store them in the same way
    /// (`Types::same_error_storage`, before monomorphization): both types are the same or have the same members, or
    /// neither holds values. Two types whose storage may only turn out to be the same for some type arguments count
    /// as different.
    pub(super) fn errors_stored_alike(&mut self, a: TyId, b: TyId) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));
        if a == b || (!self.holds_error_values(a) && !self.holds_error_values(b)) {
            return true;
        }
        match (self.kind_of(a), self.kind_of(b)) {
            (TyKind::EnumSet(x), TyKind::EnumSet(y)) => x.atoms == y.atoms && x.values == y.values,
            _ => false,
        }
    }

    /// Whether an error of type `from` converts to the error type `to` by a built-in conversion: it fits, or it is
    /// an enum whose variants the set or union enum `to`, which holds values, contains (`Coercion::EnumToSet`).
    pub(super) fn error_widens(&mut self, from: TyId, to: TyId) -> bool {
        let enum_to_set = matches!(self.kind_of(from), TyKind::Enum { .. }) && matches!(self.kind_of(to), TyKind::EnumSet(_));
        self.error_fits(from, to) || (enum_to_set && self.set_subset(from, to))
    }

    /// The value type and error type of a function returning `ret` with the error clause `clause` (D228):
    /// `Result[T, E] f()` is the same signature as `T f() !E`, so a returned `Result[T, E]` is split into `T` and
    /// the error type `E` (which must be an error type as after `!`). A function cannot have both.
    pub(super) fn lower_return(&mut self, ret: &ast::Type, clause: Option<&ast::Type>) -> (TyId, Option<TyId>) {
        let ast::TypeKind::Path { path, args } = &ret.kind else {
            return (self.lower_ty(ret), self.lower_error_type(clause));
        };
        let is_result = matches!(self.lookup_path(path), Some(Binding::Def(d)) if Some(d) == self.lang.result);
        if !is_result {
            return (self.lower_ty(ret), self.lower_error_type(clause));
        }
        let [ok, err] = args.as_slice() else {
            let d = self
                .err(ret.span, format!("`Result` takes two type arguments, found {}", args.len()))
                .note("`Result[T, E]` holds a value of type `T` or an error of type `E`")
                .hint("write `Result[T, E]`, or `T f() !E`");
            self.emit(d);
            return (self.common.error, None);
        };
        if let Some(c) = clause {
            let d = self
                .err(c.span, "a function returning `Result[T, E]` cannot have an error clause as well")
                .local_label(ret.span, "the error type is given here")
                .note("`Result[T, E] f()` is the same as `T f() !E`")
                .hint("remove the error clause, or return `T` with it");
            self.emit(d);
        }
        (self.lower_ty(ok), self.lower_error_type(Some(err)))
    }

    /// Reports a clause `!Name` whose name is not declared (as an unknown error type); whether it did.
    fn unknown_error_type(&mut self, path: &ast::Path) -> bool {
        let is_type = |name: &str| primitive(name).is_some() || name == "Self";
        let declared = self.lookup_path(path).is_some()
            || matches!(path.segments.as_slice(), [n] if is_type(&n.name) || self.lookup_param(&n.name).is_some());
        if !declared {
            self.report_unknown_error_type(path);
        }
        !declared
    }

    /// Reports the unknown error type `path`; the removed predeclared sets `all` and `empty` (D228) get a hint what
    /// to write instead.
    fn report_unknown_error_type(&mut self, path: &ast::Path) {
        let name = path_str(path);
        let d = self.err(path.span, format!("cannot find the error type `{name}` in this scope"));
        let d = match name.as_str() {
            "all" => d
                .note("the predeclared error set `all` was removed: error types are ordinary types")
                .hint("name the error types the function forwards (`!A | B`), or let a type parameter stand for them"),
            "empty" => d
                .note("the predeclared error set `empty` was removed")
                .hint("remove the error clause: a function without one cannot fail"),
            _ => {
                let otherwise = "declare the error type, e.g. `@copy enum E(A, B)`, or import it with `use`";
                self.unknown_name_hint(d, path, otherwise)
            }
        };
        self.emit(d);
    }

    /// The type of the outcome of a call that returns `value` and can fail with `error_ty`: `Result` if it can fail.
    pub(super) fn fallible_ty(&mut self, value: TyId, error_ty: Option<TyId>) -> TyId {
        match error_ty {
            Some(err) => self.types.intern(TyKind::Result { ok: value, err }),
            None => value,
        }
    }
}
