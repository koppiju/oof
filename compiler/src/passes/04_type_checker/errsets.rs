//! Error sets (`docs/language-reference/src/items/errsets.md`): the contents of the declared sets and the numbering of the error
//! ids (phase 2), error set types and their subset relation, error set clauses, and the lookup of error ids by name.

use std::collections::{BTreeMap, BTreeSet};

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{ErrsetTy, TyId, TyKind};
use crate::passes::resolver::{Binding, Program};

/// What a name in an error set position (clause, union operand, type) refers to.
enum ErrsetRef {
    /// the predeclared `all`
    All,
    /// the predeclared `empty`
    Empty,
    /// a declared error set
    Named(DefId),
}

impl ErrsetRef {
    /// The error set named by a path whose binding in the current module is `binding`: a declared error set (also
    /// through a type alias), or the predeclared `all` and `empty` if the name is not declared otherwise. `None` if it names something else.
    fn of(path: &ast::Path, binding: Option<&Binding>, program: &Program) -> Option<ErrsetRef> {
        match (binding, path.segments.as_slice()) {
            (Some(Binding::Def(d)), _) if program.def(*d).kind == DefKind::Errset => Some(ErrsetRef::Named(*d)),
            // an alias of an error set (`pub use fs::FsErr as FsErr`) stands for it
            (Some(Binding::Def(d)), _) if program.def(*d).kind == DefKind::TypeAlias => match program.named_target(*d) {
                Some(Binding::Def(t)) if program.def(t).kind == DefKind::Errset => Some(ErrsetRef::Named(t)),
                _ => None,
            },
            (None, [name]) if name.name == "all" => Some(ErrsetRef::All),
            (None, [name]) if name.name == "empty" => Some(ErrsetRef::Empty),
            _ => None,
        }
    }

    fn ty(self) -> ErrsetTy {
        match self {
            ErrsetRef::All => ErrsetTy::All,
            ErrsetRef::Empty => ErrsetTy::Union(vec![]),
            ErrsetRef::Named(d) => ErrsetTy::Union(vec![d]),
        }
    }
}

/// The result of looking up an error id by a path through a union (`AppErr::DENIED`).
pub(super) enum UnionIdLookup {
    /// the prefix of the path does not name a union error set
    NotAUnion,
    Found(DefId),
    /// the union has no id of that name, or several (the message says which)
    Invalid(String),
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations (phase 2)
    // --------------------------------------------------------------------------------------------

    /// Numbers the error ids and payload-free enum variants of the program (their variant ids, D228) and computes
    /// the ids of every declared error set, reporting the rules of `docs/language-reference/src/items/errsets.md#rules`.
    pub(super) fn errset_sigs(&mut self) {
        let numbered = |c: &Self, d: DefId, kind: DefKind| match kind {
            DefKind::ErrorId => true,
            DefKind::Variant => c.program.def(d).parent.is_some_and(|e| c.is_plain_enum_item(e)),
            _ => false,
        };
        self.variant_ids.ids =
            self.program.defs.iter().filter(|(id, d)| numbered(self, *id, d.kind)).map(|(id, _)| id).collect();
        let defs: Vec<DefId> = self.errset_items.keys().copied().collect();
        for def in defs {
            self.errset_contents(def, &mut Vec::new());
        }
    }

    /// The error ids of the declared set `def`; `visiting` holds the unions whose contents are being computed (to
    /// detect cycles).
    fn errset_contents(&mut self, def: DefId, visiting: &mut Vec<DefId>) -> BTreeSet<DefId> {
        if let Some(ids) = self.variant_ids.sets.get(&def) {
            return ids.clone();
        }
        let Some(&(module, item, e)) = self.errset_items.get(&def) else { return BTreeSet::new() };
        self.enter_module(module);
        if visiting.contains(&def) {
            self.error_because(
                e.name.span,
                format!("the error set `{}` contains itself", e.name.name),
                "a union of error sets is the set of the error ids of its operands, which must not lead back to it",
                "remove the operand that leads back to the set",
            );
            return BTreeSet::new();
        }
        visiting.push(def);
        let ids = match &e.body {
            ast::ErrsetBody::Enumeration(names) => self.enumeration_ids(def, names, &e.name.name),
            ast::ErrsetBody::Union(operands) => {
                let mut ids = BTreeSet::new();
                for op in operands {
                    self.enter_module(module);
                    let Some(d) = self.union_operand(op) else { continue };
                    if item.is_pub && !self.program.def(d).is_pub {
                        let msg = format!(
                            "the public error set `{}` cannot contain the private error set `{}`",
                            e.name.name,
                            path_str(op)
                        );
                        let label = self.def_label(d, format!("`{}` is declared here without `pub`", path_str(op)));
                        let diag = self
                            .err(op.span, msg)
                            .with_label(label)
                            .note("other modules could not name the error ids of the private set")
                            .hint(format!("declare `{}` `pub`", path_str(op)));
                        self.emit(diag
                        );
                    }
                    ids.extend(self.errset_contents(d, visiting));
                }
                ids
            }
        };
        visiting.pop();
        self.variant_ids.sets.insert(def, ids.clone());
        ids
    }

    /// Whether the enum declaration `def` is *plain*: not generic and none of its variants has a payload. Its
    /// variants have variant ids, and it implements `Fmt` without `@impl(Fmt)` (D228).
    pub(super) fn is_plain_enum_item(&self, def: DefId) -> bool {
        self.enum_items.get(&def).is_some_and(|(_, _, e)| {
            e.generics.is_empty() && e.variants.iter().all(|v| matches!(v.kind, ast::VariantKind::Unit { .. }))
        })
    }

    /// The ids declared by an enumeration, which must be at least one and unique.
    fn enumeration_ids(&mut self, def: DefId, names: &[ast::Ident], set: &str) -> BTreeSet<DefId> {
        if names.is_empty() {
            self.error_hint(
                self.program.def(def).span,
                format!("the error set `{}` needs at least one error id", set),
                format!("list its error ids: `errset {set} {{ A, B }}`, or use the built-in `empty`"),
            );
        }
        let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
        for n in names {
            if let Some(first) = seen.insert(n.name.as_str(), n.span) {
                let d = self
                    .err(n.span, format!("the error id `{}` is declared twice in `{}`", n.name, set))
                    .local_label(first, format!("`{}` is first declared here", n.name))
                    .hint("remove one of them");
                self.emit(d);
            }
        }
        self.program.children(def).iter().copied().collect()
    }

    /// The error set named by an operand of a union; `all` and `empty` are not allowed there.
    fn union_operand(&mut self, path: &ast::Path) -> Option<DefId> {
        match self.errset_ref(path)? {
            ErrsetRef::Named(d) => Some(d),
            ErrsetRef::All | ErrsetRef::Empty => {
                self.error_because(
                    path.span,
                    format!("`{}` cannot be an operand of an error set union", path_str(path)),
                    "`all` absorbs every other set, and `empty` has no effect",
                    "remove the operand (or use `all` on its own)",
                );
                None
            }
        }
    }

    /// Resolves a reference to an error set in the current module; reports paths that name something else.
    fn errset_ref(&mut self, path: &ast::Path) -> Option<ErrsetRef> {
        let binding = self.lookup_path(path);
        if let Some(r) = ErrsetRef::of(path, binding.as_ref(), self.program) {
            return Some(r);
        }
        let name = path_str(path);
        let d = match binding {
            Some(_) => self.err(path.span, format!("`{}` is not an error set", name)).hint("name an error set"),
            None => {
                let last = &path.segments[path.segments.len() - 1].name;
                let d = self.err(path.span, format!("cannot find error set `{}` in this scope", name));
                self.unknown_name_hint(d, last, "declare the error set with `errset`, or import its module with `use`")
            }
        };
        self.emit(d);
        None
    }

    // --------------------------------------------------------------------------------------------
    // error set types
    // --------------------------------------------------------------------------------------------

    /// The error set type of a clause `!E1 | E2` (`docs/language-reference/src/items/functions.md#error-set-clause`); `None` if the
    /// clause is absent or denotes `empty` (the function cannot fail).
    pub(super) fn lower_errset_clause(&mut self, paths: &[ast::Path]) -> Option<TyId> {
        let mut sets = Vec::new();
        let mut all = false;
        for p in paths {
            match self.errset_ref(p) {
                Some(ErrsetRef::All) => all = true,
                Some(ErrsetRef::Named(d)) => sets.push(d),
                Some(ErrsetRef::Empty) | None => {}
            }
        }
        sets.sort();
        sets.dedup();
        let set = match (all, sets.is_empty()) {
            (true, _) => ErrsetTy::All,
            (false, true) => return None,
            (false, false) => ErrsetTy::Union(sets),
        };
        Some(self.types.intern(TyKind::Errset(set)))
    }

    /// The error set type named by a type path whose binding is `binding` (`None`: the name is not declared, which
    /// leaves the predeclared `all` and `empty`).
    pub(super) fn errset_type_of(&mut self, path: &ast::Path, binding: Option<&Binding>) -> Option<TyId> {
        let set = ErrsetRef::of(path, binding, self.program)?.ty();
        Some(self.types.intern(TyKind::Errset(set)))
    }

    /// The type of the outcome of a call that returns `value` and can fail with `errset`: `Fallible` if it can fail.
    pub(super) fn fallible_ty(&mut self, value: TyId, errset: Option<TyId>) -> TyId {
        match errset {
            Some(errset) => self.types.intern(TyKind::Fallible { value, errset }),
            None => value,
        }
    }

    /// The type of the values of an error id: its enumeration.
    pub(super) fn error_id_ty(&mut self, id: DefId) -> TyId {
        let set = self.program.def(id).parent.expect("an error id belongs to an enumeration");
        self.types.intern(TyKind::Errset(ErrsetTy::Union(vec![set])))
    }

    /// The error ids of an error set type; `None` for `all` (and for types that are no error sets).
    pub(super) fn errset_ids(&mut self, ty: TyId) -> Option<BTreeSet<DefId>> {
        match self.kind_of(ty) {
            TyKind::Errset(ErrsetTy::Union(sets)) => {
                Some(sets.iter().flat_map(|s| self.variant_ids.sets.get(s).cloned().unwrap_or_default()).collect())
            }
            _ => None,
        }
    }

    /// Whether every error id of the error set type `a` is an id of `b` (`docs/language-reference/src/items/errsets.md#set-semantics`).
    pub(super) fn errset_subset(&mut self, a: TyId, b: TyId) -> bool {
        if matches!(self.kind_of(b), TyKind::Errset(ErrsetTy::All)) {
            return true;
        }
        match (self.errset_ids(a), self.errset_ids(b)) {
            (Some(x), Some(y)) => x.is_subset(&y),
            _ => false,
        }
    }

    /// Whether a value of type `ty` is written by the name of its error id or variant (`NOT_FOUND`; `{e:#}`:
    /// `IoErr::NOT_FOUND`) and padded like a string: a value of an error set type, or of a plain enum with the `Fmt`
    /// the compiler provides (D228).
    pub(super) fn writes_variant_name(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Errset(_) => true,
            TyKind::Enum { def, .. } => self.derived_fmt.contains(&def) && self.has_variant_ids(def),
            _ => false,
        }
    }

    /// Whether the variants of the enum `def` have variant ids (D228).
    pub(super) fn has_variant_ids(&self, def: DefId) -> bool {
        let first = self.program.children(def).first();
        first.is_some_and(|v| self.variant_ids.ids.binary_search(v).is_ok())
    }

    /// `Set::ID` of an error id.
    pub(super) fn error_id_str(&self, id: DefId) -> String {
        let d = self.program.def(id);
        let set = d.parent.map(|p| self.program.def(p).name.as_str()).unwrap_or("?");
        format!("{}::{}", set, d.name)
    }

    // --------------------------------------------------------------------------------------------
    // error ids by name
    // --------------------------------------------------------------------------------------------

    /// The error ids of the error set type `set` named `name` (every id of that name for `all`).
    pub(super) fn ids_named(&mut self, set: TyId, name: &str) -> Vec<DefId> {
        let candidates: Vec<DefId> = match self.errset_ids(set) {
            Some(ids) => ids.into_iter().collect(),
            None => self.variant_ids.ids.clone(),
        };
        candidates.into_iter().filter(|d| self.program.def(*d).name == name).collect()
    }

    /// The error id named by `Set::ID` where `Set` is a union (`docs/language-reference/src/items/errsets.md#error-ids`). Paths
    /// through an enumeration are resolved by the resolver.
    pub(super) fn union_error_id(&mut self, path: &ast::Path) -> UnionIdLookup {
        let Some((last, prefix)) = path.segments.split_last() else { return UnionIdLookup::NotAUnion };
        if prefix.is_empty() {
            return UnionIdLookup::NotAUnion;
        }
        let prefix_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let union = match self.lookup_path(&prefix_path) {
            Some(Binding::Def(d)) if self.program.errset_unions.contains_key(&d) => d,
            _ => return UnionIdLookup::NotAUnion,
        };
        let set = self.types.intern(TyKind::Errset(ErrsetTy::Union(vec![union])));
        let set_name = path_str(&prefix_path);
        match self.ids_named(set, &last.name).as_slice() {
            [id] => UnionIdLookup::Found(*id),
            [] => UnionIdLookup::Invalid(format!("the error set `{}` has no error id `{}`", set_name, last.name)),
            ids => {
                let names: Vec<String> = ids.iter().map(|d| format!("`{}`", self.error_id_str(*d))).collect();
                UnionIdLookup::Invalid(format!(
                    "`{}` is ambiguous in the union `{}`: write one of {}",
                    path_str(path),
                    set_name,
                    names.join(", ")
                ))
            }
        }
    }

    /// The error id named by a path in an expression or pattern: through its enumeration or through a union.
    /// `Ok(None)` if the path names something else; `Err(msg)` for an invalid path through a union.
    pub(super) fn error_id_by_path(&mut self, path: &ast::Path) -> Result<Option<DefId>, String> {
        match self.lookup_path(path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::ErrorId => Ok(Some(d)),
            Some(_) => Ok(None),
            None => match self.union_error_id(path) {
                UnionIdLookup::Found(d) => Ok(Some(d)),
                UnionIdLookup::Invalid(msg) => Err(msg),
                UnionIdLookup::NotAUnion => Ok(None),
            },
        }
    }

    /// Reports that error id `id` (named at `span`) is not in the error set type `set` (`what` describes the set).
    pub(super) fn report_id_not_in_set(&mut self, id: DefId, set: TyId, what: &str, span: Span) {
        let (id, set) = (self.error_id_str(id), self.ty_str(set));
        let clause = if what.is_empty() { None } else { self.errset_clause_label() };
        let d = self
            .err(span, format!("`{}` is not an error id of `{}`{}", id, set, what))
            .with_label_opt(clause)
            .hint(format!("add `{id}` to the error set `{set}`, or handle the error here"));
        self.emit(d);
    }
}
