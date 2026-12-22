//! Error sets (`docs/language-reference/src/items/errsets.md`): the numbering of the error ids and enum variants
//! (variant ids, phase 2), the declared sets as sugar for enums and set aliases (D228) with their contents and rules,
//! the names of error sets as types, and the lookup of error ids by name. Set types themselves are in `enum_sets.rs`.

use std::collections::{BTreeMap, BTreeSet};

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::{EnumSig, VariantSig};
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::passes::resolver::{Binding, Program};
use crate::utils::diag::{Diag, Edit, Fix};

/// What a name in an error set position (clause, union operand, type) refers to.
pub(super) enum ErrsetRef {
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
            (Some(Binding::Def(d)), _) if program.is_errset(*d) => Some(ErrsetRef::Named(*d)),
            // an alias of an error set (`pub use fs::FsErr as FsErr`) stands for it
            (Some(Binding::Def(d)), _) if program.def(*d).kind == DefKind::TypeAlias => match program.named_target(*d) {
                Some(Binding::Def(t)) if program.is_errset(t) => Some(ErrsetRef::Named(t)),
                _ => None,
            },
            (None, [name]) if name.name == "all" => Some(ErrsetRef::All),
            (None, [name]) if name.name == "empty" => Some(ErrsetRef::Empty),
            _ => None,
        }
    }

    fn ty(self) -> EnumSetTy {
        match self {
            ErrsetRef::All => EnumSetTy::All,
            ErrsetRef::Empty => EnumSetTy::Union(vec![]),
            ErrsetRef::Named(d) => EnumSetTy::Union(vec![d]),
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

    /// Numbers the error ids and payload-free enum variants of the program (their variant ids, D228), declares the
    /// enums of the error set enumerations and computes the ids of every declared error set, reporting the rules of
    /// `docs/language-reference/src/items/errsets.md#rules`.
    ///
    /// `errset` is sugar (D228): an enumeration `errset E(A, B)` declares the `@copy` enum `E(A, B)`, and a union
    /// `errset U = E | F` the type alias of their set. The name of either denotes a set type: a value of `E` is a
    /// variant id like a value of `E | F`, so error values keep the representation of error ids.
    pub(super) fn errset_sigs(&mut self) {
        let numbered = |c: &Self, d: DefId, kind: DefKind| {
            kind == DefKind::Variant
                && (c.program.is_error_id(d) || c.program.def(d).parent.is_some_and(|e| c.is_plain_enum_item(e)))
        };
        self.variant_ids.ids =
            self.program.defs.iter().filter(|(id, d)| numbered(self, *id, d.kind)).map(|(id, _)| id).collect();
        // the set of each such enum: the type of its variant id as the error of a failed call (`Types::error_word`)
        let plain: Vec<DefId> = self.enum_items.keys().copied().filter(|e| self.is_plain_enum_item(*e)).collect();
        for e in plain {
            self.types.intern(TyKind::EnumSet(EnumSetTy::Union(vec![e])));
        }
        let defs: Vec<DefId> = self.errset_items.keys().copied().collect();
        for &def in &defs {
            self.errset_contents(def, &mut Vec::new());
            self.errset_enum_sig(def);
            self.warn_errset_deprecated(def);
        }
        // a union is a type alias of the set it names
        for def in defs.into_iter().filter(|d| self.program.errset_unions.contains_key(d)) {
            let set = self.types.intern(TyKind::EnumSet(EnumSetTy::Union(vec![def])));
            self.alias_tys.insert(def, set);
        }
    }

    /// The deprecation warning of the predeclared `all` or `empty` named by `path` (D228: they are removed).
    fn warn_builtin_set_deprecated(&mut self, path: &ast::Path) {
        let name = path_str(path);
        let hint = match name.as_str() {
            "empty" => "remove the error clause: a function without one cannot fail",
            _ => "name the error types the function forwards, or let a type parameter stand for them: `!E`",
        };
        let d = Diag::warning(self.module, path.span, format!("`{name}` is deprecated and will be removed"))
            .note("error types are ordinary types now (D228); there is no built-in set of all or of no errors")
            .hint(hint);
        self.diags.push(d);
    }

    /// The deprecation warning of the error set declaration `def` (D228): an enumeration is written as a copy enum,
    /// a union as a set alias; the fix rewrites the declaration.
    fn warn_errset_deprecated(&mut self, def: DefId) {
        let Some(&(module, item, e)) = self.errset_items.get(&def) else { return };
        let source = &self.program.module(module).source;
        // the keyword `errset` (and `pub`) before the name
        let Some(keyword) = source[..e.name.span.lo].rfind("errset") else { return };
        let keyword = Span::new(keyword, keyword + "errset".len());
        let name = &e.name.name;
        let (title, edits) = match &e.body {
            ast::ErrsetBody::Enumeration(_) => {
                // `pub errset` becomes `@copy pub enum`
                let public = item.is_pub.then(|| source[..keyword.lo].rfind("pub")).flatten();
                let start = public.unwrap_or(keyword.lo);
                let text = if public.is_some() { "@copy pub enum" } else { "@copy enum" };
                let edits = vec![Edit { span: Span::new(start, keyword.hi), text: text.into() }];
                (format!("declare `{name}` as `@copy enum {name}(..)`"), edits)
            }
            ast::ErrsetBody::Union(paths) => {
                let operands: Vec<String> = paths.iter().map(path_str).collect();
                let end = paths.last().map_or(e.name.span.hi, |p| p.span.hi);
                let text = format!("use {} as {name}", operands.join(" | "));
                let edit = Edit { span: Span::new(keyword.lo, end), text };
                (format!("declare `{name}` as `use .. as {name}`"), vec![edit])
            }
        };
        let msg = format!("`errset` is deprecated: declare `{name}` as an enum or set alias");
        let d = Diag::warning(module, keyword, msg)
            .note("errors are ordinary enum values now (D228); a union of error sets is an alias of an enum set type")
            .fix(Fix { title, edits });
        self.diags.push(d);
    }

    /// The signature of the enum declared by the error set enumeration `def` (nothing for a union): a copy enum
    /// without payloads whose discriminants are the positions of its error ids.
    fn errset_enum_sig(&mut self, def: DefId) {
        if !self.program.errset_enums.contains(&def) {
            return;
        }
        let ids = self.program.children(def).to_vec();
        let variants = (0..).zip(&ids).map(|(i, id)| VariantSig {
            def: *id,
            name: self.program.def(*id).name.clone(),
            fields: vec![],
            field_names: vec![],
            discriminant: i,
        });
        let variants: Vec<VariantSig> = variants.collect();
        let repr = match ids.len() {
            n if n <= 1 << 8 => self.common.u8,
            n if n <= 1 << 16 => self.common.u16,
            _ => self.common.u32,
        };
        self.enums.insert(def, EnumSig { variants, repr, is_copy: true, destructor: None });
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
    pub(super) fn errset_ref(&mut self, path: &ast::Path) -> Option<ErrsetRef> {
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

    /// The error set type named by a type path whose binding is `binding` (`None`: the name is not declared, which
    /// leaves the predeclared `all` and `empty`).
    pub(super) fn errset_type_of(&mut self, path: &ast::Path, binding: Option<&Binding>) -> Option<TyId> {
        let r = ErrsetRef::of(path, binding, self.program)?;
        if matches!(r, ErrsetRef::All | ErrsetRef::Empty) {
            self.warn_builtin_set_deprecated(path);
        }
        let set = r.ty();
        Some(self.types.intern(TyKind::EnumSet(set)))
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

    /// The error id or variant named by `Set::ID` where `Set` is a union of error sets
    /// (`docs/language-reference/src/items/errsets.md#error-ids`) or an alias of an enum set type (`use A | B as U`,
    /// D228). Paths through an enumeration or enum are resolved by the resolver.
    pub(super) fn union_error_id(&mut self, path: &ast::Path) -> UnionIdLookup {
        let Some((last, prefix)) = path.segments.split_last() else { return UnionIdLookup::NotAUnion };
        if prefix.is_empty() {
            return UnionIdLookup::NotAUnion;
        }
        let prefix_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let set = match self.lookup_path(&prefix_path) {
            Some(Binding::Def(d)) if self.program.errset_unions.contains_key(&d) => {
                self.types.intern(TyKind::EnumSet(EnumSetTy::Union(vec![d])))
            }
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::TypeAlias => match self.alias_ty(d) {
                t if matches!(self.kind_of(t), TyKind::EnumSet(EnumSetTy::Union(_))) => t,
                _ => return UnionIdLookup::NotAUnion,
            },
            _ => return UnionIdLookup::NotAUnion,
        };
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
            Some(Binding::Def(d)) if self.program.is_error_id(d) => Ok(Some(d)),
            Some(_) => Ok(None),
            None => match self.union_error_id(path) {
                UnionIdLookup::Found(d) => Ok(Some(d)),
                UnionIdLookup::Invalid(msg) => Err(msg),
                UnionIdLookup::NotAUnion => Ok(None),
            },
        }
    }

    /// Reports that error id or variant `id` (named at `span`) is not in the enum set type `set` (`what` describes
    /// the set).
    pub(super) fn report_id_not_in_set(&mut self, id: DefId, set: TyId, what: &str, span: Span) {
        let noun = if self.program.is_error_id(id) { "an error id" } else { "a variant" };
        let (id, set) = (self.error_id_str(id), self.ty_str(set));
        let clause = if what.is_empty() { None } else { self.errset_clause_label() };
        let d = self
            .err(span, format!("`{}` is not {} of `{}`{}", id, noun, set, what))
            .with_label_opt(clause)
            .hint(format!("add `{id}` to the error set `{set}`, or handle the error here"));
        self.emit(d);
    }
}
