//! Variant ids (D228): the numbering of the variants of plain enums, and the lookup of variants by name in enum
//! set types (`U::Variant` through a set alias `use A | B as U`). Set types themselves are in `enum_sets.rs`.

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::passes::resolver::Binding;

/// The result of looking up a variant by a path through a set alias (`AppErr::Denied`).
pub(super) enum SetAliasLookup {
    /// the prefix of the path does not name a set alias
    NotASetAlias,
    Found(DefId),
    /// the set has no variant of that name, or several (the message says which)
    Invalid(String),
}

impl<'p> Checker<'p> {
    /// Numbers the variants of the plain enums of the program (their variant ids, D228) and interns the set type of
    /// each plain enum: the type of its variant id as the error of a failed call (`Types::error_word`).
    pub(super) fn number_variants(&mut self) {
        let numbered = |c: &Self, d: DefId, kind: DefKind| {
            kind == DefKind::Variant && c.program.def(d).parent.is_some_and(|e| c.is_plain_enum_item(e))
        };
        self.variant_ids.ids =
            self.program.defs.iter().filter(|(id, d)| numbered(self, *id, d.kind)).map(|(id, _)| id).collect();
        let plain: Vec<DefId> = self.enum_items.keys().copied().filter(|e| self.is_plain_enum_item(*e)).collect();
        for e in plain {
            self.types.intern(TyKind::EnumSet(EnumSetTy(vec![e])));
        }
    }

    /// Whether the enum declaration `def` is *plain*: not generic and none of its variants has a payload. Its
    /// variants have variant ids, and it implements `Fmt` without `@impl(Fmt)` (D228).
    pub(super) fn is_plain_enum_item(&self, def: DefId) -> bool {
        self.enum_items.get(&def).is_some_and(|(_, _, e)| {
            e.generics.is_empty() && e.variants.iter().all(|v| matches!(v.kind, ast::VariantKind::Unit { .. }))
        })
    }

    /// The variants of the enum set type `set` named `name` (every numbered variant of that name if `set` is no
    /// set type).
    pub(super) fn variants_named(&mut self, set: TyId, name: &str) -> Vec<DefId> {
        let candidates: Vec<DefId> = match self.set_variants(set) {
            Some(ids) => ids.into_iter().collect(),
            None => self.variant_ids.ids.clone(),
        };
        candidates.into_iter().filter(|d| self.program.def(*d).name == name).collect()
    }

    /// The variant named by `Set::V` where `Set` is an alias of an enum set type (`use A | B as U`, D228). Paths
    /// through an enum are resolved by the resolver.
    pub(super) fn set_alias_variant(&mut self, path: &ast::Path) -> SetAliasLookup {
        let Some((last, prefix)) = path.segments.split_last() else { return SetAliasLookup::NotASetAlias };
        if prefix.is_empty() {
            return SetAliasLookup::NotASetAlias;
        }
        let prefix_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let set = match self.lookup_path(&prefix_path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::TypeAlias => match self.alias_ty(d) {
                t if matches!(self.kind_of(t), TyKind::EnumSet(EnumSetTy(_))) => t,
                _ => return SetAliasLookup::NotASetAlias,
            },
            _ => return SetAliasLookup::NotASetAlias,
        };
        let set_name = path_str(&prefix_path);
        match self.variants_named(set, &last.name).as_slice() {
            [id] => SetAliasLookup::Found(*id),
            [] => SetAliasLookup::Invalid(format!("the enum set `{}` has no variant `{}`", set_name, last.name)),
            ids => {
                let names: Vec<String> = ids.iter().map(|d| format!("`{}`", self.variant_str(*d))).collect();
                SetAliasLookup::Invalid(format!(
                    "`{}` is ambiguous in the enum set `{}`: write one of {}",
                    path_str(path),
                    set_name,
                    names.join(", ")
                ))
            }
        }
    }

    /// The variant named by a path through a set alias in an expression or pattern. `Ok(None)` if the path names
    /// something else; `Err(msg)` for an invalid path through a set alias.
    pub(super) fn variant_by_path(&mut self, path: &ast::Path) -> Result<Option<DefId>, String> {
        match self.lookup_path(path) {
            Some(_) => Ok(None),
            None => match self.set_alias_variant(path) {
                SetAliasLookup::Found(d) => Ok(Some(d)),
                SetAliasLookup::Invalid(msg) => Err(msg),
                SetAliasLookup::NotASetAlias => Ok(None),
            },
        }
    }

    /// Reports that the variant `id` (named at `span`) is not in the enum set type `set` (`what` describes the set).
    pub(super) fn report_id_not_in_set(&mut self, id: DefId, set: TyId, what: &str, span: Span) {
        let (id, set) = (self.variant_str(id), self.ty_str(set));
        let clause = if what.is_empty() { None } else { self.error_clause_label() };
        let d = self
            .err(span, format!("`{}` is not a variant of `{}`{}", id, set, what))
            .with_label_opt(clause)
            .hint(format!("add the enum of `{id}` to the error type `{set}`, or handle the error here"));
        self.emit(d);
    }
}
