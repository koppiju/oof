//! Variant ids (D228): the numbering of the variants of plain enums, and the lookup of variants by name in enum
//! set types (`U::Variant` through a set alias `use A | B as U`). Set types themselves are in `enum_sets.rs`.

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::passes::resolver::Binding;

/// The result of looking up a variant by a path through a set alias or a union enum (`AppErr::Denied`).
pub(super) enum SetAliasLookup {
    /// the prefix of the path does not name a set alias or union enum
    NotASetAlias,
    /// the variant and the set it was named through
    Found(DefId, TyId),
    /// the set has no variant of that name (the message says so)
    Unknown(String),
    /// the set has several variants of that name, of different enums
    Ambiguous(Vec<DefId>),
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
            self.types.intern(TyKind::EnumSet(EnumSetTy::of(vec![e])));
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

    /// The variant named by `Set::V` where `Set` is an alias of an enum set type (`use A | B as U`, D228) or a union
    /// enum (`enum X = A | B`, D234). Paths through an enum are resolved by the resolver.
    pub(super) fn set_alias_variant(&mut self, path: &ast::Path) -> SetAliasLookup {
        let Some((last, prefix)) = path.segments.split_last() else { return SetAliasLookup::NotASetAlias };
        if prefix.is_empty() {
            return SetAliasLookup::NotASetAlias;
        }
        let prefix_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let set = match self.lookup_path(&prefix_path) {
            Some(Binding::Def(d)) if matches!(self.program.def(d).kind, DefKind::TypeAlias | DefKind::UnionEnum) => {
                match self.alias_ty(d) {
                    t if matches!(self.kind_of(t), TyKind::EnumSet(_)) => t,
                    _ => return SetAliasLookup::NotASetAlias,
                }
            }
            _ => return SetAliasLookup::NotASetAlias,
        };
        let set_name = path_str(&prefix_path);
        match self.variants_named(set, &last.name).as_slice() {
            [id] => SetAliasLookup::Found(*id, set),
            [] => {
                let what = if self.union_enum_of(set).is_some() { "enum" } else { "enum set" };
                SetAliasLookup::Unknown(format!("the {what} `{set_name}` has no variant `{}`", last.name))
            }
            ids => SetAliasLookup::Ambiguous(ids.to_vec()),
        }
    }

    /// The variant named by a path through a set alias or union enum in an expression or pattern, with the type of
    /// the value it names: the union enum (`X::V` is a value of `X`, D234), else the variant's own enum. `Ok(None)` if
    /// the path names something else; `Err` after reporting an invalid path through a set alias or union enum
    /// (written at `span`, after `prefix`: `oof::` in `oof::X::V`).
    pub(super) fn variant_by_path(
        &mut self,
        path: &ast::Path,
        prefix: &str,
        span: Span,
    ) -> Result<Option<(DefId, TyId)>, ()> {
        if self.lookup_path(path).is_some() {
            return Ok(None);
        }
        match self.set_alias_variant(path) {
            SetAliasLookup::Found(d, set) if self.union_enum_of(set).is_some() => Ok(Some((d, set))),
            SetAliasLookup::Found(d, _) => Ok(Some((d, self.variant_ty(d)))),
            SetAliasLookup::NotASetAlias => Ok(None),
            SetAliasLookup::Unknown(msg) => {
                let d = self.err(span, msg).hint(format!("name the variant through its enum: `{prefix}Enum::Variant`"));
                self.emit(d);
                Err(())
            }
            SetAliasLookup::Ambiguous(ids) => {
                let name = &path.segments[path.segments.len() - 1].name;
                self.report_ambiguous_variant(&format!("{prefix}{}", path_str(path)), name, &ids, prefix, span);
                Err(())
            }
        }
    }

    /// Reports the variant name `written` (`name` alone, or through a set) at `span`, which names each of the
    /// variants `ids` of different enums: each is written through its enum (after `prefix`, e.g. `oof::`).
    pub(super) fn report_ambiguous_variant(
        &mut self,
        written: &str,
        name: &str,
        ids: &[DefId],
        prefix: &str,
        span: Span,
    ) {
        let names: Vec<String> = ids.iter().map(|d| format!("`{prefix}{}`", self.variant_str(*d))).collect();
        let msg = format!("`{written}` is ambiguous: write one of {}", names.join(", "));
        let mut d = self.err(span, msg);
        for id in ids {
            let full = self.variant_str(*id);
            d = d.with_label(self.def_label(*id, format!("`{full}` is declared here")));
        }
        let d = d
            .note(format!("several enums of the type declare a variant `{name}`; the name alone does not tell which"))
            .hint("qualify the variant with its enum");
        self.emit(d);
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
