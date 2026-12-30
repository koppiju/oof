//! Variants named without their enum in expressions (D120, `docs/language-reference/src/items/enums.md`): where the
//! expected type is an enum (or an optional of one), a single name that is one of its variants names that variant,
//! `OK(x)` for a `Result[u32, u8]`. A name that is also an item in scope is ambiguous; a variant name without an
//! expected enum cannot be resolved. Patterns name the variants of the matched enum (D116, `patterns.rs`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;
use crate::utils::diag::Fix;

/// An error has been reported (the caller produces an error expression).
pub(super) struct Reported;

impl Checker<'_> {
    /// What the path of a value or callee names, with variants of the expected enum named by their bare names and an
    /// expected nested type by the last part of its name. An ambiguous name is reported here and taken as the
    /// variant if its type is known, so that checking continues; `Err` after reporting any other name that cannot be
    /// resolved.
    pub(super) fn value_path(&mut self, path: &ast::Path, ex: Expect) -> Result<Option<Binding>, Reported> {
        let scoped = self.lookup_expected_path(path, ex.naming_ty());
        let [segment] = path.segments.as_slice() else { return Ok(scoped) };
        let expected = ex.naming_ty().and_then(|t| self.expected_variant(segment, t));
        match (scoped, expected) {
            (Some(Binding::Def(d)), Some(v)) if d == v => Ok(Some(Binding::Def(v))),
            (Some(other), Some(v)) => {
                self.ambiguous_variant(segment, &other, v);
                match ex {
                    // the type arguments of the enum are to come from the variant, which is not known
                    Expect::Names(_) => Err(Reported),
                    _ => Ok(Some(Binding::Def(v))),
                }
            }
            (None, Some(v)) => Ok(Some(Binding::Def(v))),
            (None, None) if self.variant_without_enum(segment) => Err(Reported),
            (scoped, None) => Ok(scoped),
        }
    }

    /// The variant named `name` of the enum that the expected type `ty` is (or holds as an optional); a name that
    /// several members of a union enum declare is reported as ambiguous.
    fn expected_variant(&mut self, name: &ast::Ident, ty: TyId) -> Option<DefId> {
        let ty = self.resolve(ty);
        let ty = match self.kind_of(ty) {
            TyKind::Optional(inner) => inner,
            _ => ty,
        };
        self.report_ambiguous_bare_variant(ty, &name.name, name.span);
        self.enum_variant_named(ty, &name.name)
    }

    /// The expectation for a value of an enum: an expected optional `?E` expects an `E` inside (`?E o = V(..)`
    /// wraps the variant), so that the type arguments of `E` come from it.
    pub(super) fn enum_expectation(&mut self, ex: Expect) -> Expect {
        let Some(ty) = ex.ty() else { return ex };
        let ty = self.resolve(ty);
        match self.kind_of(ty) {
            TyKind::Optional(inner) if matches!(self.kind_of(inner), TyKind::Enum { .. }) => match ex {
                Expect::Coerce(_) => Expect::Coerce(inner),
                _ => Expect::Hint(inner),
            },
            _ => ex,
        }
    }

    /// The path `Enum::Variant` of the variant `v`.
    fn qualified_variant(&self, v: DefId) -> String {
        let d = self.program.def(v);
        let parent = d.parent.map(|p| self.program.def(p).name.as_str()).unwrap_or_default();
        format!("{parent}::{}", d.name)
    }

    /// Reports the name `segment`, which is both the item `other` in scope and the variant `v` of the expected enum.
    fn ambiguous_variant(&mut self, segment: &ast::Ident, other: &Binding, v: DefId) {
        let (name, variant) = (&segment.name, self.qualified_variant(v));
        let mut d = self
            .err(segment.span, format!("`{name}` is ambiguous: it names an item in scope and the variant `{variant}`"))
            .with_label(self.def_label(v, format!("the variant `{variant}` is declared here")))
            .note("a variant of the expected enum may be named without its enum only if no other item has that name");
        let other_def = match other {
            Binding::Def(d) => Some(*d),
            Binding::Fns(fs) => fs.first().copied(),
            Binding::Module(_) => None,
        };
        if let Some(o) = other_def {
            d = d.with_label(self.def_label(o, format!("`{name}` is also declared here")));
        }
        d = d.fix(Fix::replace(format!("write `{variant}` for the variant"), segment.span, variant.clone()));
        match other_def.filter(|o| self.program.def(*o).kind == DefKind::Variant) {
            Some(o) => {
                let q = self.qualified_variant(o);
                d = d.fix(Fix::replace(format!("write `{q}` for the other variant"), segment.span, q));
            }
            None => d = d.note(format!("to mean the other item here, give it another name: `{name}` alone cannot name it where a value of the enum is expected")),
        }
        self.emit(d);
    }

    /// Reports the name `segment`, which is not in scope, if it is a variant of enums visible here (but no enum is
    /// expected, so it cannot tell which); returns whether it did.
    fn variant_without_enum(&mut self, segment: &ast::Ident) -> bool {
        let mut candidates: Vec<DefId> = self
            .enums
            .iter()
            .filter(|(e, _)| self.program.lookup(self.module, &self.program.def(**e).name) == Some(Binding::Def(**e)))
            .flat_map(|(_, sig)| sig.variants.iter().map(|v| v.def))
            .filter(|v| self.program.def(*v).name == segment.name)
            .collect();
        candidates.sort();
        if candidates.is_empty() {
            return false;
        }
        let name = &segment.name;
        let mut d = self
            .err(segment.span, format!("cannot tell which enum `{name}` belongs to"))
            .note("a variant may be named without its enum only where a value of that enum is expected (a typed \
                   declaration, an argument, a returned value, ..)");
        for v in &candidates {
            let q = self.qualified_variant(*v);
            d = d.with_label(self.def_label(*v, format!("`{q}` is declared here")));
            d = d.fix(Fix::replace(format!("write `{q}`"), segment.span, q));
        }
        self.emit(d);
        true
    }
}
