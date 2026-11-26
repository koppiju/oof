//! Affine and linear move types (`docs/language-reference/src/ownership/lifecycle.md#destructors`, D82b).
//!
//! A struct or enum declared without `copy` is a move type. Whether its values may be destroyed implicitly
//! (*affine*) or must be consumed explicitly (*linear*) depends on its destructor:
//!
//! - declared without `@affine` and without a written destructor: the compiler provides an explicit, private,
//!   field-wise destructor (`resolver::destructors`), so the type is linear; that destructor destroys the fields
//!   implicitly, so every field must be affine in the declaring module,
//! - `@affine` without a written destructor: the compiler provides an implicit, public, field-wise destructor, so
//!   every field must be affine everywhere (type parameters are implicitly bounded by `Affine`),
//! - `@affine` with a written destructor: it must be `@implicit pub` (it consumes the fields that are not affine),
//! - a written destructor is explicit unless it is `@implicit`; a private `@implicit` destructor makes the type
//!   affine inside its module only.
//!
//! The marker trait `Affine` holds for the types that are affine everywhere; it cannot be implemented by hand.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Destructor;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// Where the values of a type may be destroyed implicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Affinity {
    /// everywhere: the type is affine
    Everywhere,
    /// only inside this module (a private `@implicit` destructor)
    Module(ModuleId),
    /// nowhere: the type is linear
    Nowhere,
}

impl Affinity {
    pub(super) fn holds_in(self, module: ModuleId) -> bool {
        match self {
            Affinity::Everywhere => true,
            Affinity::Module(m) => m == module,
            Affinity::Nowhere => false,
        }
    }
}

/// A field of a struct or a payload of an enum, for the rules of its type's declaration.
pub(super) struct Member {
    /// "field `x`", "payload 1 of variant `V`"
    pub desc: String,
    pub ty: TyId,
    pub span: Span,
}

impl<'p> Checker<'p> {
    /// The destructor of the struct or enum `def` (written or provided).
    pub(super) fn destructor_of(&self, def: DefId) -> Option<Destructor> {
        match self.structs.get(&def) {
            Some(s) => s.destructor,
            None => self.enums.get(&def).and_then(|e| e.destructor),
        }
    }

    /// Where values of the type may be destroyed implicitly. A type parameter is affine if it is bounded by `Copy`
    /// or `Affine`; a struct or enum is affine as its destructor says (its fields are the destructor's business).
    pub(super) fn affinity(&mut self, ty: TyId) -> Affinity {
        let ty = self.resolve(ty);
        match self.kind_of(ty) {
            TyKind::Promise(_) | TyKind::Raw { own: true, .. } => Affinity::Nowhere,
            TyKind::Param { index, .. } => {
                let bounds = self.generics.params.get(index as usize).map(|p| p.bounds.clone()).unwrap_or_default();
                let affine = [self.lang.copy, self.lang.affine].into_iter().flatten().any(|b| bounds.contains(&b));
                if affine { Affinity::Everywhere } else { Affinity::Nowhere }
            }
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => match self.destructor_of(def) {
                None => Affinity::Everywhere,
                Some(d) if !d.implicit => Affinity::Nowhere,
                Some(d) if self.program.def(d.def).is_pub => Affinity::Everywhere,
                Some(_) => Affinity::Module(self.program.def(def).module),
            },
            TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Optional(t)
            | TyKind::Smu(t)
            | TyKind::Array { elem: t, .. }
            | TyKind::Fallible { value: t, .. } => self.affinity(t),
            _ => Affinity::Everywhere,
        }
    }

    /// Whether `ty` implements the marker trait `Affine`: its values may be destroyed implicitly everywhere.
    pub(super) fn is_affine(&mut self, ty: TyId) -> bool {
        self.affinity(ty) == Affinity::Everywhere
    }

    /// The fields of the struct `def` as members.
    pub(super) fn struct_members(&self, def: DefId, s: &ast::StructItem) -> Vec<Member> {
        let sig = &self.structs[&def];
        let members = sig.fields.iter().zip(&s.fields);
        members.map(|(f, ast_f)| Member { desc: format!("field `{}`", f.name), ty: f.ty, span: ast_f.span }).collect()
    }

    /// The payloads of all variants of the enum `def` as members.
    pub(super) fn enum_members(&self, def: DefId, e: &ast::EnumItem) -> Vec<Member> {
        let sig = &self.enums[&def];
        let mut out = Vec::new();
        for (v, ast_v) in sig.variants.iter().zip(&e.variants) {
            let spans: Vec<Span> = match &ast_v.kind {
                ast::VariantKind::Unit { .. } => vec![],
                ast::VariantKind::Tuple(tys) => tys.iter().map(|t| t.span).collect(),
                ast::VariantKind::Record(fs) => fs.iter().map(|f| f.span).collect(),
            };
            for (i, (ty, span)) in v.fields.iter().zip(spans).enumerate() {
                let desc = match v.field_names.get(i) {
                    Some(f) => format!("field `{f}` of variant `{}`", v.name),
                    None => format!("payload {} of variant `{}`", i + 1, v.name),
                };
                out.push(Member { desc, ty: *ty, span });
            }
        }
        out
    }

    /// The rules of the declaration of the struct or enum `def` with the given members: copy types,
    /// `@affine` types and linear types.
    pub(super) fn check_type_kind_rules(&mut self, def: DefId, item: &ast::Item, members: &[Member]) {
        let affine = item.attrs.iter().find(|a| a.name.name == "affine").map(|a| a.span);
        let Some((_, copy)) = self.type_decl(def) else { return };
        match (copy, affine) {
            (Some(copy), _) => self.check_copy_type(def, copy, members, affine),
            (None, Some(attr)) => self.check_affine_type(def, attr, members),
            (None, None) => self.check_provided_destructor(def, members),
        }
    }

    /// An `@affine` type (attribute at `attr`): without a written destructor, every member must be affine; a written
    /// destructor must be `@implicit pub`.
    fn check_affine_type(&mut self, def: DefId, attr: Span, members: &[Member]) {
        let n = self.program.def(def).name.clone();
        let promise = "`@affine` promises that values may be destroyed implicitly everywhere";
        let Some(dtor) = self.destructor_of(def) else {
            let linear = self.members_not_affine(members, None);
            if !linear.is_empty() {
                let names = list(&linear);
                let msg = format!("the `@affine` type `{n}` has members that cannot be destroyed implicitly: {names}");
                let d = self.with_member_labels(Diag::error(self.module, self.program.def(def).span, msg), &linear)
                    .label(self.module, attr, promise)
                    .note("the compiler provides an implicit field-wise destructor only if every member is affine")
                    .note(format!(
                        "hint: write `@implicit pub u0 drop(Self self) {{ .. }}` that consumes {names} (an implicit \
                         destructor can only take optional fields out of `self`: declare them `?T`)"
                    ));
                self.diags.push(d);
            }
            return;
        };
        let decl = self.program.def(dtor.def);
        let (module, span, is_pub) = (decl.module, decl.span, decl.is_pub);
        if !dtor.implicit {
            let msg = format!("the destructor of the `@affine` type `{n}` must be `@implicit`");
            let d = Diag::error(module, span, msg)
                .label(self.module, attr, promise)
                .note(format!("an explicit destructor runs only where `{n}::drop(x)` is called"))
                .note(format!("hint: write `@implicit pub u0 drop(Self self)`, or remove `@affine` to make `{n}` linear"));
            self.diags.push(d);
        } else if !is_pub {
            let msg = "`@affine` promises implicit destruction everywhere: make `drop` `pub`, or remove `@affine` to \
                       make the type affine only inside its module";
            let d = Diag::error(module, span, msg)
                .label(self.module, attr, format!("`{n}` is declared `@affine` here"))
                .note(format!("a private destructor cannot run outside of the module that declares `{n}`"))
                .note("hint: write `@implicit pub u0 drop(Self self)`");
            self.diags.push(d);
        }
    }

    /// A linear type whose destructor is provided by the compiler: the provided destructor destroys the members
    /// implicitly, so each must be affine in the declaring module (members whose type depends on a type parameter
    /// are checked for each instance by drop elaboration).
    fn check_provided_destructor(&mut self, def: DefId, members: &[Member]) {
        if !self.destructor_of(def).is_some_and(|d| d.provided) {
            return;
        }
        let module = self.module;
        let linear: Vec<&Member> = self
            .members_not_affine(members, Some(module))
            .into_iter()
            .filter(|m| !self.types.has_params(m.ty))
            .collect();
        if linear.is_empty() {
            return;
        }
        let (n, names) = (self.program.def(def).name.clone(), list(&linear));
        let msg = format!("the provided destructor of `{n}` cannot destroy {names}");
        let d = self
            .with_member_labels(Diag::error(module, self.program.def(def).span, msg), &linear)
            .note(format!(
                "`{n}` is linear (declared without `copy` and `@affine`): the compiler provides the explicit \
                 destructor `{n}::drop`, which destroys every member implicitly"
            ))
            .note(format!("hint: write `u0 drop(Self self) {{ .. }}` in an `impl {n}` that consumes {names}"));
        self.diags.push(d);
    }

    /// The members that cannot be destroyed implicitly in `module` (`None`: everywhere).
    fn members_not_affine<'m>(&mut self, members: &'m [Member], module: Option<ModuleId>) -> Vec<&'m Member> {
        let mut out = Vec::new();
        for m in members {
            let a = self.affinity(m.ty);
            let ok = match module {
                Some(module) => a.holds_in(module),
                None => a == Affinity::Everywhere,
            };
            if !ok {
                out.push(m);
            }
        }
        out
    }

    /// Labels every member of `members` with its type and why that type cannot be destroyed implicitly.
    fn with_member_labels(&mut self, mut d: Diag, members: &[&Member]) -> Diag {
        for m in members {
            let why = match self.affinity(m.ty) {
                Affinity::Module(module) => {
                    format!("which is affine only inside module `{}`", self.program.module(module).display_name())
                }
                _ => "which is linear".to_string(),
            };
            d = d.label(self.module, m.span, format!("{} has type `{}`, {why}", m.desc, self.ty_str(m.ty)));
        }
        d
    }
}

/// "`a`, `b`" style list of the members' descriptions.
fn list(members: &[&Member]) -> String {
    members.iter().map(|m| m.desc.as_str()).collect::<Vec<_>>().join(", ")
}
