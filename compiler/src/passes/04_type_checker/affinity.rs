//! Affine and linear move types (`docs/language-reference/src/ownership/lifecycle.md#destructors`, D82b).
//!
//! A struct or enum declared without `@copy` is a move type. Whether its values may be destroyed implicitly
//! (*affine*) or must be consumed explicitly (*linear*) depends on its modifier and destructor (D137):
//!
//! - declared without a modifier and without a written destructor: the type is affine; its implicit, public,
//!   field-wise destruction needs every field to be affine everywhere (type parameters are implicitly bounded by
//!   `Affine`),
//! - without a modifier and with a written destructor: it must be `@implicit pub` (it consumes the fields that are
//!   not affine, e.g. an owning raw pointer `#own T`),
//! - declared `@linear` without a written destructor: the compiler provides an explicit, private, field-wise
//!   destructor (`resolver::destructors`); it destroys the fields implicitly, so every field must be affine in the
//!   declaring module,
//! - declared `@linear` with a written destructor: explicit unless it is `@implicit`; a (private) `@implicit`
//!   destructor makes the type affine inside its module only, a public one is an error.
//!
//! The marker trait `Affine` holds for the types that are affine everywhere; it cannot be implemented by hand.

use std::cell::OnceCell;

use super::Checker;
use super::structs::TypeDecl;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Destructor;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Fix};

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
    /// Where values of a type that holds values of both affinities may be destroyed implicitly: where both may.
    fn meet(self, other: Affinity) -> Affinity {
        match (self, other) {
            (Affinity::Everywhere, a) | (a, Affinity::Everywhere) => a,
            (Affinity::Module(m), Affinity::Module(n)) if m == n => Affinity::Module(m),
            _ => Affinity::Nowhere,
        }
    }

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
    /// Records `dtor` as the destructor of the struct or enum `def`.
    pub(super) fn set_destructor(&mut self, def: DefId, dtor: Option<Destructor>) {
        if let Some(s) = self.structs.get_mut(&def) {
            s.destructor = dtor;
        } else if let Some(e) = self.enums.get_mut(&def) {
            e.destructor = dtor;
        }
        self.implicit_destructors = OnceCell::new();
    }

    /// Whether the function `def` is the `@implicit` destructor of a struct or enum.
    pub(super) fn is_implicit_destructor(&self, def: DefId) -> bool {
        let dtors = self.structs.values().map(|s| s.destructor).chain(self.enums.values().map(|e| e.destructor));
        let implicit = || dtors.flatten().filter(|d| d.implicit).map(|d| d.def).collect();
        self.implicit_destructors.get_or_init(implicit).contains(&def)
    }

    /// The destructor of the struct or enum `def` (written or provided).
    pub(super) fn destructor_of(&self, def: DefId) -> Option<Destructor> {
        match self.structs.get(&def) {
            Some(s) => s.destructor,
            None => self.enums.get(&def).and_then(|e| e.destructor),
        }
    }

    /// Where values of the type may be destroyed implicitly. A type parameter is affine if it is bounded by `Copy`,
    /// `Affine` or a numeric marker; a struct or enum is affine as its destructor says (its fields are the destructor's business).
    pub(super) fn affinity(&mut self, ty: TyId) -> Affinity {
        let ty = self.resolve(ty);
        match self.kind_of(ty) {
            TyKind::Future(_) | TyKind::Raw { own: true, .. } => Affinity::Nowhere,
            TyKind::Param { index, .. } => {
                let bounds = self.generics.params.get(index as usize).map(|p| p.bounds.clone()).unwrap_or_default();
                let affine = [self.lang.copy, self.lang.affine].into_iter().flatten().any(|b| bounds.contains(&b))
                    || self.lang.num.strongest(&bounds).is_some();
                if affine { Affinity::Everywhere } else { Affinity::Nowhere }
            }
            TyKind::Ext { .. } => match self.ext_repr(ty) {
                Some(r) => self.affinity(r),
                None => Affinity::Everywhere,
            },
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => match self.destructor_of(def) {
                // `@linear(R)`: as affine as the arguments for `R`
                None => (self.linearity_params(def).into_iter())
                    .filter_map(|i| args.get(i).copied())
                    .map(|t| self.affinity(t))
                    .fold(Affinity::Everywhere, Affinity::meet),
                Some(d) if !d.implicit => Affinity::Nowhere,
                Some(d) if self.program.def(d.def).is_pub => Affinity::Everywhere,
                Some(_) => Affinity::Module(self.program.def(def).module),
            },
            TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Optional(t)
            | TyKind::Sync { inner: t, .. }
            | TyKind::Array { elem: t, .. }
            | TyKind::Result { ok: t, .. } => self.affinity(t),
            // linear if an element is linear (D153)
            TyKind::Tuple(elems) => elems.into_iter().map(|e| self.affinity(e)).fold(Affinity::Everywhere, Affinity::meet),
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

    /// The rules of the declaration of the struct or enum `def` with the given members: copy types, affine types
    /// (without a modifier) and linear types.
    pub(super) fn check_type_kind_rules(&mut self, def: DefId, members: &[Member]) {
        match self.type_decl(def) {
            Some(TypeDecl::Copy(copy)) => self.check_copy_type(def, copy, members),
            Some(TypeDecl::Affine) => self.check_affine_type(def, members),
            Some(TypeDecl::Linear(linear)) => self.check_linear_type(def, linear, members),
            None => {}
        }
    }

    /// The type parameters (by index) that the declaration `@linear(R, ..)` of the struct or enum `def` names: the
    /// type is linear exactly for the instances whose arguments for them are linear (Q98b). Empty for other types.
    pub(super) fn linearity_params(&self, def: DefId) -> Vec<usize> {
        let (attrs, generics) = match (self.struct_items.get(&def), self.enum_items.get(&def)) {
            (Some((_, item, s)), _) => (&item.attrs, &s.generics),
            (None, Some((_, item, e))) => (&item.attrs, &e.generics),
            (None, None) => return Vec::new(),
        };
        let Some(a) = attrs.iter().find(|a| a.name.name == "linear" && !a.args.is_empty()) else { return Vec::new() };
        let names = a.args.iter().filter_map(attr_word);
        names.filter_map(|n| generics.iter().position(|g| g.name.name == n)).collect()
    }

    /// The arguments of `@linear(..)` on the struct or enum `def` (an affine declaration): each must name a type
    /// parameter, and the type cannot have a destructor, since its values are destroyed field by field.
    fn check_linearity_params(&mut self, def: DefId) {
        let (attrs, generics) = match (self.struct_items.get(&def), self.enum_items.get(&def)) {
            (Some((_, item, s)), _) => (&item.attrs, &s.generics),
            (None, Some((_, item, e))) => (&item.attrs, &e.generics),
            (None, None) => return,
        };
        let Some(a) = attrs.iter().find(|a| a.name.name == "linear" && !a.args.is_empty()) else { return };
        let n = self.program.def(def).name.clone();
        let params: Vec<String> = generics.iter().map(|g| format!("`{}`", g.name.name)).collect();
        let mut diags = Vec::new();
        for arg in &a.args {
            if attr_word(arg).is_some_and(|w| generics.iter().any(|g| g.name.name == w)) {
                continue;
            }
            let known = match params.is_empty() {
                true => format!("`{n}` has no type parameters"),
                false => format!("the type parameters of `{n}` are {}", params.join(", ")),
            };
            diags.push(
                Diag::error(self.module, arg.span, format!("`@linear(..)` names type parameters of `{n}`"))
                    .local_label(a.span, "the type is declared linear through its type parameters here")
                    .note(known)
                    .note(format!(
                        "hint: name a type parameter (`@linear({})`), or write `@linear` to make every `{n}` linear",
                        generics.first().map_or("T", |g| g.name.name.as_str())
                    )),
            );
        }
        if let Some(dtor) = self.destructor_of(def) {
            let d = self.program.def(dtor.def);
            diags.push(
                Diag::error(d.module, d.span, format!("`{n}` is linear through its type parameters and cannot have a destructor"))
                    .label(self.module, a.span, "declared here".to_string())
                    .note("its values are destroyed field by field where their fields may be destroyed: affine instances implicitly, linear ones by consuming them")
                    .note("hint: remove the destructor, or declare the type `@linear` and consume its values explicitly"),
            );
        }
        self.diags.list.extend(diags);
    }

    /// An affine type (declared without `@copy` and `@linear`, D137): without a written destructor, every member must
    /// be affine; a written destructor must be `@implicit pub`. A type declared `@linear(R)` is affine with the
    /// members that depend on its type parameters checked for each instance.
    fn check_affine_type(&mut self, def: DefId, members: &[Member]) {
        self.check_linearity_params(def);
        let (n, name_span) = (self.program.def(def).name.clone(), self.program.def(def).span);
        let conditional = !self.linearity_params(def).is_empty();
        let Some(dtor) = self.destructor_of(def) else {
            let linear: Vec<&Member> = (self.members_not_affine(members, None).into_iter())
                .filter(|m| !(conditional && self.types.has_params(m.ty)))
                .collect();
            if !linear.is_empty() {
                let names = list(&linear);
                let msg = format!("the values of `{n}` cannot be destroyed implicitly: {names} cannot");
                let mut d = self
                    .with_member_labels(Diag::error(self.module, name_span, msg), &linear)
                    .note(format!(
                        "`{n}` is declared without `@linear`, so it is affine: the compiler destroys its values \
                         implicitly, field by field, which needs every member to be affine"
                    ));
                if linear.iter().any(|m| self.is_owning_raw(m.ty)) {
                    d = d.note(
                        "an owning raw pointer `#own T` must be freed, passed on or given up with `ignore(p)` explicitly: only code \
                         you write can do that",
                    );
                }
                let title = format!("declare `{n}` `@linear` so that its values are consumed explicitly");
                let d = d
                    .fix(self.linear_attribute_fix(def, title))
                    .hint(format!(
                        "or keep `{n}` affine with an `@implicit pub u0 drop(Self self) {{ .. }}` in an `impl {n}` \
                         that consumes {names}"
                    ));
                self.diags.push(d);
            }
            return;
        };
        let decl = self.program.def(dtor.def);
        let (module, span, is_pub) = (decl.module, decl.span, decl.is_pub);
        let declared = format!("`{n}` is declared without `@linear`, so its values are destroyed implicitly");
        if !dtor.implicit {
            let msg = format!("the destructor of the affine type `{n}` must be `@implicit`");
            let d = Diag::error(module, span, msg)
                .label(self.module, name_span, declared)
                .note(format!("an explicit destructor runs only where `{n}::drop(x)` is called"))
                .note(format!(
                    "hint: write `@implicit pub u0 drop(Self self)`, or declare `{n}` `@linear` if values must be \
                     destroyed explicitly"
                ));
            self.diags.push(d);
        } else if !is_pub {
            let msg = format!("the implicit destructor of the affine type `{n}` must be `pub`");
            let d = Diag::error(module, span, msg)
                .label(self.module, name_span, declared)
                .note(format!("a private destructor cannot run outside of the module that declares `{n}`"))
                .note(format!(
                    "hint: write `@implicit pub u0 drop(Self self)`, or declare `{n}` `@linear` to make it affine \
                     only inside its module"
                ));
            self.diags.push(d);
        }
    }

    /// A linear type (declared `@linear` at `linear`): a provided destructor must be able to destroy every member, and
    /// a written implicit destructor must be private (a public one would make the type affine everywhere).
    fn check_linear_type(&mut self, def: DefId, linear: Span, members: &[Member]) {
        let Some(dtor) = self.destructor_of(def) else { return };
        if dtor.provided {
            self.check_provided_destructor(def, members);
            return;
        }
        let decl = self.program.def(dtor.def);
        if dtor.implicit && decl.is_pub {
            let n = self.program.def(def).name.clone();
            let (module, span) = (decl.module, decl.span);
            let msg = format!("the linear type `{n}` cannot have a public implicit destructor");
            let removal = self.removal("remove `@linear`", linear);
            let d = Diag::error(module, span, msg)
                .label(self.module, linear, format!("`{n}` is declared `@linear` here"))
                .note("a public implicit destructor destroys values everywhere, so the type would not be linear")
                .note("hint: remove `@linear` to make the type affine, or make `drop` private to keep it linear outside of its module")
                .fix(removal);
            self.diags.push(d);
        }
    }

    /// A linear type whose destructor is provided by the compiler: the provided destructor destroys the members
    /// implicitly, so each must be affine in the declaring module (members whose type depends on a type parameter
    /// are checked for each instance by drop elaboration).
    fn check_provided_destructor(&mut self, def: DefId, members: &[Member]) {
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
                "`{n}` is linear: the compiler provides the explicit destructor `{n}::drop`, which destroys every \
                 member implicitly"
            ))
            .note(format!("hint: write `u0 drop(Self self) {{ .. }}` in an `impl {n}` that consumes {names}{}",
                          unpacking_hint(&linear)));
        self.diags.push(d);
    }

    /// The fix (titled `title`) that declares the struct or enum `def` `@linear`: the attribute on a line of its own
    /// before the declaration.
    fn linear_attribute_fix(&self, def: DefId, title: String) -> Fix {
        let item_lo = match (self.struct_items.get(&def), self.enum_items.get(&def)) {
            (Some((_, item, _)), _) | (None, Some((_, item, _))) => item.span.lo,
            (None, None) => self.program.def(def).span.lo,
        };
        let source = &self.program.module(self.module).source;
        let line_start = source[..item_lo].rfind('\n').map_or(0, |i| i + 1);
        let indent: String = source[line_start..item_lo].chars().take_while(|c| c.is_whitespace()).collect();
        Fix::replace(title, Span::new(item_lo, item_lo), format!("@linear\n{indent}"))
    }

    /// Whether `ty` is (or holds inline) an owning raw pointer `#own T`.
    fn is_owning_raw(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Raw { own: true, .. } => true,
            TyKind::Optional(t) | TyKind::Array { elem: t, .. } => self.is_owning_raw(t),
            _ => false,
        }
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

/// The single word an attribute argument is (`R` in `@linear(R)`).
fn attr_word(arg: &ast::Expr) -> Option<&str> {
    match &arg.kind {
        ast::ExprKind::Path { path, type_args } if type_args.is_empty() && path.segments.len() == 1 => {
            Some(path.segments[0].name.as_str())
        }
        _ => None,
    }
}

/// "`a`, `b`" style list of the members' descriptions.
/// For linear fields of a struct, how the written destructor takes them out of `self`: by unpacking it, which
/// also works where a field is an optional (`self.f` would only take its value and leave `self` to be consumed).
fn unpacking_hint(members: &[&Member]) -> String {
    let fields: Option<Vec<&str>> =
        members.iter().map(|m| m.desc.strip_prefix("field `").and_then(|d| d.strip_suffix('`'))).collect();
    match fields {
        Some(fields) => format!(", unpacking it: `{}, .. := self`", fields.join(", ")),
        None => String::new(),
    }
}

fn list(members: &[&Member]) -> String {
    members.iter().map(|m| m.desc.as_str()).collect::<Vec<_>>().join(", ")
}
