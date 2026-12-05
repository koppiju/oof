//! Copy types versus move types (`docs/language-reference/src/items/structs.md`, `docs/language-reference/src/items/enums.md`): a struct or
//! enum declared `@copy` is a copy type, so all its fields (payloads) must be copy types, it cannot have a destructor,
//! and its type parameters are implicitly bounded by `Copy`; every other struct or enum is moved. Structs may ask
//! the compiler to implement traits for them with `@impl(Trait, ...)`. Whether a move type is affine or linear is
//! decided in `affinity.rs`.
//!
//! The implicit bounds of the type parameters of a type (`Copy` for copy types, `Affine` for affine types without a
//! written destructor) are also *implied* where the type is applied to type parameters in the header of an impl
//! (`impl Pair[T] { .. }`) or in the signature of a function (`T first[T](Pair[T] p)`), so generic code over such
//! types does not have to repeat them.

use std::collections::HashSet;

use super::Checker;
use super::affinity::Member;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Destructor;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, DROP};
use crate::datastructures::attributes::{ATTRIBUTES, AttrTarget, attribute, attributes_for};
use crate::utils::diag::Diag;
use crate::utils::suggest::closest;

/// A struct or enum with an `@impl(..)` request: its definition, name, `copy` modifier and keyword.
struct DeclaredType<'a> {
    def: DefId,
    name: &'a ast::Ident,
    copy: Option<Span>,
    keyword: &'static str,
}

/// How a struct or enum is declared (D137), with the span of its modifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TypeDecl {
    /// `@copy struct` / `@copy enum`
    Copy(Span),
    /// `@linear struct` / `@linear enum`
    Linear(Span),
    /// without a modifier
    Affine,
}

/// Where the attributes of an item of kind `kind` apply (`None`: the item takes no attributes).
fn attr_target(kind: &ast::ItemKind) -> Option<AttrTarget> {
    match kind {
        ast::ItemKind::Struct(_) => Some(AttrTarget::Struct),
        ast::ItemKind::Enum(_) => Some(AttrTarget::Enum),
        ast::ItemKind::Fn(_) => Some(AttrTarget::Fn),
        ast::ItemKind::Static(_) => Some(AttrTarget::Global),
        ast::ItemKind::Impl(_) => Some(AttrTarget::Impl),
        ast::ItemKind::Ext(_) => Some(AttrTarget::ExtEntry),
        ast::ItemKind::Use(_)
        | ast::ItemKind::Alias(_)
        | ast::ItemKind::Errset(_)
        | ast::ItemKind::Trait(_)
        | ast::ItemKind::Extern(_) => None,
    }
}

/// "structs", "`use` items", ...: the items of kind `kind`, for messages.
fn item_kind_name(kind: &ast::ItemKind) -> &'static str {
    match attr_target(kind) {
        Some(t) => t.describe(),
        None => match kind {
            ast::ItemKind::Use(_) | ast::ItemKind::Alias(_) => "`use` items",
            ast::ItemKind::Ext(_) => "`ext` items",
            ast::ItemKind::Errset(_) => "error sets",
            ast::ItemKind::Trait(_) => "traits",
            _ => "`extern` blocks",
        },
    }
}

/// Attributes that no longer exist, with the replacement to suggest.
const REMOVED_ATTRS: [(&str, &str); 1] = [("clone", "write `@impl(Clone)` to let the compiler implement `Clone`")];

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // attributes
    // --------------------------------------------------------------------------------------------

    /// Checks the attributes of `item` against the attribute table (`datastructures::attributes`): removed ones
    /// (`@clone`, `@affine`), unknown ones and ones that do not apply to the kind of item.
    pub(super) fn check_item_attrs(&mut self, item: &ast::Item) {
        let target = attr_target(&item.kind);
        for a in &item.attrs {
            if let Some((_, hint)) = REMOVED_ATTRS.iter().find(|(name, _)| *name == a.name.name) {
                self.error_because(
                    a.span,
                    format!("the attribute `@{}` does not exist", a.name.name),
                    "it was replaced by a keyword or another attribute (D59)",
                    hint,
                );
            } else if a.name.name == "affine" {
                self.removed_affine(item, a.span);
            } else if a.name.name == "pub_init"
                || a.name.name == "explicit" && target == Some(AttrTarget::Fn)
                || a.name.name == "impl" && matches!(item.kind, ast::ItemKind::Errset(_))
            {
                // reported where the item is collected (`@pub_init`), its signature is checked (`@explicit`) or the
                // traits are known (`@impl` on an error set)
            } else {
                self.check_attr(a, target, item_kind_name(&item.kind));
            }
        }
    }

    /// Checks the inner attributes `@!name` of the current module.
    pub(super) fn check_module_attrs(&mut self, attrs: &[ast::Attribute]) {
        for a in attrs {
            self.check_attr(a, Some(AttrTarget::Module), "modules");
        }
    }

    /// The attribute `a` on an item of kind `target` (`None`: one that takes no attributes, `what` in messages): it
    /// must exist and apply there.
    fn check_attr(&mut self, a: &ast::Attribute, target: Option<AttrTarget>, what: &str) {
        let name = a.name.name.as_str();
        let Some(spec) = attribute(name) else {
            let here: Vec<String> = target
                .map(|t| attributes_for(t).map(|s| format!("`@{}`", s.name)).collect())
                .unwrap_or_default();
            let mut d = self.err(a.span, format!("unknown attribute `@{name}`"));
            if let Some(near) = closest(name, ATTRIBUTES.iter().map(|s| s.name)) {
                d = d.hint(format!("did you mean `@{near}`?"));
            }
            d = match here.is_empty() {
                true => d.note(format!("{what} take no attributes")),
                false => d.note(format!("the attributes of {what} are {}", here.join(", "))),
            };
            let d = d.fix(self.removal(format!("remove `@{name}`"), a.span));
            self.emit(d);
            return;
        };
        if target.is_none_or(|t| !spec.applies_to(t)) {
            let d = self
                .err(a.span, format!("`@{name}` cannot be written on {what}"))
                .note(format!("`@{name}` applies to {}: {}", spec.targets_text(), spec.doc))
                .fix(self.removal(format!("remove `@{name}`"), a.span));
            self.emit(d);
        }
    }

    /// `@affine` (at `attr`) was removed by D137: structs and enums are affine unless declared `@linear`.
    fn removed_affine(&mut self, item: &ast::Item, attr: Span) {
        let linear = match &item.kind {
            ast::ItemKind::Struct(s) => s.linear,
            ast::ItemKind::Enum(e) => e.linear,
            _ => None,
        };
        let mut d = self
            .err(attr, "the attribute `@affine` does not exist any more")
            .note("structs and enums are affine by default: their values are destroyed implicitly where they go out of scope")
            .note("only types declared `@linear struct` / `@linear enum` must be destroyed explicitly");
        if let Some(linear) = linear {
            d = d.local_label(linear, "`@linear` asks for the opposite: values that must be consumed explicitly");
        }
        let d = d.fix(self.removal("remove `@affine`", attr));
        self.emit(d);
    }

    /// Records the traits that `@impl(Trait, ...)` asks the compiler to implement for structs and enums (D143):
    /// `Clone`, `Fmt` (D115) and `Eq`; `Clone` (and `Copy`) on a copy type is redundant, and so is `@impl(Fmt)` on
    /// an error set (D154).
    pub(super) fn collect_impl_requests(&mut self) {
        let errsets: Vec<_> = self.errset_items.values().map(|(m, i, e)| (*m, *i, &e.name)).collect();
        for (module, item, name) in errsets {
            self.enter_module(module);
            for a in item.attrs.iter().filter(|a| a.name.name == "impl") {
                self.errset_impl_request(a, name);
            }
        }
        let structs = self.struct_items.iter().map(|(d, (m, i, s))| (*d, *m, *i, &s.name, s.copy, "struct"));
        let enums = self.enum_items.iter().map(|(d, (m, i, e))| (*d, *m, *i, &e.name, e.copy, "enum"));
        let items: Vec<_> = structs.chain(enums).collect();
        for (def, module, item, name, copy, keyword) in items {
            self.enter_module(module);
            for a in item.attrs.iter().filter(|a| a.name.name == "impl") {
                if a.args.is_empty() {
                    self.error_hint(a.span, "`@impl` needs the traits to implement", "write e.g. `@impl(Clone)`");
                }
                for (i, arg) in a.args.iter().enumerate() {
                    if let Some(tr) = self.requested_trait(arg) {
                        let ty = DeclaredType { def, name, copy, keyword };
                        self.impl_request(&ty, tr, a, i);
                    }
                }
            }
        }
    }

    /// `@impl(..)` (`a`) on the error set `name`: every error set implements `Fmt` (D154), so `@impl(Fmt)` is
    /// redundant (a warning with a fix removing it); the compiler implements no other trait for error sets.
    fn errset_impl_request(&mut self, a: &ast::Attribute, name: &ast::Ident) {
        let traits: Vec<Option<DefId>> = a.args.iter().map(|arg| self.requested_trait(arg)).collect();
        if traits.iter().any(Option::is_none) {
            return;
        }
        if traits.is_empty() || traits.iter().any(|t| *t != self.lang.fmt) {
            self.check_attr(a, None, "error sets");
            return;
        }
        let msg = "`@impl(Fmt)` is redundant: every error set implements `Fmt`";
        let d = Diag::warning(self.module, a.span, msg)
            .label(self.module, name.span, format!("`{}` is an error set", name.name))
            .note(format!(
                "a caught error is written as its id with `{{e}}` (`NOT_FOUND`), qualified with `{{e:#}}` \
                 (`{}::NOT_FOUND`)",
                name.name
            ))
            .fix(self.removal("remove `@impl(Fmt)`", a.span));
        self.emit(d);
    }

    /// `@impl(.., Fmt, ..)` on the plain enum `ty` (its `index`-th argument of `attr`): a warning with a fix that
    /// removes the argument, since every plain enum implements `Fmt` (D228).
    fn redundant_plain_enum_fmt(&mut self, ty: &DeclaredType, attr: &ast::Attribute, index: usize) {
        let args = &attr.args;
        let span = match (args.len(), index) {
            (1, _) => attr.span,
            (_, i) if i + 1 < args.len() => Span::new(args[i].span.lo, args[i + 1].span.lo),
            (_, i) => Span::new(args[i - 1].span.hi, args[i].span.hi),
        };
        let name = ty.name;
        let first = self.enum_items.get(&ty.def).and_then(|(_, _, e)| e.variants.first());
        let variant = first.map_or("A", |v| v.name.name.as_str());
        let msg = "`@impl(Fmt)` is redundant: an enum without payloads implements `Fmt`";
        let d = Diag::warning(self.module, args[index].span, msg)
            .label(self.module, name.span, format!("no variant of `{}` has a payload", name.name))
            .note(format!(
                "a value is written as its variant with `{{v}}` (`{variant}`), qualified with `{{v:#}}` \
                 (`{}::{variant}`)",
                name.name
            ))
            .fix(self.removal("remove `Fmt` from `@impl`", span));
        self.emit(d);
    }

    /// Lets every plain enum (D228: not generic, no payloads) implement `Fmt` like `@impl(Fmt)`, unless the
    /// program implements `Fmt` for it with an `impl` block. Runs once the `impl` blocks are collected.
    pub(super) fn derive_plain_enum_fmt(&mut self) {
        let Some(fmt) = self.lang.fmt else { return };
        let written: HashSet<DefId> = self
            .trait_impls
            .iter()
            .filter(|i| i.trait_ == fmt)
            .filter_map(|i| match self.types.kind(i.self_ty) {
                TyKind::Enum { def, .. } => Some(*def),
                _ => None,
            })
            .collect();
        let plain: Vec<DefId> =
            self.enum_items.keys().copied().filter(|d| self.is_plain_enum_item(*d) && !written.contains(d)).collect();
        self.derived_fmt.extend(plain);
    }

    /// The trait named by an argument of `@impl`.
    fn requested_trait(&mut self, arg: &ast::Expr) -> Option<DefId> {
        let path = match &arg.kind {
            ast::ExprKind::Path { path, type_args } if type_args.is_empty() => path,
            _ => {
                let d = self
                    .err(arg.span, "the arguments of `@impl` must be trait names")
                    .hint("write the traits the compiler implements, e.g. `@impl(Clone, Fmt)`");
                self.emit(d);
                return None;
            }
        };
        self.resolve_trait(path, arg.span)
    }

    /// `@impl(tr)` on the struct or enum `ty`: the `index`-th argument of the attribute `attr`.
    fn impl_request(&mut self, ty: &DeclaredType, tr: DefId, attr: &ast::Attribute, index: usize) {
        let arg = &attr.args[index];
        let (def, name, tn) = (ty.def, &ty.name.name, self.program.def(tr).name.clone());
        if let Some(copy) = ty.copy
            && (Some(tr) == self.lang.clone || Some(tr) == self.lang.copy)
        {
            let msg = format!("`@impl({})` is redundant: `{}` is a copy type", tn, name);
            let d = Diag::warning(self.module, arg.span, msg)
                .label(self.module, copy, "declared a copy type here")
                .note("every copy type implements `Copy` and `Clone`")
                .note(format!("hint: remove `{}` from `@impl`", tn));
            self.diags.push(d);
        } else if Some(tr) == self.lang.copy {
            let msg = format!("the move type `{}` cannot implement `Copy`", name);
            let d = Diag::error(self.module, arg.span, msg)
                .label(self.module, ty.name.span, format!("`{}` is declared without `@copy`", name))
                .note(format!("hint: declare `copy {} {}` if all its fields are copy types", ty.keyword, name));
            self.diags.push(d);
        } else if Some(tr) == self.lang.clone {
            self.derived_clone.insert(def);
            self.clone_requests.insert(def, arg.span);
        } else if Some(tr) == self.lang.fmt {
            if self.is_plain_enum_item(def) {
                self.redundant_plain_enum_fmt(ty, attr, index);
            }
            self.derived_fmt.insert(def);
        } else if Some(tr) == self.lang.eq {
            self.derived_eq.insert(def);
        } else if Some(tr) == self.lang.hash {
            self.derived_hash.insert(def);
        } else {
            let msg = format!("the compiler cannot implement `{}` for `{}`", tn, name);
            let why = "only `Clone`, `Fmt`, `Eq` and `Hash` can be requested with `@impl`";
            self.error_because(arg.span, msg, why, format!("write `impl {} for {} {{ .. }}`", tn, name));
        }
    }

    // --------------------------------------------------------------------------------------------
    // implicit bounds of type parameters
    // --------------------------------------------------------------------------------------------

    /// The bound that the declaration of the struct or enum `def` puts on its type parameters implicitly: `Copy` for a
    /// copy type (so that every instance is a copy type), `Affine` for an affine type (declared without `@linear`,
    /// D137) without a written destructor (so that its field-wise implicit destructor can destroy every field of
    /// every instance).
    pub(super) fn implicit_param_bound(&self, def: DefId) -> Option<DefId> {
        match self.type_decl(def)? {
            TypeDecl::Copy(_) => self.lang.copy,
            TypeDecl::Affine if self.program.assoc_fns(def, DROP).is_empty() => self.lang.affine,
            _ => None,
        }
    }

    /// How the struct or enum `def` is declared: `copy`, `linear` or (without a modifier) affine.
    pub(super) fn type_decl(&self, def: DefId) -> Option<TypeDecl> {
        let (copy, linear) = match (self.struct_items.get(&def), self.enum_items.get(&def)) {
            (Some((_, _, s)), _) => (s.copy, s.linear),
            (None, Some((_, _, e))) => (e.copy, e.linear),
            (None, None) => return None,
        };
        Some(match (copy, linear) {
            (Some(copy), _) => TypeDecl::Copy(copy),
            (None, Some(linear)) => TypeDecl::Linear(linear),
            (None, None) => TypeDecl::Affine,
        })
    }

    /// Adds the implicit bounds of their declarations to the type parameters of every struct and enum, and the
    /// bounds these imply for the free functions. Runs once the language items are known; the impls and their
    /// members get their implied bounds when they are collected (`collect_impls`).
    pub(super) fn add_implicit_bounds(&mut self) {
        let defs: Vec<DefId> = self.struct_items.keys().chain(self.enum_items.keys()).copied().collect();
        for def in defs {
            let conditional = self.linearity_params(def);
            if let Some(bound) = self.implicit_param_bound(def)
                && let Some(g) = self.item_generics.get_mut(&def)
            {
                // the parameters of `@linear(R)` stay unbounded: they decide whether an instance is linear
                for (_, p) in g.params.iter_mut().enumerate().filter(|(i, _)| !conditional.contains(i)) {
                    if !p.bounds.contains(&bound) {
                        p.bounds.push(bound);
                    }
                }
            }
        }
        let fns: Vec<_> = self
            .fn_items
            .iter()
            .filter(|(_, info)| info.trait_decl.is_none())
            .map(|(d, info)| (*d, info.module, info.f))
            .collect();
        for (def, module, f) in fns {
            self.imply_fn_bounds(def, module, &f.sig);
        }
    }

    /// The implied bounds of the type parameters of the function `def` from its parameter and return types.
    pub(super) fn imply_fn_bounds(&mut self, def: DefId, module: ModuleId, sig: &ast::FnSig) {
        let tys: Vec<&ast::Type> = sig.params.iter().map(|p| &p.ty).chain([&sig.ret]).collect();
        self.imply_bounds(def, module, &tys);
    }

    /// Adds to the bounds of the own type parameters of `def` the implicit bound of every struct or enum in `tys`
    /// that has the parameter as a type argument.
    pub(super) fn imply_bounds(&mut self, def: DefId, module: ModuleId, tys: &[&ast::Type]) {
        let mut implied = Vec::new();
        for ty in tys {
            self.bounded_args(module, ty, &mut implied);
        }
        let Some(g) = self.item_generics.get_mut(&def) else { return };
        let inherited = g.inherited;
        for p in &mut g.params[inherited..] {
            for (name, bound) in &implied {
                if *name == p.name && !p.bounds.contains(bound) {
                    p.bounds.push(*bound);
                }
            }
        }
    }

    /// Collects the names `T` that are type arguments of types `S[.., T, ..]` in `ty` whose declaration bounds their
    /// type parameters implicitly, with that bound.
    fn bounded_args(&self, module: ModuleId, ty: &ast::Type, out: &mut Vec<(String, DefId)>) {
        use ast::TypeKind as K;
        match &ty.kind {
            K::Path { path, args } => {
                if let Some(Binding::Def(d)) = self.program.resolve_path(module, path)
                    && let Some(bound) = self.implicit_param_bound(d)
                {
                    let conditional = self.linearity_params(d);
                    let bounded = args.iter().enumerate().filter(|(i, _)| !conditional.contains(i));
                    out.extend(bounded.filter_map(|(_, a)| plain_type_name(a)).map(|n| (n, bound)));
                }
                for a in args {
                    self.bounded_args(module, a, out);
                }
            }
            K::SelfType => {}
            K::Tuple(elems) => elems.iter().for_each(|t| self.bounded_args(module, t, out)),
            K::SetOp { lhs, rhs, .. } => {
                self.bounded_args(module, lhs, out);
                self.bounded_args(module, rhs, out);
            }
            K::Array { elem: t, .. }
            | K::Slice { elem: t, .. }
            | K::Optional(t)
            | K::Owner { target: t, .. }
            | K::Buffer(t)
            | K::Smu(t)
            | K::Link { target: t, .. }
            | K::Raw { target: t, .. } => self.bounded_args(module, t, out),
            K::Fn { ret, params, .. } => {
                for t in params.iter().map(|p| &p.ty).chain([&**ret]) {
                    self.bounded_args(module, t, out);
                }
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // rules that need all signatures
    // --------------------------------------------------------------------------------------------

    /// A copy type `def` (declared with the modifier `copy` at `copy`): every field or payload must be a copy type,
    /// and it cannot have a destructor.
    pub(super) fn check_copy_type(&mut self, def: DefId, copy: Span, members: &[Member]) {
        let n = self.program.def(def).name.clone();
        let declared = format!("`{n}` is declared a copy type here");
        let hint = format!("hint: remove `@copy` to make `{n}` a move type");
        for m in members {
            if !self.is_copy(m.ty) {
                let msg = format!("{} of the copy type `{n}` has type `{}`, which is not a copy type", m.desc, self.ty_str(m.ty));
                let d = Diag::error(self.module, m.span, msg)
                    .label(self.module, copy, declared.clone())
                    .note("the values of a copy type are duplicated bit by bit, so it can only hold copy types")
                    .note(hint.clone());
                self.diags.push(d);
            }
        }
        if let Some(Destructor { def: drop, .. }) = self.destructor_of(def) {
            let d = self.program.def(drop);
            let diag = Diag::error(d.module, d.span, format!("the copy type `{n}` cannot have a destructor"))
                .label(self.module, copy, declared)
                .note("the values of a copy type are duplicated bit by bit and never destroyed")
                .note(format!("hint: remove `@copy` to make `{n}` a move type with a destructor"));
            self.diags.push(diag);
        }
    }

    /// `@impl(Tr)` of the trait `tr` (`Clone`, `Fmt` or `Eq`, `docs/language-reference/src/items/structs.md#impl`)
    /// on the struct or enum `def` named `name` with the `members` (fields, or the payload fields of all variants):
    /// every member type must implement `tr` (members whose type depends on a type parameter: for the instances that
    /// do; for `Fmt`, links and optionals and owners of links are members too, D156); `does` says what the
    /// implementation does with every member.
    pub(super) fn check_derived_fields(&mut self, name: &str, members: &[Member], tr: DefId, does: &str) {
        let tn = self.program.def(tr).name.clone();
        for m in members {
            if !self.types.has_params(m.ty) && !self.is_derivable_member(m.ty, tr) {
                let ts = self.ty_str(m.ty);
                let msg = format!("{} of type `{}` does not implement `{tn}`", m.desc, ts);
                self.error_because(
                    m.span,
                    format!("`@impl({tn})` is not possible for `{name}`: {msg}"),
                    does,
                    format!("implement `{tn}` for `{ts}`, or write `impl {tn} for {name} {{ .. }}` by hand"),
                );
            }
        }
    }

    /// Whether a field or payload of type `ty` lets the compiler implement `tr` for its struct or enum.
    fn is_derivable_member(&mut self, ty: TyId, tr: DefId) -> bool {
        match Some(tr) == self.lang.fmt {
            true => self.is_fmt_member(ty),
            false => self.implements(ty, tr),
        }
    }

    /// The traits requested with `@impl(..)` of the struct or enum `def` named `name` with the `members`, checked
    /// against its members (`Clone` also against links, D138).
    pub(super) fn check_derived_traits(&mut self, def: DefId, name: &ast::Ident, members: &[Member]) {
        if let Some(clone) = self.lang.clone.filter(|_| self.derived_clone.contains(&def))
            && !self.check_derived_clone_links(def, name, members)
        {
            self.check_derived_fields(&name.name, members, clone, "the implicit `clone` clones every field");
        }
        if let Some(fmt) = self.lang.fmt.filter(|_| self.derived_fmt.contains(&def)) {
            self.check_derived_fields(&name.name, members, fmt, "the implicit `fmt` writes every field");
        }
        if let Some(eq) = self.lang.eq.filter(|_| self.derived_eq.contains(&def)) {
            self.check_derived_fields(&name.name, members, eq, "the implicit `eq` compares every field");
        }
        if let Some(hash) = self.lang.hash.filter(|_| self.derived_hash.contains(&def)) {
            self.check_derived_fields(&name.name, members, hash, "the implicit `hash` hashes every field");
        }
    }

    /// `@impl(Clone)` on the struct or enum `def` (D138): no member may hold a link (or slice), also not inside an
    /// optional, an array or an inline struct or enum. A clone made field by field would link into the original
    /// value (a cloned list node's `prev` points into the old list), and copying a `&mut` link out of the
    /// read-only `&Self` would give write access through it. The error is reported at `Clone` in the attribute,
    /// with a label on every such member. Returns whether it was reported.
    fn check_derived_clone_links(&mut self, def: DefId, name: &ast::Ident, members: &[Member]) -> bool {
        let mut linking = Vec::new();
        for m in members {
            if let Some(link) = self.link_stored_inline(m.ty, &mut Vec::new()) {
                let (ty, link) = (self.ty_str(m.ty), self.ty_str(link));
                let label = match ty == link {
                    true => format!("{} holds a link (`{ty}`)", m.desc),
                    false => format!("{} holds a link: `{ty}` stores `{link}`", m.desc),
                };
                linking.push((m.span, label));
            }
        }
        if linking.is_empty() {
            return false;
        }
        let name = &name.name;
        let at = self.clone_requests.get(&def).copied().unwrap_or(self.program.def(def).span);
        let msg = format!("`Clone` cannot be implemented for `{name}`: it has fields that hold links");
        let mut d = self.err(at, msg);
        for (span, label) in linking {
            d = d.label(self.module, span, label);
        }
        let d = d
            .note(
                "the implicit `clone` copies every field: a copied link still points into the original value, and \
                 copying a `&mut` link out of the read-only `&Self` would give write access to what it links",
            )
            .hint(format!("implement `Clone` for `{name}` by hand (`impl Clone for {name} {{ .. }}`), or don't store links in `{name}`"));
        self.emit(d);
        true
    }

    /// The link or slice type a value of type `ty` stores inline: itself, or in an optional, an array, a tuple, or the
    /// fields of an inline struct or enum (not in the objects of owners). `visiting` holds the types being visited.
    fn link_stored_inline(&mut self, ty: TyId, visiting: &mut Vec<TyId>) -> Option<TyId> {
        if visiting.contains(&ty) {
            return None;
        }
        visiting.push(ty);
        let (def, args) = match self.types.kind(ty).clone() {
            TyKind::Link { .. } | TyKind::Slice { .. } => return Some(ty),
            TyKind::Optional(inner) | TyKind::Array { elem: inner, .. } => return self.link_stored_inline(inner, visiting),
            TyKind::Tuple(elems) => return elems.into_iter().find_map(|e| self.link_stored_inline(e, visiting)),
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => (def, args),
            _ => return None,
        };
        let fields: Vec<TyId> = match (self.structs.get(&def), self.enums.get(&def)) {
            (Some(s), _) => s.fields.iter().map(|f| f.ty).collect(),
            (None, Some(e)) => e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect(),
            (None, None) => Vec::new(),
        };
        fields.into_iter().find_map(|f| {
            let f = self.types.subst(f, &args);
            self.link_stored_inline(f, visiting)
        })
    }

    /// Reports a private field of struct `def` accessed outside of its module
    /// (`docs/language-reference/src/items/visibility.md`).
    pub(super) fn check_field_visible(&mut self, def: DefId, field: &str, is_pub: bool, span: Span) {
        if !is_pub && self.program.def(def).module != self.module {
            let name = self.program.def(def).name.clone();
            let decl = self.program.children(def).iter().copied().find(|f| self.program.def(*f).name == field);
            let label = decl.map(|f| self.def_label(f, format!("`{name}.{field}` is declared here without `pub`")));
            let d = self
                .err(span, format!("field `{}` of `{}` is private", field, name))
                .with_label_opt(label)
                .note("a field without `pub` can only be accessed in the module that declares its struct")
                .hint(format!("declare the field `pub`, or access it through a public method of `{name}`"));
            self.emit(d);
        }
    }
}

/// The name of a type written as a single identifier without type arguments (`T`).
fn plain_type_name(ty: &ast::Type) -> Option<String> {
    match &ty.kind {
        ast::TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            Some(path.segments[0].name.clone())
        }
        _ => None,
    }
}
