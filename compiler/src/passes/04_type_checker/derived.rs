//! The traits that `@impl(Clone, Fmt, Eq, Hash, Ord)` asks the compiler to implement for a struct or enum
//! (`docs/language-reference/src/items/structs.md#impl`): the implementation is made field by field, so every field
//! (payload) must implement the trait.
//!
//! At the declaration, a field whose type is concrete must implement the trait, and a field whose type depends on a
//! type parameter must implement it for *some* type arguments: `@impl(Fmt)` on `struct Box[T](T x)` covers the
//! instances whose `T` implements `Fmt`, but on `struct Vec[T](#own T buf)` it would cover no instance, since a raw
//! pointer is never formatted. At a use of an instance that the request does not cover (`Box[S]` for an `S` without
//! `Fmt`), the diagnostics say which field is the reason ([`Checker::explain_unmet`]) instead of proposing to
//! add the `@impl` that is already there.

use std::collections::HashSet;

use super::Checker;
use super::affinity::Member;
use super::structs::TypeDecl;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::display::with_type_args;
use crate::datastructures::types::generics::{GenericParam, Generics, InheritedImpl};
use crate::datastructures::types::implements::{TraitWorld, is_fmt_member};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// Why an instance of a struct or enum declared `@impl(Tr)` does not implement `Tr`: the first member that does not.
struct UnmetDerived {
    /// the struct or enum
    def: DefId,
    /// the member as declared (with the declaration's type)
    member: Member,
    /// the member's type in the instance
    ty: TyId,
}

impl<'p> Checker<'p> {
    /// The traits that the compiler implements field by field.
    fn derivable_traits(&self) -> Vec<DefId> {
        let l = self.lang;
        [l.clone, l.fmt, l.eq, l.hash, l.ord].into_iter().flatten().collect()
    }

    /// Applies the `@impl(..)` of every struct to the types declared inside it, at every depth, once the `impl` blocks
    /// are collected: a trait that the type implements itself, or asks for with its own `@impl(..)`, stays as written.
    pub(super) fn inherit_impl_requests(&mut self) {
        for def in self.program.nested_types.all() {
            for tr in self.derivable_traits() {
                let around: Vec<DefId> = self.program.nested_types.chain(def).skip(1).collect();
                let from = around.into_iter().find(|outer| self.impl_requests.contains_key(&(*outer, tr)));
                let Some(from) = from.filter(|_| !self.implements_itself(def, tr)) else { continue };
                self.derived_set_mut(tr).expect("a derivable trait").insert(def);
                self.inherited_impls.entry(def).or_default().push(InheritedImpl { trait_: tr, from });
            }
        }
    }

    /// Whether the struct or enum `def` implements `tr` by its own declaration: `@impl(tr)`, an `impl` block, or
    /// `Clone` as a copy type.
    fn implements_itself(&self, def: DefId, tr: DefId) -> bool {
        let is_copy = matches!(self.type_decl(def), Some(TypeDecl::Copy(_)));
        let implemented = |ty: TyId| match self.types.kind(ty) {
            TyKind::Struct { def: d, .. } | TyKind::Enum { def: d, .. } => *d == def,
            _ => false,
        };
        self.impl_requests.contains_key(&(def, tr))
            || is_copy && Some(tr) == self.lang.clone
            || self.trait_impls.iter().any(|i| i.trait_ == tr && implemented(i.self_ty))
    }

    /// The struct whose `@impl(..)` makes the nested type `def` implement `tr`.
    fn inherits_from(&self, def: DefId, tr: DefId) -> Option<DefId> {
        self.inherited_impls.get(&def)?.iter().find(|i| i.trait_ == tr).map(|i| i.from)
    }

    /// The set of the structs and enums declared `@impl(tr)`, if the compiler can implement `tr`.
    pub(super) fn derived_set_mut(&mut self, tr: DefId) -> Option<&mut HashSet<DefId>> {
        let l = self.lang;
        match Some(tr) {
            t if t == l.clone => Some(&mut self.derived_clone),
            t if t == l.fmt => Some(&mut self.derived_fmt),
            t if t == l.eq => Some(&mut self.derived_eq),
            t if t == l.hash => Some(&mut self.derived_hash),
            t if t == l.ord => Some(&mut self.derived_ord),
            _ => None,
        }
    }

    /// The span of `tr` in the `@impl(..)` of the struct or enum `def`, or of the struct around it whose `@impl(..)`
    /// covers it.
    fn request_span(&self, def: DefId, tr: Option<DefId>) -> Option<Span> {
        let requesting = self.inherits_from(def, tr?).unwrap_or(def);
        self.impl_requests.get(&(requesting, tr?)).copied()
    }

    /// `d`, an error about `@impl(tr)` for `def`, with the reason if the `@impl(..)` is written on a struct around it.
    fn explain_inherited(&self, d: Diag, def: DefId, tr: DefId) -> Diag {
        let Some(from) = self.inherits_from(def, tr) else { return d };
        let [name, outer, tn] = [def, from, tr].map(|d| &self.program.def(d).name);
        d.note(format!("the `@impl({tn})` of `{outer}` also covers the types declared inside `{outer}`, such as `{name}`"))
    }

    /// `@impl(Tr)` of the trait `tr` on the struct or enum `def` named `name` with the `members` (fields, or the
    /// payload fields of all variants): every member type must implement `tr` (for `Fmt`, links and optionals and
    /// owners of links are members too, D156). A member whose type depends on a type parameter must implement it for
    /// some type arguments ([`Checker::is_derivable_for_some_instance`]); the instances whose arguments do not are
    /// explained at their uses. `does` says what the implementation does with every member.
    pub(super) fn check_derived_fields(&mut self, def: DefId, name: &str, members: &[Member], tr: DefId, does: &str) {
        let tn = self.program.def(tr).name.clone();
        let hand_written = self.hand_impl_example(def, tr);
        for m in members {
            let generic = self.types.has_params(m.ty);
            let derivable = match generic {
                true => self.is_derivable_for_some_instance(m.ty, tr),
                false => self.is_derivable_member(m.ty, tr),
            };
            // a type declared inside the struct that is covered by the same `@impl` is reported itself
            let reported = match self.kind_of(m.ty) {
                TyKind::Struct { def: d, .. } | TyKind::Enum { def: d, .. } => self.inherits_from(d, tr).is_some(),
                _ => false,
            };
            if derivable || reported {
                continue;
            }
            let ts = self.ty_str(m.ty);
            // a sequence implements `Eq` and `Ord` when its elements do: the elements need the impl
            let elem = if generic { None } else { self.innermost_element(m.ty, tr).map(|e| self.ty_str(e)) };
            let inherited = self.inherits_from(def, tr).is_some();
            let (msg, hint) = match generic {
                _ if inherited => (
                    format!("{} of type `{ts}` does not implement `{tn}`", m.desc),
                    format!("implement `{tn}` for `{}`, or implement it for `{name}` by hand: `{hand_written}`", elem.as_ref().unwrap_or(&ts)),
                ),
                true => (
                    format!("{} of type `{ts}` does not implement `{tn}` for any type arguments", m.desc),
                    format!("remove `{tn}` from `@impl` and write the impl by hand: `{hand_written}`"),
                ),
                false => (
                    format!("{} of type `{ts}` does not implement `{tn}`", m.desc),
                    format!(
                        "implement `{tn}` for `{}`, or remove `{tn}` from `@impl` and write `{hand_written}`",
                        elem.as_ref().unwrap_or(&ts)
                    ),
                ),
            };
            let mut d = self.err(m.span, format!("`@impl({tn})` is not possible for `{name}`: {msg}")).note(does);
            if let Some(es) = &elem {
                d = d.note(format!("`{ts}` is compared element by element, and `{es}` does not implement `{tn}`"));
            }
            if let Some(at) = self.request_span(def, Some(tr)) {
                d = d.local_label(at, format!("`{tn}` is requested here"));
            }
            let d = self.explain_inherited(d, def, tr);
            let d = if generic {
                d.note(format!(
                    "whatever the type arguments are, `{ts}` does not implement `{tn}`, so `@impl({tn})` would cover \
                     no instance of `{name}`"
                ))
                .hint(hint)
            } else {
                self.explain_unmet(d, m.ty, tr).unwrap_or_else(|d| d.hint(hint))
            };
            self.emit(d);
        }
    }

    /// The element type of the sequence type `ty` (arrays, growable arrays and slices, also nested) that decides
    /// whether it implements `tr`: `Eq` and `Ord` of a sequence compare its elements. `None` for other types and
    /// traits.
    fn innermost_element(&mut self, ty: TyId, tr: DefId) -> Option<TyId> {
        if ![self.lang.eq, self.lang.ord].contains(&Some(tr)) {
            return None;
        }
        let mut elem = None;
        while let TyKind::Array { elem: e, .. } | TyKind::Buffer(e) | TyKind::Slice { elem: e, .. } =
            self.kind_of(elem.unwrap_or(ty))
        {
            elem = Some(e);
        }
        elem
    }

    /// Whether a field or payload of type `ty` lets the compiler implement `tr` for its struct or enum.
    fn is_derivable_member(&mut self, ty: TyId, tr: DefId) -> bool {
        match Some(tr) == self.lang.fmt {
            true => is_fmt_member(self, ty, tr),
            false => self.implements(ty, tr),
        }
    }

    /// Whether a member type `ty` that depends on the type parameters of the item being checked lets the compiler
    /// implement `tr` for at least one instance: it does when the parameters are bounded by every trait (except the
    /// numeric markers, which exclude each other), since more bounds never make a type implement fewer traits. A
    /// raw pointer `#own T` is no `Fmt` member whatever `T` is; `T` and `?*T` are.
    fn is_derivable_for_some_instance(&mut self, ty: TyId, tr: DefId) -> bool {
        let num = self.lang.num;
        let mut every: Vec<DefId> = self.traits.keys().copied().filter(|t| num.class_of(*t).is_none()).collect();
        every.sort();
        let params = self.generics.params.iter().map(|p| GenericParam { bounds: every.clone(), ..p.clone() });
        let permissive = Generics { params: params.collect(), ..self.generics.clone() };
        let env = std::mem::replace(&mut self.generics, permissive);
        let derivable = self.is_derivable_member(ty, tr);
        self.generics = env;
        derivable
    }

    /// An impl of `tr` for the struct or enum `def` written by hand, as an example for hints:
    /// `impl Fmt for Vec[T: Fmt] { u0 .fmt(&mut Formatter out) { .. } }`.
    fn hand_impl_example(&self, def: DefId, tr: DefId) -> String {
        let (name, tn) = (&self.program.def(def).name, &self.program.def(tr).name);
        let params: Vec<String> = match self.item_generics.get(&def) {
            Some(g) => g.own().iter().map(|p| format!("{}: {tn}", p.name)).collect(),
            None => Vec::new(),
        };
        let ty = if params.is_empty() { name.clone() } else { with_type_args(name, &params.join(", ")) };
        let l = self.lang;
        let method = match Some(tr) {
            t if t == l.clone => "Self .clone() { .. }",
            t if t == l.fmt => "u0 .fmt(&mut Formatter out) { .. }",
            t if t == l.eq => "u1 .eq(&Self other) { .. }",
            t if t == l.hash => "u0 .hash(&mut Hasher h) { .. }",
            t if t == l.ord => "Ordering .cmp(&Self other) { .. }",
            _ => "..",
        };
        format!("impl {tn} for {ty} {{ {method} }}")
    }

    /// The reason why `ty`, an instance of a struct or enum declared `@impl(tr)`, does not implement `tr`; `None` if
    /// it does, or if its declaration does not ask for `tr`.
    fn unmet_derived(&mut self, ty: TyId, tr: DefId) -> Option<UnmetDerived> {
        let (TyKind::Struct { def, args } | TyKind::Enum { def, args }) = self.kind_of(ty) else { return None };
        if !self.derives(def, tr) || self.implements(ty, tr) {
            return None;
        }
        for member in self.decl_members(def) {
            let inst = self.types.subst(member.ty, &args);
            if !self.is_derivable_member(inst, tr) {
                return Some(UnmetDerived { def, member, ty: inst });
            }
        }
        None
    }

    /// A trait with a method `name` that the declaration of `ty` asks for with `@impl(..)`, but which this instance
    /// does not implement (`b.clone()` for a `Box[S]` with an `S` without `Clone`).
    pub(super) fn unmet_derived_with_method(&mut self, ty: TyId, name: &str) -> Option<DefId> {
        self.derivable_traits().into_iter().find(|tr| self.trait_member(*tr, name).is_some() && self.unmet_derived(ty, *tr).is_some())
    }

    /// [`Checker::explain_unmet`] for the trait `tr` if there is one, else `d` with the `hint`.
    pub(super) fn explain_or_hint(&mut self, d: Diag, ty: TyId, tr: Option<DefId>, hint: impl AsRef<str>) -> Diag {
        match tr {
            Some(tr) => self.explain_unmet(d, ty, tr).unwrap_or_else(|d| d.hint(hint)),
            None => d.hint(hint),
        }
    }

    /// The members (fields, or payload fields of all variants) of the struct or enum `def` as declared.
    fn decl_members(&self, def: DefId) -> Vec<Member> {
        match (self.struct_items.get(&def), self.enum_items.get(&def)) {
            (Some(&(_, _, s)), _) => self.struct_members(def, s),
            (None, Some(&(_, _, e))) => self.enum_members(def, e),
            (None, None) => Vec::new(),
        }
    }

    /// Adds to `d`, an error that `ty` does not implement `tr` where it is used, why: the declaration of `ty` asks
    /// for `@impl(Tr)`, which covers only the instances whose members implement `Tr`, and the member that does not
    /// here (labels at the `@impl` argument and at the member); or a bound of its impl is not satisfied
    /// ([`Self::explain_unmet_impl`]). For an array, an optional or a tuple, the reason is that of the part that does
    /// not implement `tr`. `Err(d)` unchanged if neither is the reason.
    pub(super) fn explain_unmet(&mut self, d: Diag, ty: TyId, tr: DefId) -> Result<Diag, Diag> {
        self.explain_unmet_goal(d, ty, tr, &mut Vec::new())
    }

    /// [`Self::explain_unmet`]; the goals in `explained` are being explained already and are not the reason again.
    pub(super) fn explain_unmet_goal(
        &mut self,
        d: Diag,
        ty: TyId,
        tr: DefId,
        explained: &mut Vec<(TyId, DefId)>,
    ) -> Result<Diag, Diag> {
        let part = self.unmet_part(ty, tr);
        if explained.contains(&(part, tr)) {
            return Err(d);
        }
        explained.push((part, tr));
        let d = match self.unmet_derived(part, tr) {
            Some(u) => self.explain_unmet_derived(d, part, u, tr, explained),
            None => self.explain_unmet_impl(d, part, tr, explained)?,
        };
        if part == self.resolve(ty) {
            return Ok(d);
        }
        let (ts, ps, tn) = (self.ty_str(ty), self.ty_str(part), self.program.def(tr).name.clone());
        Ok(d.note(format!("`{ts}` implements `{tn}` only if `{ps}` does")))
    }

    /// Adds to `d`, an error that the instance `ty` of a type declared `@impl(tr)` does not implement `tr`, the
    /// member `u` that is the reason, and what to do about the type that misses the impl.
    fn explain_unmet_derived(
        &mut self,
        d: Diag,
        ty: TyId,
        u: UnmetDerived,
        tr: DefId,
        explained: &mut Vec<(TyId, DefId)>,
    ) -> Diag {
        let decl = self.program.def(u.def);
        let (module, name) = (decl.module, decl.name.clone());
        let tn = self.program.def(tr).name.clone();
        let (ts, ms) = (self.ty_str(ty), self.ty_str(u.ty));
        let parts = if self.enums.contains_key(&u.def) { "payloads" } else { "fields" };
        let mut d = d.note(format!(
            "`@impl({tn})` of `{name}` covers only the instances whose {parts} implement `{tn}`; {} of `{ts}` has type \
             `{ms}`, which does not",
            u.member.desc
        ));
        if let Some(at) = self.request_span(u.def, Some(tr)) {
            d = d.label(module, at, format!("`{name}` asks for `{tn}` here"));
        }
        let declared = self.ty_str(u.member.ty);
        let d = d.label(module, u.member.span, format!("{} is declared with type `{declared}`", u.member.desc));
        // the innermost type that misses `tr` is the one to fix (`S` in `Box[Box[S]]`)
        let culprit = self.unmet_culprit(ty, tr, &mut Vec::new()).unwrap_or(u.ty);
        let cs = self.ty_str(culprit);
        self.explain_unmet_impl(d, culprit, tr, explained)
            .unwrap_or_else(|d| d.hint(format!("implement `{tn}` for `{cs}`")))
    }

    /// The innermost part of `ty`, which does not implement `tr`, that is the reason: `S` for `[?S]`. It is `ty` itself
    /// if the language does not implement `tr` for such a type part by part.
    fn unmet_part(&mut self, ty: TyId, tr: DefId) -> TyId {
        let mut ty = self.resolve(ty);
        while let Some(part) = self.deciding_parts(ty, tr).into_iter().find(|p| !self.is_derivable_member(*p, tr)) {
            ty = self.resolve(part);
        }
        ty
    }

    /// The innermost type in `ty`, also in the members of types declared `@impl(tr)`, that does not implement `tr`
    /// although all its own parts do. `None` if every path to one leads through the types `visited`.
    fn unmet_culprit(&mut self, ty: TyId, tr: DefId, visited: &mut Vec<TyId>) -> Option<TyId> {
        let ty = self.resolve(ty);
        if visited.contains(&ty) {
            return None;
        }
        visited.push(ty);
        let mut parts = match self.kind_of(ty) {
            TyKind::Struct { def, args } | TyKind::Enum { def, args } if self.derives(def, tr) => self.member_tys(def, &args),
            _ => self.deciding_parts(ty, tr),
        };
        parts.retain(|p| !self.is_derivable_member(*p, tr));
        match parts.is_empty() {
            true => Some(ty),
            false => parts.into_iter().find_map(|p| self.unmet_culprit(p, tr, visited)),
        }
    }

    /// The parts of `ty` that decide whether the language implements `tr` for it: the elements of a sequence, the
    /// payload of an optional or owner, the members of a tuple, the representation of an `ext` type without an impl of
    /// its own. Empty where `ty` does not implement `tr` whatever its parts implement.
    fn deciding_parts(&mut self, ty: TyId, tr: DefId) -> Vec<TyId> {
        let l = self.lang;
        let is_one_of = |traits: &[Option<DefId>]| traits.contains(&Some(tr));
        match self.kind_of(ty) {
            TyKind::Slice { elem, .. } if is_one_of(&[l.fmt, l.eq, l.ord]) => vec![elem],
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) if is_one_of(&[l.fmt, l.eq, l.ord, l.clone]) => vec![elem],
            TyKind::Tuple(elems) if is_one_of(&[l.fmt, l.eq, l.clone]) => elems.to_vec(),
            TyKind::Optional(payload) if is_one_of(&[l.fmt]) => vec![payload],
            TyKind::Owner { target, .. } if is_one_of(&[l.fmt, l.clone]) => vec![target],
            TyKind::Ext { .. } if !self.may_have_own_impl(ty, tr) => self.ext_repr(ty).into_iter().collect(),
            _ => Vec::new(),
        }
    }

    /// The traits requested with `@impl(..)` of the struct or enum `def` named `name` with the `members`, checked
    /// against its members (`Clone` also against links, D138).
    pub(super) fn check_derived_traits(&mut self, def: DefId, name: &ast::Ident, members: &[Member]) {
        if let Some(clone) = self.lang.clone.filter(|_| self.derived_clone.contains(&def))
            && !self.check_derived_clone_links(def, name, members)
        {
            self.check_derived_fields(def, &name.name, members, clone, "the implicit `clone` clones every field");
        }
        if let Some(fmt) = self.lang.fmt.filter(|_| self.derived_fmt.contains(&def)) {
            self.check_derived_fields(def, &name.name, members, fmt, "the implicit `fmt` writes every field");
        }
        if let Some(eq) = self.lang.eq.filter(|_| self.derived_eq.contains(&def)) {
            self.check_derived_fields(def, &name.name, members, eq, "the implicit `eq` compares every field");
        }
        if let Some(hash) = self.lang.hash.filter(|_| self.derived_hash.contains(&def)) {
            self.check_derived_fields(def, &name.name, members, hash, "the implicit `hash` hashes every field");
        }
        if let Some(ord) = self.lang.ord.filter(|_| self.derived_ord.contains(&def)) {
            let does = "the implicit `cmp` compares every field in declaration order (lexicographic order)";
            self.check_derived_fields(def, &name.name, members, ord, does);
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
        let at = self.request_span(def, self.lang.clone).unwrap_or(self.program.def(def).span);
        let msg = format!("`Clone` cannot be implemented for `{name}`: it has fields that hold links");
        let mut d = self.err(at, msg);
        if let Some(clone) = self.lang.clone {
            d = self.explain_inherited(d, def, clone);
        }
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

}
