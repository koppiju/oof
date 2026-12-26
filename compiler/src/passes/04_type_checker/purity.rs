//! The rules of `@pure` (D213; book: `items/capabilities.md#pure-functions-pure`) that the source shows: the
//! signature of a `@pure` function takes no mutable link, its body reads no mutable, `@tls` or `sync` global, and an
//! implementation of a `@pure` trait member is `@pure` itself. What a body calls is checked on the MIR of the
//! monomorphized program, which shows every call (`report::capabilities::purity`): purity is followed along calls,
//! so a condition may also call a function without the attribute ([`Checker::pure_callee`]).

use super::Checker;
use super::conditions::{CondScope, PRECONDITION};
use crate::datastructures::capabilities::{CapDecl, Capability, Caps};
use crate::datastructures::ir::ast::{self, DeclModifier};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{ParamSig, PureUse};
use crate::datastructures::types::ty::{TyId, TyKind, Types};
use crate::utils::diag::Diag;

/// What a `@pure` function promises, for the notes of the errors.
pub(super) const PURE_NOTE: &str = "a `@pure` function has no side effects: it writes nothing its caller can see, \
                                    reads no mutable global, does no I/O, never waits or locks, nor does anything it \
                                    calls, so that conditions and `assume` may call it";

/// Why the code being checked must be pure.
#[derive(Clone, Copy)]
enum PureDecl {
    /// the function is declared `@pure` by the attribute here
    Attr(Span),
    /// the function implements this `@pure` trait member
    Member(DefId),
    /// a lambda converted to a `@pure` function type
    Lambda,
}

impl Checker<'_> {
    /// The capabilities the code being checked must keep (D170, D213), with the declaration if it is a function's (a
    /// lambda converted to a function type with capabilities has none). A `context` block runs on its own thread
    /// and declares nothing.
    pub(super) fn required_caps(&self) -> (Caps, Option<CapDecl>) {
        if self.b.context_depth > 0 {
            return (Caps::NONE, None);
        }
        match self.b.lambda {
            Some(cx) => (cx.caps, None),
            None => {
                let sig = self.b.owner.and_then(|o| self.fns.get(&o));
                (sig.map(|s| s.caps.caps).unwrap_or_default(), sig.map(|s| s.caps.clone()))
            }
        }
    }

    /// Why the code being checked must be pure, if it must.
    fn pure_declaration(&self) -> Option<PureDecl> {
        let (caps, decl) = self.required_caps();
        if !caps.contains(Capability::Pure) {
            return None;
        }
        Some(match decl {
            Some(d) if let Some(at) = d.attr(Capability::Pure) => PureDecl::Attr(at),
            Some(CapDecl { pure_member: Some(m), .. }) => PureDecl::Member(m),
            _ => PureDecl::Lambda,
        })
    }

    /// The error `msg` about code that must be pure (`why`), labelled with the declaration of its purity.
    fn pure_error(&self, span: Span, why: PureDecl, msg: &str) -> Diag {
        let (subject, label) = match why {
            PureDecl::Attr(at) => ("this `@pure` function", Some(self.here(at, "`@pure` is declared here"))),
            PureDecl::Member(m) => (
                "this implementation of a `@pure` trait member",
                Some(self.def_label(m, "the trait member is declared `@pure` here")),
            ),
            PureDecl::Lambda => ("this lambda, converted to a `@pure` function type,", None),
        };
        self.err(span, format!("{subject} {msg}")).with_label_opt(label)
    }

    /// Reports the mutable link parameters and the `mut` receiver of a function declared `@pure` (`decl`): a write
    /// through them would change what the caller sees.
    pub(super) fn check_pure_sig(&mut self, decl: &CapDecl, sig: &ast::FnSig, params: &[ParamSig]) {
        let Some(at) = decl.attr(Capability::Pure) else { return };
        if sig.receiver.is_some_and(|r| r.mutable) {
            let d = self
                .err(sig.name.span, format!("the `@pure` method `{}` has a `mut` receiver", sig.name.name))
                .local_label(at, "`@pure` is declared here")
                .note(PURE_NOTE)
                .hint("take `this` as a shared link (`.name(..)`) and return the changed value, or remove `@pure`");
            self.emit(d);
        }
        for (p, ast_p) in params.iter().zip(&sig.params) {
            let Some(link) = self.mutable_link_in(p.ty) else { continue };
            let ts = self.ty_str(link);
            let what = match link == p.ty {
                true => format!("is the mutable link `{ts}`"),
                false => format!("holds the mutable link `{ts}`"),
            };
            let hint = match self.links_shared(link) {
                true => "read the shared storage in a `lock` block before the call, pass the value and write the result \
                         back in another one, or remove `@pure`",
                false => "pass the value (or a shared link `&T`, a slice `[]T`) instead of a mutable link and return the \
                          changed value, or remove `@pure`",
            };
            let d = self
                .err(ast_p.ty.span, format!("the parameter `{}` of a `@pure` function {what}", p.name))
                .local_label(at, "`@pure` is declared here")
                .note(PURE_NOTE)
                .hint(hint);
            self.emit(d);
        }
    }

    /// Whether a condition or an `assume` may call `f` at `span` (D213): `f` is declared `@pure`, or it may be shown
    /// pure after MIR construction — it has a body, is not generic and takes no mutable link. Such a call is recorded
    /// ([`Typed::pure_uses`](crate::datastructures::types::sigs::Typed::pure_uses)); the purity check reports it if
    /// `f` or anything it calls has side effects.
    pub(super) fn pure_callee(&mut self, f: DefId, span: Span) -> bool {
        let Some(sig) = self.fns.get(&f).cloned() else { return false };
        if sig.caps.caps.contains(Capability::Pure) {
            return true;
        }
        let mut tys = sig.params.iter().map(|p| p.ty).chain([sig.ret]).chain(sig.self_ty);
        let inferable = !sig.is_extern
            && sig.receiver != Some(true)
            && !tys.any(|t| self.types.has_params(t))
            && !sig.params.iter().any(|p| self.mutable_link_in(p.ty).is_some());
        if inferable {
            self.pure_uses.push(PureUse { callee: f, module: self.module, span });
        }
        inferable
    }

    /// Whether a precondition of the library may call the generic function `f`, which does not declare `@pure`, and
    /// leave its purity to each instance: an instance whose call has side effects (a `Hash` of the key type that
    /// prints) drops the precondition (`report::capabilities::purity::drop_impure_preconditions`), so that a `@pure` declaration does
    /// not demand purity of what the program plugs in. The rules of the signature are those of [`Self::pure_callee`].
    pub(super) fn pure_per_instance(&mut self, f: DefId, scope: &CondScope) -> bool {
        let Some(sig) = self.fns.get(&f).cloned() else { return false };
        let library = self.program.module(self.module).is_library();
        library
            && scope.what == PRECONDITION
            && !sig.is_extern
            && sig.receiver != Some(true)
            && !sig.params.iter().any(|p| self.mutable_link_in(p.ty).is_some())
    }

    /// The first mutable link, mutable slice, mutable raw pointer or writable `sync` link stored in a value of type
    /// `ty` (a shared link's target cannot be written through it).
    fn mutable_link_in(&mut self, ty: TyId) -> Option<TyId> {
        let writable = |types: &Types, k: &TyKind| {
            types.writable_target(k).is_some() || matches!(k, TyKind::Sync { writable: true, .. })
        };
        self.first_stored(ty, &writable)
    }

    /// The first type `found` selects that is stored in a value of type `ty`: the type itself, or one inside it
    /// through fields, payloads, elements, optionals, owners, results and futures (not through links).
    pub(super) fn first_stored(&mut self, ty: TyId, found: &dyn Fn(&Types, &TyKind) -> bool) -> Option<TyId> {
        let mut seen = Vec::new();
        let mut pending = vec![ty];
        while let Some(t) = pending.pop() {
            if seen.contains(&t) {
                continue;
            }
            seen.push(t);
            let kind = self.kind_of(t);
            if found(&self.types, &kind) {
                return Some(t);
            }
            match kind {
                TyKind::Owner { target: x, .. }
                | TyKind::Buffer(x)
                | TyKind::Optional(x)
                | TyKind::Array { elem: x, .. }
                | TyKind::Future(x) => pending.push(x),
                TyKind::Result { ok, err } => pending.extend([ok, err]),
                TyKind::Tuple(elems) => pending.extend(elems),
                TyKind::Struct { def, args } | TyKind::Enum { def, args } => {
                    let members = self.member_tys(def, &args);
                    pending.extend(members);
                }
                TyKind::Ext { .. } => pending.extend(self.ext_repr(t)),
                TyKind::EnumSet(set) => {
                    pending.extend(set.values);
                    for atom in set.atoms {
                        let members = self.member_tys(atom, &[]);
                        pending.extend(members);
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// Reports a read of the global `g` (named `name` at `span`) in code that must be pure, unless the global is
    /// constant: immutable, not `@tls` and not `sync`.
    pub(super) fn check_pure_global(&mut self, g: DefId, name: &str, span: Span) {
        let Some(why) = self.pure_declaration() else { return };
        let modifier = self.static_items.get(&g).map(|(_, _, s)| s.modifier);
        let kind = match modifier {
            Some(DeclModifier::Mut) => "mutable",
            Some(DeclModifier::Sync) => "`sync`",
            _ if self.is_tls_static(g) => "thread-local",
            _ => return self.check_pure_constant(g, name, span, why),
        };
        let label = self.def_label(g, format!("`{name}` is declared here"));
        let d = self
            .pure_error(span, why, &format!("reads the {kind} global `{name}`"))
            .with_label(label)
            .note(format!("{PURE_NOTE}; the value of a {kind} global may differ between two calls with the same arguments"))
            .hint(format!("pass the value of `{name}` as a parameter, or remove `@pure`"));
        self.emit(d);
    }

    /// Reports a read of the immutable global `g` whose value reaches memory outside itself (an owner, a link, a raw
    /// pointer, a growable array): that memory may change, so only globals whose whole value is constant may be read
    /// by pure code.
    fn check_pure_constant(&mut self, g: DefId, name: &str, span: Span, why: PureDecl) {
        let ty = self.static_tys.get(&g).copied().unwrap_or(self.common.error);
        let indirect = |_: &Types, k: &TyKind| {
            matches!(
                k,
                TyKind::Owner { .. }
                    | TyKind::Link { .. }
                    | TyKind::Slice { .. }
                    | TyKind::Raw { .. }
                    | TyKind::Buffer(_)
                    | TyKind::Sync { .. }
                    | TyKind::Fn(_)
                    | TyKind::Param { .. }
            )
        };
        let Some(part) = self.first_stored(ty, &indirect) else { return };
        let (ts, ps) = (self.ty_str(ty), self.ty_str(part));
        let label = self.def_label(g, format!("`{name}` is declared here with type `{ts}`"));
        let d = self
            .pure_error(span, why, &format!("reads the global `{name}`, which holds `{ps}`"))
            .with_label(label)
            .note(format!(
                "{PURE_NOTE}; `{name}` itself never changes, but the memory its `{ps}` reaches may be written between two \
                 calls with the same arguments"
            ))
            .hint(format!("pass `{name}` (or the value read from it) as a parameter, or remove `@pure`"));
        self.emit(d);
    }

    /// Makes every implementation of a `@pure` trait member `@pure` (checked like a declared one): a call through
    /// the trait relies on the member's promise.
    pub(super) fn inherit_purity(&mut self) {
        let pairs: Vec<(DefId, DefId)> =
            self.trait_impls.iter().flat_map(|i| i.members.iter().map(|(m, f)| (*m, *f))).collect();
        let pure = |c: &Checker, d: DefId| c.fns.get(&d).is_some_and(|s| s.caps.caps.contains(Capability::Pure));
        for (member, f) in pairs {
            if pure(self, member)
                && !pure(self, f)
                && let Some(sig) = self.fns.get_mut(&f)
            {
                sig.caps.caps.insert(Capability::Pure);
                sig.caps.pure_member = Some(member);
            }
        }
    }
}
