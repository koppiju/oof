//! Calls `Name(..)` of types that are made from other types (`docs/language-reference/src/items/ext.md#conversions`,
//! `items/modules.md#type-aliases`): `Meters(100)` converts a value of the original type into an extension type, like
//! `as` does, and an alias stands for the constructors of its type.
//!
//! A call has one meaning: an extension type of a struct or an enum has the constructors of that type, so the call
//! takes their arguments, and a value of the original type is converted with `as`. Every other extension type has no
//! constructors, and the call converts one value.

use super::Expect;
use super::overloads::{Cand, CandGenerics, CandParam};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::{Checker, path_str};

impl Checker<'_> {
    /// The call `Name(args)` of the extension type `ext` with the type arguments `explicit` (none: inferred), written
    /// at `at` (the callee and the whole call).
    pub(super) fn call_ext(
        &mut self,
        ext: DefId,
        explicit: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        at: (Span, Span),
        origin: ast::NodeId,
    ) -> ExprId {
        let original = self.exts.get(&ext).map_or(self.common.error, |s| s.repr);
        match self.kind_of(original) {
            TyKind::Error => self.reject_call(args, at.1, origin),
            TyKind::Struct { .. } | TyKind::Enum { .. } => {
                let v = self.call_ctor_named(ext, original, explicit, args, Expect::None, at.1, origin);
                self.as_ext_value(ext, v)
            }
            _ if self.has_constructors(original) => {
                // an extension type of an extension type of a struct
                let inner = self.call_type(ext, original, explicit, args, Expect::None, at, origin);
                self.as_ext_value(ext, inner)
            }
            _ => self.call_conversion(ext, original, explicit, args, ex, at, origin),
        }
    }

    /// The call `Name(args)` of the type alias `alias`: what the call of its type does.
    pub(super) fn call_alias(
        &mut self,
        alias: DefId,
        explicit: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        at: (Span, Span),
        origin: ast::NodeId,
    ) -> ExprId {
        let ty = self.alias_ty(alias);
        self.call_type(alias, ty, explicit, args, ex, at, origin)
    }

    /// The call `name(args)` where `name` (an alias or an extension type) stands for the type `ty`, given in terms of
    /// the type parameters of `name`.
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    fn call_type(
        &mut self,
        name: DefId,
        ty: TyId,
        explicit: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        at: (Span, Span),
        origin: ast::NodeId,
    ) -> ExprId {
        match self.kind_of(ty) {
            TyKind::Error => self.reject_call(args, at.1, origin),
            TyKind::Struct { .. } | TyKind::Enum { .. } => {
                self.call_ctor_named(name, ty, explicit, args, ex, at.1, origin)
            }
            TyKind::Ext { def, args: of_ext } => {
                let Some(known) = self.known_args(name, &of_ext, &explicit, at.1) else {
                    return self.reject_call(args, at.1, origin);
                };
                self.call_ext(def, known, args, ex, at, origin)
            }
            TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char => {
                self.call_primitive_ctor(ty, args, at.1, origin)
            }
            _ => {
                let (n, ts) = (self.program.def(name).name.clone(), self.ty_str_expanded(ty));
                let label = self.def_label(name, format!("`{n}` is declared here as a name of `{ts}`"));
                let d = self
                    .err(at.0, format!("`{n}` has no constructor to call"))
                    .with_label(label)
                    .note(format!("`{n}` is another name of the type `{ts}`, and only structs, enums, numbers and extension types can be called"))
                    .hint(format!("write a value of the type, and declare the variable with it: `{n} x = ..`"));
                self.emit(d);
                self.reject_call(args, at.1, origin)
            }
        }
    }

    /// Whether a value of `ty` is built by constructors: it is a struct or an enum, or an extension type of one.
    fn has_constructors(&mut self, mut ty: TyId) -> bool {
        while let Some(repr) = self.ext_repr(ty) {
            ty = repr;
        }
        matches!(self.kind_of(ty), TyKind::Struct { .. } | TyKind::Enum { .. })
    }

    /// The constructor call of the struct or enum type `ty` through `name`, in terms of whose type parameters `ty` is
    /// given (`use Pair[T, u8] as Half[T]`: `Half(1, 2)` builds a `Pair[_, u8]`).
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    fn call_ctor_named(
        &mut self,
        name: DefId,
        ty: TyId,
        explicit: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let (def, is_enum) = match self.kind_of(ty) {
            TyKind::Struct { def, .. } => (def, false),
            TyKind::Enum { def, .. } => (def, true),
            _ => unreachable!("a type with constructors"),
        };
        let of_type = self.type_args_of(ty);
        let infers = !self.generics_of(name).is_empty() && explicit.is_empty() && !self.is_identity(name, &of_type);
        if !infers {
            self.check_explicit_count(name, explicit.len(), span);
            let known = match explicit.is_empty() && !self.generics_of(name).is_empty() {
                true => vec![],
                false => of_type.iter().map(|t| self.types.subst(*t, &explicit)).collect(),
            };
            return match is_enum {
                true => self.call_enum_ctor(def, known, args, ex, span, origin),
                false => self.call_ctor(def, known, args, ex, span, origin),
            };
        }
        if is_enum && self.ctors_of(def).is_empty() {
            return self.call_enum_ctor(def, vec![], args, ex, span, origin);
        }
        // the candidates in terms of the type parameters of `name`; a constructor with type parameters of its own
        // has no such form
        let candidates = self.ctor_cands(def, &[], Expect::None, args, span);
        let mut named = Vec::new();
        for c in candidates.into_iter().filter(|c| c.generic.as_ref().is_none_or(|g| g.known.len() == of_type.len())) {
            let params = c.params.into_iter().map(|p| CandParam { ty: self.types.subst(p.ty, &of_type), ..p }).collect();
            let generic = self.cand_generics(name, &[], ty, ex);
            let generic = generic.map(|g| CandGenerics { of_ctor: Some(of_type.clone()), ..g });
            named.push(Cand { def: c.def, params, generic });
        }
        let called = self.program.def(name).name.clone();
        let Some(resolved) = self.resolve_overload(&called, &named, args, span) else {
            return self.error_expr(span, origin);
        };
        self.finish_ctor_call(def, named[resolved.cand].def, resolved, span, origin)
    }

    /// The call `Name(x)` of the extension type `ext` made from `original`: the conversion of `x`, which `as` would
    /// do, too. The argument is checked like that of a function with a parameter of the original type.
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    fn call_conversion(
        &mut self,
        ext: DefId,
        original: TyId,
        explicit: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        (callee, span): (Span, Span),
        origin: ast::NodeId,
    ) -> ExprId {
        let name = self.program.def(ext).name.clone();
        let generics = self.generics_of(ext);
        let own = self.identity_args(&generics);
        let ty = self.types.intern(TyKind::Ext { def: ext, args: own });
        if !self.ext_converts(original, ty, true, false) {
            self.report_forbidden_conversion(ext, original, callee);
            return self.reject_call(args, span, origin);
        }
        if args.len() != 1 || args[0].name.is_some() {
            let os = self.ty_str(original);
            let label = self.def_label(ext, format!("`{name}` is made from `{os}` here"));
            let d = self
                .err(span, format!("`{name}(..)` takes exactly one positional argument"))
                .with_label(label)
                .note(format!("`{name}(x)` converts the value `x` of type `{os}` to `{name}`"))
                .hint(format!("pass one value: `{name}(x)`"));
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        self.check_explicit_count(ext, explicit.len(), span);
        let generic = self.cand_generics(ext, &explicit, ty, ex);
        let param = CandParam { name: "value".to_string(), ty: original, default: None };
        let candidate = Cand { def: ext, params: vec![param], generic };
        let Some(resolved) = self.resolve_overload(&name, &[candidate], args, span) else {
            return self.error_expr(span, origin);
        };
        let mut ty_args = resolved.ty_args;
        self.require_bounds(ext, &generics, &mut ty_args, span);
        let ty = self.types.subst(ty, &ty_args);
        self.add_expr(ExprKind::Coerce { kind: Coercion::Reinterpret, expr: resolved.args[0] }, ty, span, origin)
    }

    /// Reports the call of the extension type `ext`, made from `original`, where its values cannot be converted.
    fn report_forbidden_conversion(&mut self, ext: DefId, original: TyId, callee: Span) {
        let (name, os) = (self.program.def(ext).name.clone(), self.ty_str(original));
        let module = self.program.module(self.program.def(ext).module).display_name().to_string();
        let label = self.def_label(ext, format!("`{name}` is declared here without `@explicit` or `@implicit`"));
        let d = self
            .err(callee, format!("a value of type `{os}` cannot be converted to `{name}` here"))
            .with_label(label)
            .note(format!("`{name}(x)` is the conversion `x as {name}`, which only the module `{module}` may do: it decides how values of `{name}` are made"))
            .hint(format!("call a function of `{name}` that makes the value, or declare the type `@explicit`"));
        self.emit(d);
    }

    /// Reports `path` with the type arguments `written` if it names a member of a type through an alias that sets some
    /// of the type's arguments and leaves others open: `Half::of` with `use Gen[T, u8] as Half[T]`. Those that are open
    /// can't be inferred without forgetting those that the alias sets. Returns whether it does.
    pub(super) fn misses_alias_args(&mut self, path: &ast::Path, written: &[ast::Type]) -> bool {
        let [first @ .., _] = path.segments.as_slice() else { return false };
        if first.is_empty() || !written.is_empty() {
            return false;
        }
        let prefix = ast::Path { segments: first.to_vec(), span: path.span };
        let alias = match self.lookup_path(&prefix) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::TypeAlias => d,
            _ => return false,
        };
        let ty = self.alias_ty(alias);
        let of_type = match self.kind_of(ty) {
            TyKind::Ext { args, .. } => args,
            _ => self.type_args_of(ty),
        };
        if self.generics_of(alias).is_empty() || of_type.is_empty() || self.is_identity(alias, &of_type) {
            return false;
        }
        self.report_unknown_alias_args(path, alias, ty);
        true
    }

    /// The type arguments `of_type`, in terms of the type parameters of `name`, for the arguments `explicit` of
    /// `name`; none if they are inferred. `None` after reporting that they cannot be.
    fn known_args(&mut self, name: DefId, of_type: &[TyId], explicit: &[TyId], span: Span) -> Option<Vec<TyId>> {
        self.check_explicit_count(name, explicit.len(), span);
        if self.generics_of(name).is_empty() || !explicit.is_empty() {
            return Some(of_type.iter().map(|t| self.types.subst(*t, explicit)).collect());
        }
        if self.is_identity(name, of_type) {
            return Some(vec![]);
        }
        let n = self.program.def(name).name.clone();
        let label = self.def_label(name, format!("`{n}` is declared here"));
        let d = self
            .err(span, format!("the type arguments of `{n}` are missing"))
            .with_label(label)
            .note(format!("`{n}` sets some of the type arguments of its type, so they cannot be inferred from the call"))
            .hint(format!("write them: `{n}[..](..)`"));
        self.emit(d);
        None
    }

    fn report_unknown_alias_args(&mut self, path: &ast::Path, alias: DefId, ty: TyId) {
        let (name, ts) = (self.program.def(alias).name.clone(), self.ty_str_expanded(ty));
        let label = self.def_label(alias, format!("`{name}` is declared here"));
        let d = self
            .err(path.span, format!("the type arguments of `{name}` are missing"))
            .with_label(label)
            .note(format!("`{name}` stands for `{ts}`, which sets some of the type arguments, so they cannot be inferred from the call"))
            .hint(format!("write them after the name: `{name}[..]::{}`", path_str(path).rsplit("::").next().unwrap_or_default()));
        self.emit(d);
    }

    /// Whether `args` are the type parameters of `name` themselves, in their order: then `name` has the type
    /// arguments of its type.
    fn is_identity(&mut self, name: DefId, args: &[TyId]) -> bool {
        let generics = self.generics_of(name);
        self.identity_args(&generics) == args
    }

    /// The built-in type that the single name `name` denotes as a type alias (`use u32 as Word`: `Word::MAX`).
    pub(in crate::passes::type_checker) fn builtin_type_alias(&mut self, name: &str) -> Option<TyId> {
        let alias = match self.program.lookup(self.module, name)? {
            Binding::Def(d) if self.program.def(d).kind == DefKind::TypeAlias => d,
            _ => return None,
        };
        let ty = self.alias_ty(alias);
        super::is_builtin_receiver(&self.kind_of(ty)).then_some(ty)
    }
}
