//! Calls of functions, function pointers, constructors and trait functions (`docs/language-reference/src/expr/calls.md`); method
//! calls are in `methods.rs`, the overload resolution is in `overloads.rs`. A call of a fallible function has the
//! type `Result` and must be handled (`errors.rs`).
//!
//! A call of a generic function or constructor infers its type arguments (`generics.rs`) unless they are given
//! explicitly (`f[T](..)`, `Pair[A, B](..)`; for an associated function of a generic type, the explicit list
//! covers the type's parameters first). A call of a trait function (`Tr::f(..)`, `T::f(..)` for a type parameter
//! `T`, `Self::f(..)`, `S::f(..)` for a type `S` implementing the trait) is a call of the trait member with the
//! `Self` type as its type argument; monomorphization selects the implementing function.
//!
//! A constructor call `T(..)` chooses among the user-defined constructors `Self init(..)` of `T` (`ctors.rs`) and
//! its field-wise constructor; `Self(..)` in an impl of `T` is always the field-wise constructor (D71).

use super::memory::is_builtin_receiver;
use super::arg_matching::{accepts_args, arg_count_msg};
use super::overloads::{Cand, ResolvedCall};
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, InPlace, Intrinsic};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{FnTy, TyId, TyKind};
use crate::passes::parser::looks_like_type;
use crate::passes::resolver::{Binding, Layer, Library, print_stream};
use crate::utils::diag::{Diag, Fix};
use crate::passes::type_checker::ctors::CTOR_NAME;
use crate::passes::type_checker::types::primitive;
use crate::passes::type_checker::{Checker, name_span, path_str, plural};

/// Where a call of a named function or constructor is written.
#[derive(Clone, Copy)]
pub(super) struct CallSite {
    /// the whole call
    pub(super) span: Span,
    /// the name of the function or type: what it may name is decided here, also if a generator put the parts of the call
    /// together
    pub(super) name: Span,
    pub(super) origin: ast::NodeId,
}

/// The leading type arguments of a function that are known from the path naming it.
#[derive(Debug, Clone, Default)]
pub(super) struct PathArgs {
    args: Vec<TyId>,
    /// whether they are written in the path and so are all of them; otherwise they are those of the type that the
    /// path names in its own scope (`Self`, a type declared inside a struct), and the function's own are inferred
    written: bool,
}

impl PathArgs {
    /// Those of the type that the path names, `args`.
    fn of_type(args: Vec<TyId>) -> PathArgs {
        PathArgs { args, written: false }
    }
}

impl<'p> Checker<'p> {
    pub(super) fn check_call(
        &mut self,
        callee: &ast::Expr,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let named = match &unparen(callee).kind {
            ast::ExprKind::Path { path, type_args } if !self.is_local_path(path) => Some((path.clone(), type_args.clone())),
            ast::ExprKind::Index { base, index } => self.bracket_type_args(base, index),
            _ => None,
        };
        if let Some((path, type_args)) = named {
            if self.reject_nested_type_args(&path, &type_args, callee.span) || self.misses_alias_args(&path, &type_args) {
                return self.reject_call(args, span, origin);
            }
            let known = PathArgs { args: self.leading_args(&path, &type_args), written: !type_args.is_empty() };
            if let Some(call) = self.check_named_call(callee, &path, known, args, ex, span, origin) {
                return call;
            }
        }
        self.check_indirect_call(callee, args, span, origin)
    }

    /// True if `path` is the name of a local variable.
    pub(super) fn is_local_path(&self, path: &ast::Path) -> bool {
        path.segments.len() == 1 && self.local_at(&path.segments[0].name, path.segments[0].span).is_some()
    }

    /// `base[index]` where `base` names a function, a type or a variant rather than a value: the brackets are its
    /// type arguments (`max[u32]`, `Pair[u8]`; D70, `docs/language-reference/src/types/generics.md`). Returns the path and the type
    /// arguments, or `None` for an index (of a local or global variable). An argument that is not a type is reported,
    /// and the type arguments are then left to inference.
    pub(super) fn bracket_type_args(
        &mut self,
        base: &ast::Expr,
        index: &ast::Expr,
    ) -> Option<(ast::Path, Vec<ast::Type>)> {
        let ast::ExprKind::Path { path, type_args } = &unparen(base).kind else { return None };
        if !type_args.is_empty() || self.is_local_path(path) {
            return None;
        }
        let names_value = match self.lookup_path(path)? {
            Binding::Def(d) => self.program.def(d).kind == DefKind::Static,
            Binding::Fns(_) => false,
            Binding::Module(_) => true,
        };
        if names_value {
            return None;
        }
        let type_args = match index.as_type() {
            Some(t) => vec![t],
            None => {
                let name = path_str(path);
                let d = self
                    .err(index.span, format!("expected a type: the brackets after `{name}` hold its type arguments"))
                    .hint(format!("write a type, e.g. `{name}[i32](..)`, or call `{name}` without brackets"));
                self.emit(d);
                vec![]
            }
        };
        Some((path.clone(), type_args))
    }

    /// A call of a named function, constructor, trait function or primitive conversion (`u32(x)`); `None` if the
    /// path names a global variable (which may hold a function pointer).
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    fn check_named_call(
        &mut self,
        callee: &ast::Expr,
        path: &ast::Path,
        known: PathArgs,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let PathArgs { args: leading, written } = known;
        let site = CallSite { span, name: name_span(path), origin };
        if let [segment] = path.segments.as_slice()
            && let Some(kind) = primitive(&segment.name)
        {
            let ty = self.types.intern(kind);
            return Some(self.call_primitive_ctor(ty, args, span, origin));
        }
        if let [ty, f] = path.segments.as_slice()
            && (self.is_builtin_future(&ty.name) || self.is_retired_promise(&ty.name))
        {
            if self.is_retired_promise(&ty.name) {
                self.report_promise_renamed(ty.span);
            }
            return Some(self.call_future_fn(f, args, span, origin));
        }
        if let Some((ty, fs)) = self.primitive_assoc_fns(path) {
            if self.reject_constant_call(path, &fs, callee.span) {
                return Some(self.reject_call(args, span, origin));
            }
            let known = fs.first().and_then(|f| self.impl_args_for(*f, ty)).unwrap_or_default();
            return Some(self.call_fns(&path_str(path), &fs, &PathArgs::of_type(known), args, ex, site));
        }
        if let [m, f] = path.segments.as_slice()
            && (m.name == "context" || m.name == "thread" && f.name == "cancelled" && self.names_std_thread(m.span))
        {
            return Some(self.call_cancelled(m, f, args, span, origin));
        }
        if let Some(call) = self.check_self_ctor_call(path, written.then_some(leading.as_slice()), args, ex, site) {
            return Some(call);
        }
        let name = path_str(path);
        match self.variant_by_path(path, "", callee.span) {
            // a variant with a payload named through a union enum or set alias (`X::V(..)`) builds a value of it
            Ok(Some((id, via))) => {
                let v = self.call_variant(id, &name, leading, args, Expect::None, span, origin);
                return Some(self.try_coerce_in_place(v, via).unwrap_or(v));
            }
            Err(()) => return Some(self.reject_call(args, span, origin)),
            Ok(None) => {}
        }
        let Ok(found) = self.value_path(path, ex) else { return Some(self.reject_call(args, span, origin)) };
        let call = match found {
            Some(Binding::Fns(fs))
                if self.reject_ctor_path(path, &fs, callee.span) || self.reject_constant_call(path, &fs, callee.span) =>
            {
                self.reject_call(args, span, origin)
            }
            Some(Binding::Fns(fs)) => {
                let known = PathArgs { args: self.args_of_path(path, &fs, &leading), written };
                let before = self.diags.list.len();
                let call = self.call_fns(&name, &fs, &known, args, ex, site);
                self.note_changed_signature(&fs, before);
                call
            }
            Some(Binding::Def(d)) => match self.program.def(d).kind {
                DefKind::Struct => self.call_ctor(d, leading, args, ex, site),
                DefKind::Enum => self.call_enum_ctor(d, leading, args, ex, site),
                DefKind::Extension => {
                    self.call_ext(d, leading, args, ex, site)
                }
                DefKind::TypeAlias => {
                    self.call_alias(d, leading, args, ex, site)
                }
                DefKind::Variant => {
                    let known = self.args_of_variant_path(path, d, &leading);
                    match self.ext_prefix(path) {
                        // a variant named through an `ext` type is a value of it (D150)
                        Some(ext) => {
                            let v = self.call_variant(d, &name, known, args, Expect::None, span, origin);
                            self.as_ext_value(ext, v)
                        }
                        None => self.call_variant(d, &name, known, args, ex, span, origin),
                    }
                }
                DefKind::Static => return None,
                DefKind::AssocFn if self.member_trait(d).is_some() => {
                    let known_self = if path.segments[0].name == "Self" { self.self_ty } else { None };
                    self.call_trait_fn(d, known_self, args, ex, span, origin)
                }
                _ => {
                    let kind = self.program.def(d).kind;
                    let label = self.def_label(d, format!("`{name}` is declared here as {}", kind.described()));
                    let d = self
                        .err(callee.span, format!("`{}` is not a function", name))
                        .with_label(label)
                        .hint("call a function, a constructor or a variant with a payload");
                    self.emit(d);
                    self.reject_call(args, span, origin)
                }
            },
            Some(Binding::Module(_)) => {
                let d = self
                    .err(callee.span, format!("`{}` is a module, not a function", name))
                    .hint(format!("call a function of the module: `{name}::f(..)`"));
                self.emit(d);
                self.reject_call(args, span, origin)
            }
            None => match self.type_path_trait_fn(path) {
                Ok(Some((member, self_ty))) => self.call_trait_fn(member, Some(self_ty), args, ex, span, origin),
                Ok(None) if self.reports_unknown_module(path, callee.span) => self.reject_call(args, span, origin),
                Ok(None) if path_str(path) == "panic" => {
                    self.report_panic_call(callee.span, args, span);
                    self.reject_call(args, span, origin)
                }
                Ok(None) => {
                    self.report_unknown_function(path, ex, callee.span);
                    self.reject_call(args, span, origin)
                }
                Err(()) => self.reject_call(args, span, origin),
            },
        };
        Some(call)
    }

    /// Reports a call of `panic` (the callee written at `callee`, the call at `call`), which oof does not have: a
    /// program aborts with a message by throwing it with `!!`, `oof "msg"!!`.
    fn report_panic_call(&mut self, callee: Span, args: &[ast::Arg], call: Span) {
        let d = self
            .err(callee, "cannot find function `panic`: oof aborts with `!!`")
            .note("`oof e!!` aborts the program with the error `e` (a message, or a variant `oof::V!!`) instead of \
                   throwing it to the caller; `f()!!` aborts when the call `f()` fails")
            .hint("abort with a message: `oof \"message\"!!`");
        let d = match args {
            [arg] if arg.name.is_none() => {
                let msg = self.source_text(arg.value.span);
                d.fix(Fix::replace(format!("write `oof {msg}!!`"), call, format!("oof {msg}!!")))
            }
            _ => d,
        };
        self.emit(d);
    }

    /// Reports that the callee `path` (written at `span`) names no function, with the hint that fits it.
    fn report_unknown_function(&mut self, path: &ast::Path, ex: Expect, span: Span) {
        if let Some(d) = self.sibling_in_default(&path_str(path), span) {
            return self.emit(d);
        }
        let d = self.err(span, format!("cannot find function `{}` in this scope", path_str(path)));
        let d = match self.hidden_nested_type(d, path, ex.naming_ty()) {
            Ok(explained) => return self.emit(explained),
            Err(d) => d,
        };
        let d = match (self.type_member_of_module(path), self.former_function(path)) {
            (Some(member), _) => self.type_member_hint(d, path, span, member),
            (None, Some(former)) => former.explain(d, span),
            (None, None) => self.unknown_name_hint(
                d,
                path,
                "declare the function, or import its module with `use` and call it as `module::f(..)`",
            ),
        };
        self.emit(d);
    }

    /// `p::f` for a primitive type or a type parameter `p` (or `Self` in an impl of a built-in type) and an
    /// associated function or constant `f` that the standard library declares for it (`u32::parse`, `u32::MAX`,
    /// `T::BITS`, D202): the type and the functions. `None` for other paths and if there is no such function.
    pub(super) fn primitive_assoc_fns(&mut self, path: &ast::Path) -> Option<(TyId, Vec<DefId>)> {
        let [ty, f] = path.segments.as_slice() else { return None };
        let ty = match (ty.name.as_str(), self.self_ty) {
            ("Self", Some(st)) if is_builtin_receiver(&self.kind_of(st)) => st,
            (name, _) => match primitive(name) {
                Some(kind) => self.types.intern(kind),
                // a type parameter, whose bounds admit the impl: `T::MAX` for `T: int`
                None => self.lookup_param(ty).or_else(|| self.builtin_type_alias(ty))?,
            },
        };
        let fs = self.builtin_fns_named(ty, &f.name, false);
        (!fs.is_empty()).then_some((ty, fs))
    }

    /// Reports a call of the associated constant `path` (`u32::MAX()`): a constant is named without parentheses.
    fn reject_constant_call(&mut self, path: &ast::Path, fs: &[DefId], span: Span) -> bool {
        let Some(&c) = fs.iter().find(|f| self.is_assoc_constant(**f)) else { return false };
        let name = path_str(path);
        let label = self.def_label(c, format!("`{name}` is declared here as a constant"));
        let d = self
            .err(span, format!("`{name}` is a constant, not a function"))
            .with_label(label)
            .hint(format!("name the constant without parentheses: `{name}`"));
        self.emit(d);
        true
    }

    /// The value of the associated constant `path` (D201) for the type of the path (`Pair[u8]::ZERO`, `Self::ZERO`
    /// in a generic impl, `u32::MAX` with the type `ty` of a built-in type): the value itself if it folds
    /// (`assoc_consts`), otherwise its function called without arguments. `explicit`: the type arguments of the path.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn assoc_constant_value(
        &mut self,
        path: &ast::Path,
        explicit: &[TyId],
        fs: &[DefId],
        ty: Option<TyId>,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let known = match ty {
            Some(t) => fs.first().and_then(|f| self.impl_args_for(*f, t)).unwrap_or_default(),
            None => self.args_of_path(path, fs, explicit),
        };
        let site = CallSite { span, name: name_span(path), origin };
        if let Some(&hidden) = fs.first().filter(|_| !fs.iter().any(|f| self.sees_fn(*f, site.name))) {
            let error = self.private_constant(hidden, &path_str(path), (self.module, site.name));
            return self.reject(error, origin);
        }
        let covering = match ty {
            Some(_) => fs.first().map(|f| (*f, known.clone())),
            None => self.covering_constant(fs, &known),
        };
        if let Some((f, args)) = covering
            && let Some(value) = self.folded_constant_expr(f, &args, span, origin)
        {
            return value;
        }
        self.call_fns(&path_str(path), fs, &PathArgs::of_type(known), &[], ex, site)
    }

    /// `T::f` for a type `T` (a type parameter, `Self`, a primitive type, or a non-generic struct or enum) and a function `f` of a
    /// trait usable for `T` (`docs/language-reference/src/expr/calls.md#associated-functions`): the trait member and the type.
    /// `Err` after reporting an ambiguity.
    fn type_path_trait_fn(&mut self, path: &ast::Path) -> Result<Option<(DefId, TyId)>, ()> {
        let [ty_path @ .., f] = path.segments.as_slice() else { return Ok(None) };
        let ty = if let [ty_name] = ty_path
            && ty_name.name == "Self"
        {
            self.self_ty
        } else if let [ty_name] = ty_path
            && let Some(p) = self.lookup_param(ty_name)
        {
            Some(p)
        } else if ty_path.is_empty() {
            None
        } else {
            let ty_path = ast::Path { segments: ty_path.to_vec(), span: path.span };
            match self.lookup_path(&ty_path) {
                Some(Binding::Def(d)) if !self.item_generics.contains_key(&d) => match self.program.def(d).kind {
                    DefKind::Struct => Some(self.types.intern(TyKind::Struct { def: d, args: vec![] })),
                    DefKind::Enum => Some(self.types.intern(TyKind::Enum { def: d, args: vec![] })),
                    DefKind::TypeAlias => Some(self.alias_ty(d)),
                    _ => None,
                },
                Some(_) => None,
                None => primitive(&path_str(&ty_path)).map(|kind| self.types.intern(kind)),
            }
        };
        let Some(ty) = ty else { return Ok(None) };
        let mut members = self.trait_members_named(ty, f, false);
        members.extend(self.trait_members_named(ty, f, true));
        match members.as_slice() {
            [] => Ok(None),
            [m] => {
                self.check_visible_fns(&f.name, &members, f.span, None);
                Ok(Some((*m, ty)))
            }
            _ => {
                self.report_ambiguous_trait_fn(&f.name, &members, path.span);
                Err(())
            }
        }
    }

    /// Reports that several traits provide `name`; the call must name the trait.
    pub(super) fn report_ambiguous_trait_fn(&mut self, name: &str, members: &[DefId], span: Span) {
        let traits: Vec<String> = members
            .iter()
            .filter_map(|m| self.member_trait(*m))
            .map(|t| format!("`{}::{}(..)`", self.program.def(t).name, name))
            .collect();
        let mut d = self.err(span, format!("`{}` is ambiguous: it is provided by several traits", name));
        for m in members {
            if let Some(t) = self.member_trait(*m) {
                let tn = self.program.def(t).name.clone();
                d = d.with_label(self.def_label(*m, format!("`{name}` of trait `{tn}` is declared here")));
            }
        }
        let d = d.hint(format!("call it through the trait: {}", traits.join(" or ")));
        self.emit(d);
    }
    /// A call through a function pointer (`docs/language-reference/src/types/functions.md`).
    fn check_indirect_call(
        &mut self,
        callee: &ast::Expr,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if self.report_called_array_type(callee, args.is_empty(), span) {
            return self.reject_call(args, span, origin);
        }
        let c = self.check_expr(callee, Expect::None);
        let ct = self.ety(c);
        match self.kind_of(ct) {
            TyKind::Fn(f) => self.call_fn_ptr(c, &f, args, span, origin),
            TyKind::Error => self.reject_call(args, span, origin),
            _ => {
                let ts = self.ty_str(ct);
                let d = self
                    .err(callee.span, format!("a value of type `{}` cannot be called", ts))
                    .note("only functions, constructors and function pointers (`fn R (P..)`) can be called")
                    .hint("call a function, or store a function pointer in the variable");
                self.emit(d);
                self.reject_call(args, span, origin)
            }
        }
    }

    /// Reports a call of a growable array type, `[T]()` (a list literal whose element names a type): there is no such
    /// constructor, `new [T]` creates an empty array. `call` spans the call, which has no arguments if `no_args`.
    /// Returns whether `callee` is such a literal.
    fn report_called_array_type(&mut self, callee: &ast::Expr, no_args: bool, call: Span) -> bool {
        let ast::ExprKind::List(elems) = &callee.kind else { return false };
        let [elem] = elems.as_slice() else { return false };
        if !elem.as_type().is_some_and(|t| looks_like_type(&t)) {
            return false;
        }
        let t = self.source_text(elem.span);
        let d = self
            .err(callee.span, format!("`[{t}]` cannot be called: growable arrays have no constructor function"))
            .note(format!("`[{t}]` here is a list literal with the element `{t}`, and a list cannot be called"))
            .hint(format!("create an empty growable array with `new [{t}]`, or list its elements: `[a, b]`"));
        let d = match no_args {
            true => d.fix(Fix::replace(format!("write `new [{t}]`"), call, format!("new [{t}]"))),
            false => d,
        };
        self.emit(d);
        true
    }

    fn call_fn_ptr(&mut self, callee: ExprId, f: &FnTy, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        if args.iter().any(|a| a.name.is_some()) {
            let d = self
                .err(span, "named arguments cannot be used in calls through function pointers")
                .note("a function pointer type has no parameter names")
                .hint("pass the arguments by position");
            self.emit(d);
        }
        if args.len() != f.params.len() {
            let ts = self.ty_str(self.ety(callee));
            let d = self
                .err(span, arg_count_msg(f.params.len(), args.len()))
                .local_label(self.ex(callee).span, format!("this function pointer has type `{ts}`"))
                .hint(format!("pass {}", plural(f.params.len(), "argument")));
            self.emit(d);
        }
        let mut ids = Vec::new();
        for (i, a) in args.iter().enumerate() {
            ids.push(match f.params.get(i) {
                Some(t) => self.check_coerce(&a.value, *t),
                None => self.check_expr(&a.value, Expect::None),
            });
        }
        if f.is_unsafe && self.b.unsafe_depth == 0 {
            let d = self
                .err(span, "a call through an `unsafe fn` pointer requires an unsafe context")
                .note("an `unsafe fn` may break memory safety if its contract is not kept; the compiler cannot check \
                       it")
                .hint("wrap the call in `unsafe` after checking the function's contract");
            self.emit(d);
        }
        self.check_pointer_caps(callee, f, span);
        let result = self.fallible_ty(f.ret, f.error_ty);
        self.add_expr(ExprKind::CallIndirect { callee, args: ids }, result, span, origin)
    }

    /// Reports a call through a pointer of type `f` whose capabilities do not include those of the code being
    /// checked (D170): a function declared `@nowait` (or a lambda converted to a `@nowait fn` type) calls through
    /// pointers only if their types promise `@nowait` too. A `context` block runs on its own thread and declares
    /// nothing.
    fn check_pointer_caps(&mut self, callee: ExprId, f: &FnTy, span: Span) {
        let (required, decl) = self.required_caps();
        let missing = f.caps.missing(required);
        let Some(first) = missing.iter().next() else { return };
        let ts = self.ty_str(self.ety(callee));
        let wanted = FnTy { caps: f.caps.union(required), ..f.clone() };
        let wanted = self.types.intern(TyKind::Fn(wanted));
        let wanted = self.ty_str(wanted);
        let who = if decl.is_some() { "this function" } else { "this lambda" };
        let mut d = self
            .err(span, format!("{who} is declared `{missing}`, but the function pointer it calls is not"))
            .local_label(self.ex(callee).span, format!("this function pointer has type `{ts}`"))
            .note(format!(
                "a call through a pointer may call any function of its type; only a type with `{missing}` \
                 guarantees that the called function {}",
                missing.iter().map(|c| c.violation().replacen("may", "does not", 1)).collect::<Vec<_>>().join(" and ")
            ));
        if let Some(at) = decl.as_ref().and_then(|d| d.attr(first)) {
            d = d.local_label(at, format!("`{first}` is declared here"));
        }
        let d = d.hint(format!("declare the pointer's type as `{wanted}`"));
        self.emit(d);
    }

    /// The result of a call that was rejected (after reporting the error): the arguments are still checked.
    pub(super) fn reject_call(&mut self, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        // the arguments are checked for their own errors; an f-string is checked as if converted, since the call
        // that could take it is unknown
        for a in args {
            match &unparen(&a.value).kind {
                ast::ExprKind::FStr(parts) => self.fstring_to_str(parts, a.value.span, a.value.id),
                _ => self.check_arg_unhinted(&a.value),
            };
        }
        self.error_expr(span, origin)
    }

    /// Reports the call path `path` (at `span`) whose first segment names no module, type or other item of the
    /// current module, such as `io::println` without `use std.io` (or with only `use std.io::{ print }`, which does
    /// not bind `io`); returns whether it did.
    fn reports_unknown_module(&mut self, path: &ast::Path, span: Span) -> bool {
        let [first, .., _] = path.segments.as_slice() else { return false };
        let known = self.lookup_param(first).is_some() || self.program.lookup_at(self.module, &first.name, first.span).is_some();
        if first.name == "Self" || known || primitive(&first.name).is_some() {
            return false;
        }
        let name = &first.name;
        let d = self
            .err(span, format!("cannot find the module `{name}`: it is not imported"))
            .local_label(first.span, format!("`{name}` names no module, type or item of this module"))
            .note(format!("a call `{name}::f(..)` names a function of the module `{name}`, which a `use` item imports"));
        if let Some(import) = self.items_only_import(path) {
            let d = self.item_import_explained(d, path, import);
            self.emit(d);
            return true;
        }
        let library = Library::embedded();
        // `std` first, then the lower layers
        let mut modules = Layer::ALL.into_iter().rev().map(|l| format!("{}.{name}", l.root()));
        let d = match modules.find(|m| library.source(m).is_some()) {
            Some(m) => {
                let title = format!("import the module: `use {m}`");
                d.fix(Fix::replace(title, Span::new(0, 0), format!("use {m}\n")))
            }
            None => d.hint(format!("import the module with `use` (`use a.{name}` binds `{name}`), or correct the name")),
        };
        self.emit(d);
        true
    }

    /// The function `name`, written at `span`, belongs to the trait `tr`, which is private to its module. Only a part from
    /// the user in generated code gets here: elsewhere, a private trait of another module is not in scope.
    fn report_private_trait_fn(&mut self, name: &str, tr: DefId, span: Span) {
        let tr_name = self.program.def(tr).name.clone();
        let d = self
            .err(span, format!("function `{name}` is private: it belongs to the private trait `{tr_name}`"))
            .with_label(self.def_label(tr, format!("the trait `{tr_name}` is declared here without `pub`")))
            .note("your code in the code of a generator can use what it can use elsewhere, not the private items of the library")
            .hint("call a public function of the library instead");
        self.emit(d);
    }

    /// `u32(x)` is `x` converted to `u32`.
    pub(super) fn call_primitive_ctor(&mut self, ty: TyId, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        if args.len() != 1 || args[0].name.is_some() {
            let ts = self.ty_str(ty);
            let d = self
                .err(span, format!("`{}(..)` takes exactly one positional argument", ts))
                .note(format!("`{ts}(x)` converts the value `x` to `{ts}`"))
                .hint(format!("pass one value: `{ts}(x)`"));
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        self.check_coerce(&args[0].value, ty)
    }

    /// The functions of `fs` visible at `span`, where they are named. If none is, that is reported and all are
    /// returned (to continue checking the call); `value`: the argument the call would consume (the value before
    /// `->`, or the first argument), for the error about a private destructor.
    pub(in crate::passes::type_checker) fn check_visible_fns(
        &mut self,
        name: &str,
        fs: &[DefId],
        span: Span,
        value: Option<Span>,
    ) -> Vec<DefId> {
        let visible: Vec<DefId> = fs.iter().copied().filter(|f| self.sees_fn(*f, span)).collect();
        if visible.is_empty() && !fs.is_empty() {
            if let Some((owner, dtor)) = fs.iter().find_map(|f| self.destructor_owner(*f)) {
                self.report_private_destructor(owner, dtor, span, value);
                return fs.to_vec();
            }
            if let Some(tr) = self.member_trait(fs[0]) {
                self.report_private_trait_fn(name, tr, span);
                return fs.to_vec();
            }
            let label = self.def_label(fs[0], format!("`{name}` is declared here without `pub`"));
            let d = self
                .err(span, format!("function `{}` is private", name))
                .with_label(label)
                .note("a function without `pub` can only be called in the module that declares it")
                .hint(format!("declare the function `pub` to call it from other modules: `pub .. {name}(..)`"));
            let d = match self.sut_hint(fs[0]) {
                Some(h) => d.hint(h),
                None => d,
            };
            self.emit(d);
            return fs.to_vec();
        }
        visible
    }

    pub(super) fn call_fns(
        &mut self,
        name: &str,
        fs: &[DefId],
        known: &PathArgs,
        args: &[ast::Arg],
        ex: Expect,
        CallSite { span, name: name_span, origin }: CallSite,
    ) -> ExprId {
        if let Some(kind) = fs.first().and_then(|f| self.program.intrinsics.get(f)).copied() {
            return match kind {
                Intrinsic::Replace | Intrinsic::Swap => self.call_replace_swap(name, kind, args, span, origin),
                Intrinsic::Ignore => self.call_ignore(args, span, origin),
                Intrinsic::Reserve => self.call_reserve(args, span, origin),
                Intrinsic::InPlace(op) => self.call_in_place(op, args, span, origin),
                _ if kind.is_memory_predicate() => self.call_predicate(kind, args, span, origin),
                _ => {
                    let stream = fs.first().map(|f| print_stream(&self.program.def(*f).name)).unwrap_or_default();
                    self.call_print(name, (kind, stream), args, span, origin)
                }
            };
        }
        let first = args.first().filter(|a| a.name.is_none()).map(|a| a.value.span);
        let fs = self.check_visible_fns(name, fs, name_span, first);
        let fs: Vec<DefId> = fs.into_iter().filter(|f| self.fns.contains_key(f)).collect();
        let mut cands: Vec<Cand> = Vec::new();
        for (f, leading) in self.fns_of_instance(name, &fs, &known.args, span) {
            if known.written {
                self.check_explicit_count(f, leading.len(), span);
            }
            cands.push(self.cand_of(f, true, &leading, ex));
        }
        if cands.is_empty() && !fs.is_empty() {
            return self.reject_call(args, span, origin);
        }
        let Some(resolved) = self.resolve_overload(name, &cands, args, span) else {
            return self.error_expr(span, origin);
        };
        let def = cands[resolved.cand].def;
        self.check_unsafe_call(def, name, span);
        self.check_destructor_call(def, name, span);
        self.finish_call(def, resolved, vec![], span, origin)
    }

    /// Explicit type arguments must cover all type parameters of the callee.
    pub(super) fn check_explicit_count(&mut self, def: DefId, given: usize, span: Span) {
        let g = self.generics_of(def);
        if g.len() != given && given > 0 {
            let name = self.program.def(def).name.clone();
            let ps: Vec<&str> = g.params.iter().map(|p| p.name.as_str()).collect();
            let why = match g.is_empty() {
                true => "it is not generic".to_string(),
                false => format!("its type parameters are `{}`", ps.join("`, `")),
            };
            let hint = match g.is_empty() {
                true => format!("remove the brackets: `{name}(..)`"),
                false => format!("give one type argument per type parameter, or none to infer them all: `{name}(..)`"),
            };
            let label = self.def_label(def, format!("`{name}` is declared here"));
            let msg = format!("`{}` takes {} but {} given", name, plural(g.len(), "type argument"), given);
            let d = self.err(span, msg).with_label(label).note(why).hint(hint);
            self.emit(d);
        }
    }

    /// The call node of a resolved call of `def`, with `leading` arguments (the receiver link of a method) before
    /// the resolved ones: the type arguments must satisfy the bounds; the result type is instantiated.
    pub(super) fn finish_call(
        &mut self,
        def: DefId,
        resolved: ResolvedCall,
        leading: Vec<ExprId>,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let mut ty_args = resolved.ty_args;
        if !ty_args.is_empty() {
            let g = self.generics_of(def);
            self.require_bounds(def, &g, &mut ty_args, span);
            self.check_trait_call_args(def, &ty_args, span);
        }
        let result = self.fns[&def].result;
        let result = self.types.subst(result, &ty_args);
        let mut all = leading;
        all.extend(resolved.args);
        let call = self.add_expr(ExprKind::Call { callee: def, ty_args, args: all }, result, span, origin);
        self.wrap_prelude(resolved.prelude, call)
    }

    /// A call of the trait member `member` as a function: `Tr::f(..)`, `T::f(..)`, `Self::f(..)`. The `Self` type is
    /// `known_self`, or inferred from the arguments and the expected type. Methods take the receiver link
    /// explicitly as the first argument.
    pub(super) fn call_trait_fn(
        &mut self,
        member: DefId,
        known_self: Option<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let name = self.program.def(member).name.clone();
        let known = known_self.map_or_else(Vec::new, |t| self.trait_member_args(member, t));
        let cand = self.cand_of(member, true, &known, ex);
        let Some(resolved) = self.resolve_overload(&name, &[cand], args, span) else {
            return self.error_expr(span, origin);
        };
        self.check_unsafe_call(member, &name, span);
        self.finish_call(member, resolved, vec![], span, origin)
    }

    /// `replace(&mut place, value)` (stores `value` in `place` and yields the old value) and `swap(&mut a, &mut b)`
    /// (exchanges the values of two places), for places of any type (`docs/language-reference/src/ownership/copy-move.md`).
    fn call_replace_swap(&mut self, name: &str, kind: Intrinsic, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        if args.len() != 2 || args.iter().any(|a| a.name.is_some()) {
            let d = self
                .err(span, format!("`{}` takes exactly two positional arguments", name))
                .hint(format!("write `{name}(&mut place, value)`"));
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        let first = self.check_expr(&args[0].value, Expect::None);
        let link_ty = self.ety_default(first);
        let target = match self.kind_of(link_ty) {
            TyKind::Link { mutable: true, target } => target,
            TyKind::Error => {
                self.check_expr(&args[1].value, Expect::None);
                return self.error_expr(span, origin);
            }
            _ => {
                let ts = self.ty_str(link_ty);
                let msg = format!("the first argument of `{name}` must be a mutable link, found `{ts}`");
                let d = self
                    .err(args[0].value.span, msg)
                    .note(format!("`{name}` changes the place the link points to"))
                    .hint(format!("write `{}(&mut place, ..)`", name));
                self.emit(d);
                self.check_expr(&args[1].value, Expect::None);
                return self.error_expr(span, origin);
            }
        };
        let (second, result) = match kind {
            Intrinsic::Replace => (self.check_coerce(&args[1].value, target), target),
            _ => (self.check_coerce(&args[1].value, link_ty), self.common.unit),
        };
        self.add_expr(ExprKind::Intrinsic { kind, args: vec![first, second] }, result, span, origin)
    }

    /// `buffer_reserve(&mut buf, n)` (internal to `std.array`): room for `n` more elements of the growable array
    /// `buf`, whether that succeeded.
    fn call_reserve(&mut self, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        if args.len() != 2 || args.iter().any(|a| a.name.is_some()) {
            let d = self
                .err(span, "`buffer_reserve` takes exactly two positional arguments")
                .hint("write `buffer_reserve(&mut buf, n)`");
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        let link = self.check_expr(&args[0].value, Expect::None);
        let link_ty = self.ety_default(link);
        let is_buffer = |this: &mut Self, t| matches!(this.kind_of(t), TyKind::Buffer(_));
        match self.kind_of(link_ty) {
            TyKind::Link { mutable: true, target } if is_buffer(self, target) => {}
            TyKind::Error => {}
            _ => {
                let ts = self.ty_str(link_ty);
                let d = self
                    .err(args[0].value.span, format!("the first argument of `buffer_reserve` must be `&mut [T]`, found `{ts}`"))
                    .note("`buffer_reserve` grows the storage of a growable array")
                    .hint("write `buffer_reserve(&mut buf, n)`");
                self.emit(d);
            }
        }
        let usize = self.common.usize;
        let count = self.check_coerce(&args[1].value, usize);
        let bool_ty = self.common.bool;
        self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Reserve, args: vec![link, count] }, bool_ty, span, origin)
    }

    /// `destroy_in_place(p)`, `destroy_all_in_place(p, count)`, `take_from_place(p)`, `check_block_freed(p)`,
    /// `check_block_moved(p)` and `counted_size(p)` (internal to `std.mem` and `sal.heap`): an operation on the value at the
    /// raw pointer `p`.
    fn call_in_place(&mut self, op: InPlace, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        let kind = Intrinsic::InPlace(op);
        let name = kind.name();
        let (pointer, count) = match (op, args) {
            (InPlace::DestroyAll, [pointer, count]) => (pointer, Some(count)),
            (InPlace::DestroyAll, _) => return self.reject_in_place(&format!("{name}(p, count)"), args, span, origin),
            (_, [pointer]) => (pointer, None),
            _ => return self.reject_in_place(&format!("{name}(p)"), args, span, origin),
        };
        let p = self.check_expr(&pointer.value, Expect::None);
        let pointer_ty = self.ety_default(p);
        let target = match self.kind_of(pointer_ty) {
            TyKind::Raw { mutable: true, own: false, target } => target,
            TyKind::Error => self.common.error,
            _ => {
                let ts = self.ty_str(pointer_ty);
                let d = self
                    .err(pointer.value.span, format!("the argument of `{name}` must be a `#mut T`, found `{ts}`"))
                    .note(format!("`{name}` changes the value the pointer points to"));
                self.emit(d);
                self.common.error
            }
        };
        let usize = self.common.usize;
        let args = [p].into_iter().chain(count.map(|c| self.check_coerce(&c.value, usize))).collect();
        let result = match op {
            InPlace::Take => target,
            InPlace::CountedSize => usize,
            InPlace::Destroy | InPlace::DestroyAll | InPlace::CheckFreed | InPlace::CheckMoved => self.common.unit,
        };
        self.add_expr(ExprKind::Intrinsic { kind, args }, result, span, origin)
    }

    /// The error for an operation in place that is not called like `call`.
    fn reject_in_place(&mut self, call: &str, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        let d = self.err(span, format!("wrong number of arguments for `{call}`")).hint(format!("write `{call}`"));
        self.emit(d);
        self.reject_call(args, span, origin)
    }

    /// An `@implicit` destructor cannot be called explicitly: it runs only when a value is destroyed implicitly
    /// (`docs/language-reference/src/ownership/lifecycle.md#destructors`).
    pub(super) fn check_destructor_call(&mut self, def: DefId, name: &str, span: Span) {
        self.check_destructor_use(def, name, span, "called explicitly");
    }

    /// Nor can it be used as a function value: a call through the pointer would run it on a value that is not being
    /// destroyed, and the analyses that follow the destruction protocol would not see it.
    pub(super) fn check_destructor_value(&mut self, def: DefId, name: &str, span: Span) {
        self.check_destructor_use(def, name, span, "used as a value");
    }

    /// The error for a use of the `@implicit` destructor `def` other than an implicit destruction (`how`: "called
    /// explicitly", "used as a value").
    fn check_destructor_use(&mut self, def: DefId, name: &str, span: Span, how: &str) {
        if self.is_implicit_destructor(def) {
            let decl = self.program.def(def);
            // removing `@implicit` is an option only for a destructor of this module
            let hint = if decl.module == self.module {
                "hint: destroy the value early with `discard x`, or remove `@implicit` to make calling the destructor \
                 the only way to destroy values of the type"
            } else {
                "hint: destroy the value early with `discard x`"
            };
            let d = Diag::error(self.module, span, format!("the destructor `{name}` cannot be {how}"))
                .label(decl.module, decl.span, "the destructor is declared `@implicit` here")
                .note("an `@implicit` destructor runs when a value is destroyed implicitly, e.g. at the end of its scope")
                .note(hint);
            self.diags.push(d);
        }
    }

    pub(super) fn check_unsafe_call(&mut self, def: DefId, name: &str, span: Span) {
        if self.fns[&def].is_unsafe && self.b.unsafe_depth == 0 {
            let label = self.def_label(def, format!("`{name}` is declared `unsafe` here"));
            let d = self
                .err(span, format!("call to unsafe function `{}` requires an unsafe context", name))
                .with_label(label)
                .note("an unsafe function may break memory safety if its contract is not kept; the compiler cannot \
                       check it")
                .hint(format!("wrap the call in `unsafe` after checking the contract: `unsafe {}(..)`", name));
            self.emit(d);
        }
    }

    /// `Self(..)` in an impl of a struct: a call of the field-wise constructor (never of an `init`, so that
    /// a constructor builds its value without recursion or ambiguity; D71), with the type arguments of `Self` unless
    /// given explicitly. An impl of a trait may be in another module than the struct, where that constructor may be
    /// private. In an impl of an enum, which has no field-wise constructor, it calls one of its constructors `init`; in
    /// an impl of an extension type, it is the call of its name. `None` if `path` is not `Self`.
    fn check_self_ctor_call(
        &mut self,
        path: &ast::Path,
        explicit: Option<&[TyId]>,
        args: &[ast::Arg],
        ex: Expect,
        site: CallSite,
    ) -> Option<ExprId> {
        let ([segment], Some(def), Some(self_ty)) = (path.segments.as_slice(), self.self_def, self.self_ty) else {
            return None;
        };
        if segment.name != "Self" {
            return None;
        }
        let known = explicit.map_or_else(|| self.type_args_of(self_ty), <[TyId]>::to_vec);
        if self.enums.contains_key(&def) {
            return Some(self.call_enum_ctor(def, known, args, ex, site));
        }
        if self.exts.contains_key(&def) {
            return Some(self.call_ext(def, known, args, ex, site));
        }
        if !self.structs.contains_key(&def) {
            return None;
        }
        self.check_explicit_count(def, known.len(), site.span);
        let cands = [self.field_wise_cand(def, &known, ex)];
        // in the module of the struct, `Self(..)` even goes around an `init` that replaces the constructor (D140)
        if !self.sees_privates_of(self.program.def(def).module, site.name) {
            let replacing = self.replacing_ctor(def, &known);
            if replacing.is_some() || !self.ctor_is_public(def) {
                self.report_private_self_ctor(def, &known, replacing, site);
                return Some(self.reject_call(args, site.span, site.origin));
            }
        }
        Some(self.resolve_ctor_call(def, &cands, args, site.span, site.origin))
    }

    /// `T(..)` (at `span`) inside the constructor of `def` it calls: an endless recursion, for a struct most likely
    /// meant as `Self(..)`.
    fn warn_recursive_ctor(&mut self, def: DefId, name: &str, span: Span) {
        let msg = format!("`{name}(..)` calls this constructor itself");
        let d = Diag::warning(self.module, span, msg);
        let d = match self.enums.contains_key(&def) {
            true => d
                .note("the arguments choose the constructor that contains the call, so it never returns")
                .hint("return a variant (`Self::V(..)`), or pass arguments that choose another constructor"),
            false => d
                .note(format!(
                    "a constructor with the field types replaces the field-wise one, so `{name}(..)` calls it again"
                ))
                .hint("did you mean `Self(..)`? Inside the type's impls it is always the field-wise constructor"),
        };
        self.emit(d);
    }

    /// True if the field-wise constructor of the struct `def` may be called outside its module: the struct and all
    /// its fields are `pub`.
    fn ctor_is_public(&self, def: DefId) -> bool {
        self.struct_items.get(&def).is_some_and(|(_, item, s)| item.is_pub && s.fields.iter().all(|f| f.is_pub))
    }

    /// The constructor `init` with the field types that replaces the field-wise one of `def[known]` (D140), if one does:
    /// its impl covers the instance, or may cover it for some type arguments of the generic code being checked. Generic
    /// code is checked once for all its instances, and none of them may go around an `init`.
    fn replacing_ctor(&mut self, def: DefId, known: &[TyId]) -> Option<DefId> {
        let ctors = self.replacing_ctors(def);
        let covering = ctors.iter().copied().find(|f| self.path_type_args(*f, known).is_some());
        covering.or_else(|| ctors.into_iter().find(|f| self.may_cover_generic(*f, known)))
    }

    /// Whether the leading type arguments `known` of a type contain type parameters for which the impl of `f` may cover it.
    fn may_cover_generic(&mut self, f: DefId, known: &[TyId]) -> bool {
        let instance = self.instance_of_path(f, known);
        let covered = self.fns.get(&f).and_then(|s| s.self_ty);
        self.types.has_params(instance) && covered.is_some_and(|covered| self.may_overlap(covered, instance))
    }

    /// A constructor call `T(..)` of the struct or enum `def` (D71,
    /// `docs/language-reference/src/items/structs.md#constructors`): overload resolution among the accessible
    /// user-defined constructors `Self init(..)` and, for a struct, the field-wise constructor `T(a, b)` /
    /// `T(x: a, y: b)` where it is accessible. The type arguments of a generic type are
    /// `known` (explicit, or those of `Self`) or inferred.
    pub(super) fn call_ctor(
        &mut self,
        def: DefId,
        known: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        site: CallSite,
    ) -> ExprId {
        let CallSite { span, origin, .. } = site;
        self.check_explicit_count(def, known.len(), span);
        let cands = self.ctor_cands(def, &known, ex, args, site);
        if cands.is_empty() {
            return self.reject_call(args, span, origin);
        }
        let before = self.diags.list.len();
        let call = self.resolve_ctor_call(def, &cands, args, span, origin);
        if known.is_empty()
            && self.diags.list.len() > before
            && self.explain_ctor_of_some_instances(def, args, before, span)
        {
            return self.error_expr(span, origin);
        }
        self.note_ctors_of_other_instances(def, &known, args, before);
        call
    }

    /// Resolves a constructor call of `def` among `cands` and builds the call of the chosen `init`, or the value of
    /// the field-wise constructor.
    fn resolve_ctor_call(
        &mut self,
        def: DefId,
        cands: &[Cand],
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let name = self.program.def(def).name.clone();
        let Some(resolved) = self.resolve_overload(&name, cands, args, span) else {
            return self.error_expr(span, origin);
        };
        self.finish_ctor_call(def, cands[resolved.cand].def, resolved, span, origin)
    }

    /// The call of `chosen`, a constructor `init` of `def` or `def` itself for the field-wise one.
    pub(super) fn finish_ctor_call(
        &mut self,
        def: DefId,
        chosen: DefId,
        resolved: ResolvedCall,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let name = self.program.def(def).name.clone();
        if chosen == def {
            return self.finish_field_wise_ctor(def, resolved, span, origin);
        }
        if self.b.owner == Some(chosen) {
            self.warn_recursive_ctor(def, &name, span);
        }
        self.check_unsafe_call(chosen, &name, span);
        self.finish_call(chosen, resolved, vec![], span, origin)
    }

    /// A constructor call `E(..)` of the enum `def`: overload resolution among its constructors `Self init(..)`; an
    /// enum without one has no constructor to call (its values are built by its variants), which is reported.
    pub(super) fn call_enum_ctor(
        &mut self,
        def: DefId,
        known: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        site: CallSite,
    ) -> ExprId {
        if !self.ctors_of(def).is_empty() {
            return self.call_ctor(def, known, args, ex, site);
        }
        let CallSite { span, origin, .. } = site;
        let name = self.program.def(def).name.clone();
        let variant = self.enums.get(&def).and_then(|e| e.variants.first()).map_or("V".to_string(), |v| v.name.clone());
        let label = self.def_label(def, format!("`{name}` is declared here without a constructor `init`"));
        let d = self
            .err(span, format!("the enum `{name}` has no constructor"))
            .with_label(label)
            .note("an enum value is built by one of its variants, or by a constructor `Self init(..)` declared in an \
                   impl of the enum")
            .hint(format!("construct a variant: `{name}::{variant}(..)`, or declare `impl {name} {{ Self init(..) {{ .. }} }}`"));
        self.emit(d);
        self.reject_call(args, span, origin)
    }

    /// The candidates of a constructor call of `def` with `args` for the instance with the type arguments `known` (if they
    /// are given): the user-defined constructors visible here whose impl covers the instance, and the field-wise constructor of a struct if it is accessible here (in the type's module, or if the type and all its fields are
    /// `pub`; D71, `docs/language-reference/src/items/visibility.md#construction`). If no accessible constructor takes the arguments
    /// (by number and names) but an inaccessible one does, or no constructor is accessible at all, that is reported
    /// and the inaccessible ones are candidates too (to continue checking the call). Empty after reporting that no
    /// constructor is declared for the instance, or that it depends on the instance which one the call means.
    pub(super) fn ctor_cands(&mut self, def: DefId, known: &[TyId], ex: Expect, args: &[ast::Arg], site: CallSite) -> Vec<Cand> {
        let CallSite { span, name, .. } = site;
        let mut accessible = Vec::new();
        let mut hidden = Vec::new();
        let ctors = self.ctors_of(def);
        for f in &ctors {
            let Some(known) = self.path_type_args(*f, known) else { continue };
            let cands = if self.sees_fn(*f, name) { &mut accessible } else { &mut hidden };
            cands.push(self.cand_of(*f, false, &known, ex));
        }
        // an `init` with the field types replaces the field-wise constructor (D140); an enum has none
        if self.structs.contains_key(&def) {
            let field_wise = self.field_wise_cand(def, known, ex);
            if let Some(init) = self.replacing_ctor(def, known) {
                let meant = accepts_args(&field_wise, args) && !accessible.iter().any(|c| accepts_args(c, args));
                if meant && self.path_type_args(init, known).is_none() {
                    self.report_ctor_of_some_instances(init, known, span);
                    return Vec::new();
                }
            } else if self.sees_privates_of(self.program.def(def).module, name) || self.ctor_is_public(def) {
                accessible.push(field_wise);
            } else {
                hidden.push(field_wise);
            }
        }
        if accessible.is_empty() && hidden.is_empty() {
            self.fns_of_instance(CTOR_NAME, &ctors, known, span);
            return Vec::new();
        }
        if accessible.iter().any(|c| accepts_args(c, args)) {
            return accessible;
        }
        let taking: Vec<Cand> = hidden.iter().filter(|c| accepts_args(c, args)).cloned().collect();
        if !taking.is_empty() {
            self.report_private_ctors(def, Some(&taking), span);
            accessible.extend(taking);
        } else if accessible.is_empty() {
            self.report_private_ctors(def, None, span);
            accessible = hidden;
        }
        accessible
    }

    /// Replaces the errors since `before`, about the constructor call `T(..)` of `def` without type arguments, by the
    /// reason if it is that of [`Self::report_ctor_of_some_instances`]: the arguments fit the fields, and the type
    /// arguments that they show depend on the instance of the generic code. Returns whether it is.
    fn explain_ctor_of_some_instances(&mut self, def: DefId, args: &[ast::Arg], before: usize, span: Span) -> bool {
        let field_wise = self.field_wise_cand(def, &[], Expect::None);
        if self.replacing_ctors(def).is_empty() || !accepts_args(&field_wise, args) {
            return false;
        }
        let mut shown = vec![None; self.generics_of(def).len()];
        for (i, arg) in args.iter().enumerate() {
            let Some(param) = (match &arg.name {
                Some(name) => field_wise.params.iter().find(|p| p.name == name.name),
                None => field_wise.params.get(i),
            }) else {
                continue;
            };
            let arg = self.silently(|this| {
                let reported = this.diags.list.len();
                let e = this.check_expr(&arg.value, Expect::None);
                (this.diags.list.len() == reported).then(|| this.ety(e))
            });
            // (an error in an argument is the one to report)
            let Some(arg) = arg else { return false };
            self.match_ty(param.ty, arg, &mut shown);
        }
        let Some(known) = shown.into_iter().collect::<Option<Vec<TyId>>>() else { return false };
        let Some(init) = self.replacing_ctor(def, &known) else { return false };
        if self.path_type_args(init, &known).is_some() {
            return false;
        }
        self.diags.list.truncate(before);
        self.report_ctor_of_some_instances(init, &known, span);
        true
    }

    /// Reports a constructor call `T[known](..)` in generic code, where `init` replaces the field-wise constructor for some
    /// of the instances that the type may be.
    fn report_ctor_of_some_instances(&mut self, init: DefId, known: &[TyId], span: Span) {
        let instance = self.instance_of_path(init, known);
        let covered = self.fns.get(&init).and_then(|s| s.self_ty).unwrap_or(self.common.error);
        let (instance, covered) = (self.ty_str(instance), self.ty_str(covered));
        let name = instance.split('[').next().unwrap_or(&instance);
        let d = self
            .err(span, format!("which constructor `{name}(..)` calls depends on the type arguments of `{instance}`"))
            .with_label(self.def_label(init, format!("this constructor replaces the field-wise one for `{covered}`")))
            .note(format!(
                "generic code is checked once for all its instances: `{instance}` may be `{covered}`, whose values are \
                 built by its `init`"
            ))
            .hint(generic_ctor_hint(name));
        self.emit(d);
    }

    /// Adds to the error about a constructor call of `T[known]` that was reported since `before`, if there is one, where
    /// the type `def` declares constructors taking `args` for other instances only: the call may be meant for one of those.
    fn note_ctors_of_other_instances(&mut self, def: DefId, known: &[TyId], args: &[ast::Arg], before: usize) {
        if self.diags.list.len() == before {
            return;
        }
        for f in self.ctors_of(def) {
            if self.path_type_args(f, known).is_none() && accepts_args(&self.cand_of(f, false, &[], Expect::None), args) {
                let label = self.instance_label(f, "a constructor");
                self.diags.list[before].labels.push(label);
            }
        }
    }

    /// Reports that the constructors of `def` that take the arguments of a call (`taking`; `None`: all) are not
    /// accessible here.
    fn report_private_ctors(&mut self, def: DefId, taking: Option<&[Cand]>, span: Span) {
        let name = self.program.def(def).name.clone();
        let is_enum = self.enums.contains_key(&def);
        let rule = match is_enum {
            true => "a constructor `Self init(..)` of an enum is private to its module unless it is declared `pub`",
            false => "the field-wise constructor is public only if the type and all its fields are `pub`; a type with \
                      private fields is built through its public constructors `pub Self init(..)`",
        };
        let msg = match taking {
            Some([only]) if only.def == def => private_field_wise_msg(&name),
            Some(_) => format!("the constructors of `{}` that take these arguments are private to its module", name),
            None => format!("the constructors of `{}` are private to its module", name),
        };
        let label = self.def_label(def, format!("`{name}` is declared here"));
        let d = self
            .err(span, msg)
            .with_label(label)
            .note(rule)
            .hint(match is_enum {
                true => format!("construct a variant of `{name}`, or declare its constructor `pub Self init(..)`"),
                false => format!("call a public constructor of `{name}`, or declare `{name}` and its fields `pub`"),
            });
        let d = match self.sut_hint(def) {
            Some(h) => d.hint(h),
            None => d,
        };
        self.emit(d);
    }

    /// Reports a call `Self(..)` in an impl for `def[known]` outside of the module of the struct `def`, where its
    /// field-wise constructor is not accessible: it has private fields, or the constructor `replacing` replaces it.
    fn report_private_self_ctor(&mut self, def: DefId, known: &[TyId], replacing: Option<DefId>, site: CallSite) {
        let name = self.program.def(def).name.clone();
        let label = self.def_label(def, format!("`{name}` is declared here"));
        let d = self.err(site.span, private_field_wise_msg(&name)).with_label(label);
        let d = match replacing.filter(|_| self.ctor_is_public(def)) {
            Some(init) => d
                .with_label(self.def_label(init, "this constructor with the field types replaces the field-wise one"))
                .note(format!(
                    "`Self(..)` is always the field-wise constructor, and only the module declaring `{name}` may go around \
                     a constructor `init` that replaces it"
                ))
                .hint(self.replacing_ctor_hint(&name, init, known, site)),
            None => d
                .note(format!(
                    "`Self(..)` is always the field-wise constructor, which sets the private fields; outside of the \
                     module declaring `{name}` it is only accessible if the type and all its fields are `pub`"
                ))
                .hint(self.public_ctor_hint(def, &name, known, site)),
        };
        self.emit(d);
    }

    /// How to build a value of `name[known]`, whose field-wise constructor `init` replaces, in another module: by a
    /// call of `init` if the code may call it.
    fn replacing_ctor_hint(&mut self, name: &str, init: DefId, known: &[TyId], site: CallSite) -> String {
        if !self.sees_fn(init, site.name) {
            return format!(
                "call a public function that returns a `{name}`, or declare the constructor `init` `pub` and call it as \
                 `{name}(..)`"
            );
        }
        if self.path_type_args(init, known).is_none() {
            return generic_ctor_hint(name);
        }
        match self.missing_ctor_bound(init, known) {
            Some(bound) => format!("the constructor `init` needs `{bound}`: add this bound, and call it as `{name}(..)`"),
            None => format!("call the constructor `init` instead: `{name}(..)`"),
        }
    }

    /// How to build a value of `def[known]` (`name`), which has private fields, in another module.
    fn public_ctor_hint(&mut self, def: DefId, name: &str, known: &[TyId], site: CallSite) -> String {
        let ctors = self.ctors_of(def);
        match ctors.into_iter().any(|f| self.sees_fn(f, site.name) && self.path_type_args(f, known).is_some()) {
            true => format!("call a public constructor of `{name}`: `{name}(..)`"),
            false => format!(
                "call a public function that returns a `{name}`, or declare a constructor `pub Self init(..)` in the \
                 module of `{name}`"
            ),
        }
    }

    /// A bound (`T: Ord`) of the impl of `f` that the type arguments `known` of its type do not satisfy, if there is one.
    fn missing_ctor_bound(&mut self, f: DefId, known: &[TyId]) -> Option<String> {
        let args = self.path_type_args(f, known)?;
        let params = self.generics_of(f).params.into_iter().zip(args);
        let mut bounds = params.flat_map(|(p, ty)| p.bounds.into_iter().map(move |bound| (ty, bound)));
        let (ty, bound) = bounds.find(|(ty, bound)| !self.implements(*ty, *bound))?;
        Some(format!("{}: {}", self.ty_str(ty), self.program.def(bound).name))
    }

    /// The candidate for the field-wise constructor of `def`: one parameter per field, with its default value.
    fn field_wise_cand(&mut self, def: DefId, known: &[TyId], ex: Expect) -> Cand {
        let fields = self.structs.get(&def).map(|s| s.fields.clone()).unwrap_or_default();
        let g = self.generics_of(def);
        let identity = self.identity_args(&g);
        let generic_ty = self.types.intern(TyKind::Struct { def, args: identity });
        let generic = self.cand_generics(def, known, generic_ty, ex);
        Cand { def, params: self.cand_params(def, fields.into_iter().map(|f| (f.name, f.ty))), generic }
    }

    /// The value built by the field-wise constructor of `def` for a resolved call; the type arguments must satisfy
    /// the bounds of the type.
    fn finish_field_wise_ctor(
        &mut self,
        def: DefId,
        resolved: ResolvedCall,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let g = self.generics_of(def);
        let mut args = resolved.ty_args;
        self.require_bounds(def, &g, &mut args, span);
        let ty = self.types.intern(TyKind::Struct { def, args });
        let init = self.add_expr(ExprKind::StructInit { def, fields: resolved.args, clone: false }, ty, span, origin);
        self.wrap_prelude(resolved.prelude, init)
    }

    /// The construction `E::V(a, b)` / `E::V(f: a, g: b)` of an enum value holding the variant `V`, whose payload
    /// fields are the arguments; named arguments only for record variants (`docs/language-reference/src/items/enums.md`).
    /// Variant constructors are as visible as their enum.
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    pub(super) fn call_variant(
        &mut self,
        def: DefId,
        name: &str,
        known: Vec<TyId>,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let Some((parent, v)) = self.variant_sig(def) else { return self.reject_call(args, span, origin) };
        let ex = self.enum_expectation(ex);
        if v.fields.is_empty() {
            let label = self.def_label(def, format!("`{name}` is declared here without a payload"));
            let d = self
                .err(span, format!("the variant `{}` has no payload and cannot be called", name))
                .with_label(label)
                .hint(format!("write the variant without parentheses: `{name}`"));
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        self.check_explicit_count(parent, known.len(), span);
        let params = v.fields.iter().enumerate().map(|(i, t)| (v.field_names.get(i).cloned().unwrap_or_default(), *t));
        let g = self.generics_of(parent);
        let identity = self.identity_args(&g);
        let generic_ty = self.types.intern(TyKind::Enum { def: parent, args: identity });
        let generic = self.cand_generics(parent, &known, generic_ty, ex);
        let cand = Cand { def, params: self.cand_params(def, params), generic };
        let Some(resolved) = self.resolve_overload(name, &[cand], args, span) else {
            return self.error_expr(span, origin);
        };
        let mut args = resolved.ty_args;
        self.require_bounds(parent, &g, &mut args, span);
        let ty = self.types.intern(TyKind::Enum { def: parent, args });
        let init = self.add_expr(ExprKind::VariantInit { variant: def, fields: resolved.args }, ty, span, origin);
        self.wrap_prelude(resolved.prelude, init)
    }
}

/// The error for a call of the field-wise constructor of the struct `name` where it is not accessible.
fn private_field_wise_msg(name: &str) -> String {
    format!("the field-wise constructor of `{name}` is private to its module")
}

/// How to get a value of the generic struct `name` in generic code, where a constructor `init` replaces the field-wise one
/// for some instances only.
fn generic_ctor_hint(name: &str) -> String {
    format!(
        "take the `{name}` as a parameter, or build it by a function of a trait that is implemented for each instance"
    )
}
