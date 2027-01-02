//! Lowering of AST types, type display and type predicates.

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::capabilities::Capability;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::copying::{Copying, Handles};
use crate::datastructures::types::ty::{FloatTy, FnTy, IntTy, TupleTy, TyId, TyKind, Types};
use super::infer::InferTable;
use crate::passes::lexer::IntSuffix;
use crate::datastructures::types::display::{ItemName, render_ty, render_ty_aliased};
use crate::datastructures::types::implements;
use crate::passes::resolver::{Binding, Program};
use crate::datastructures::span::Span;
use crate::utils::diag::Fix;

/// The name of an item, qualified with its module if `qualified`.
fn def_name(program: &Program, def: DefId, qualified: bool) -> ItemName {
    let d = program.def(def);
    ItemName { module: qualified.then(|| program.module(d.module).display_name().to_string()), name: d.name.clone() }
}

/// The primitive type named `name` (`docs/language-reference/src/types/primitive.md`).
pub(crate) fn primitive(name: &str) -> Option<TyKind> {
    Some(match name {
        "u0" => TyKind::Unit,
        "u1" => TyKind::Bool,
        "char" => TyKind::Char,
        "u8" => TyKind::Int(IntTy::U8),
        "u16" => TyKind::Int(IntTy::U16),
        "u32" => TyKind::Int(IntTy::U32),
        "u64" => TyKind::Int(IntTy::U64),
        "usize" => TyKind::Int(IntTy::Usize),
        "i8" => TyKind::Int(IntTy::I8),
        "i16" => TyKind::Int(IntTy::I16),
        "i32" => TyKind::Int(IntTy::I32),
        "i64" => TyKind::Int(IntTy::I64),
        "isize" => TyKind::Int(IntTy::Isize),
        "f32" => TyKind::Float(FloatTy::F32),
        "f64" => TyKind::Float(FloatTy::F64),
        "never" => TyKind::Never,
        _ => return None,
    })
}

/// Whether `name` is the name of a primitive type.
pub fn is_primitive_type(name: &str) -> bool {
    primitive(name).is_some()
}

/// The type of an integer literal with suffix `s` (`docs/language-reference/src/lexical/literals.md`).
pub(super) fn int_suffix_ty(s: IntSuffix) -> IntTy {
    match s {
        IntSuffix::U8 => IntTy::U8,
        IntSuffix::U16 => IntTy::U16,
        IntSuffix::U32 => IntTy::U32,
        IntSuffix::U64 => IntTy::U64,
        IntSuffix::Usize => IntTy::Usize,
        IntSuffix::I8 => IntTy::I8,
        IntSuffix::I16 => IntTy::I16,
        IntSuffix::I32 => IntTy::I32,
        IntSuffix::I64 => IntTy::I64,
        IntSuffix::Isize => IntTy::Isize,
    }
}

impl<'p> Checker<'p> {
    /// Lowers an AST type in the current module (`self.module`, `Self` = `self.self_ty`).
    pub(super) fn lower_ty(&mut self, t: &ast::Type) -> TyId {
        use ast::TypeKind as K;
        match &t.kind {
            K::Path { path, args } => self.lower_path_ty(path, args, t),
            // only an error clause has it, which `lower_error_type` lowers
            K::InferredErrors => {
                self.report_inferred_errors_here(t.span, "here");
                self.common.error
            }
            K::SelfType => match self.self_ty {
                Some(s) => s,
                None => {
                    self.error_because(
                        t.span,
                        "`Self` can only be used inside an `impl`",
                        "`Self` is the type of the enclosing `impl` block",
                        "write the type's name instead",
                    );
                    self.common.error
                }
            },
            // a length computed in a later stage of compile-time evaluation, or not computable (reported, D238)
            K::Array { len, .. } if self.const_pending(self.module, len) => {
                self.common.error
            }
            K::Array { elem, len } => {
                let elem = self.lower_ty(elem);
                match self.array_len(len, "an array length cannot be negative") {
                    Some(len) => self.types.intern(TyKind::Array { elem, len }),
                    None => self.common.error,
                }
            }
            // a value given for a const parameter (D164)
            K::Const(e) => self.lower_const_expr(e),
            K::Optional(inner) => {
                let inner = self.lower_ty(inner);
                self.types.optional(inner)
            }
            K::Tuple { elems, names } => {
                let elems = elems
                    .iter()
                    .map(|e| {
                        let ty = self.lower_ty(e);
                        self.check_value_ty(ty, e.span, "a tuple element");
                        ty
                    })
                    .collect();
                let names = names.iter().map(|n| n.name.clone()).collect();
                self.types.intern(TyKind::Tuple(TupleTy::new(elems, names)))
            }
            K::Owner { mutable, target } => match self.lower_pointee(target, *mutable) {
                // the capability to write shared storage is part of its type (`TyKind::Sync`)
                Pointee::Sync(target) => self.types.owner(false, target),
                Pointee::Plain(target) => self.types.owner(*mutable, target),
            },
            K::Buffer(inner) => {
                let inner = self.lower_ty(inner);
                self.types.intern(TyKind::Buffer(inner))
            }
            K::Link { mutable, target } => match self.lower_pointee(target, *mutable) {
                Pointee::Sync(target) => self.types.link(false, target),
                Pointee::Plain(target) => self.types.link(*mutable, target),
            },
            K::Slice { mutable, elem } => {
                let elem = self.lower_ty(elem);
                self.types.intern(TyKind::Slice { mutable: *mutable, elem })
            }
            K::Sync { .. } => {
                self.error_because(
                    t.span,
                    "a `sync` type can only be the target of a link or an owner (`&sync T`, `*mut sync T`)",
                    "`sync` marks storage that tasks share; `sync` fields are not supported yet",
                    "declare a shared variable with `sync T name = ..`, or use `&sync T` / `&mut sync T`",
                );
                self.common.error
            }
            K::Raw { mutable, own, target } => {
                let target = self.lower_ty(target);
                self.types.intern(TyKind::Raw { mutable: *mutable || *own, own: *own, target })
            }
            K::SetOp { op, lhs, rhs } => self.lower_set_op(*op, lhs, rhs, t.span),
            K::Fn { caps, is_unsafe, ret, params, error_ty } => {
                let (ret, error_ty) = self.lower_return(ret, error_ty.as_deref());
                let tys: Vec<TyId> = params.iter().map(|p| self.lower_ty(&p.ty)).collect();
                let (conds, names) = self.fn_type_conds(params, &tys);
                // the parser accepts only the names of capabilities
                let caps = caps.iter().filter_map(|c| Capability::from_name(&c.name)).collect();
                let f = FnTy { is_unsafe: *is_unsafe, params: tys, ret, error_ty, conds, names, caps };
                self.types.intern(TyKind::Fn(f))
            }
        }
    }

    /// The target type of a link or owner (`mutable`: `&mut T` / `*mut T`): `sync T` is allowed here (shared
    /// storage, a root of its own), writable through `&mut sync T` / `*mut sync T` (D244).
    fn lower_pointee(&mut self, t: &ast::Type, mutable: bool) -> Pointee {
        match &t.kind {
            ast::TypeKind::Sync(inner) => {
                let inner = self.lower_ty(inner);
                Pointee::Sync(self.types.intern(TyKind::Sync { writable: mutable, inner }))
            }
            _ => Pointee::Plain(self.lower_ty(t)),
        }
    }

    fn lower_path_ty(&mut self, path: &ast::Path, args: &[ast::Type], t: &ast::Type) -> TyId {
        if path.segments.len() == 1 {
            let name = path.segments[0].name.as_str();
            if let Some(kind) = primitive(name) {
                if !args.is_empty() {
                    self.error_hint(
                        t.span,
                        format!("`{}` does not take type arguments", name),
                        format!("write `{name}` without brackets"),
                    );
                }
                return self.types.intern(kind);
            }
            if name == "Self"
                && let Some(s) = self.self_ty
            {
                return s;
            }
            if let Some(param) = self.lookup_param(&path.segments[0]) {
                if !args.is_empty() {
                    self.error_hint(
                        t.span,
                        format!("the type parameter `{}` does not take type arguments", name),
                        format!("write `{name}` without brackets"),
                    );
                }
                return param;
            }
            if self.is_retired_promise(name) {
                self.report_promise_renamed(path.segments[0].span);
            }
            if self.is_builtin_future(name) || self.is_retired_promise(name) {
                if args.len() != 1 {
                    self.error_because(
                        t.span,
                        "`Future` takes exactly one type argument: `Future[T]`",
                        "`T` is the type of the value the task computes",
                        "write `Future[T]`",
                    );
                    return self.common.error;
                }
                let inner = self.lower_ty(&args[0]);
                return self.types.intern(TyKind::Future(inner));
            }
        }
        if self.reject_nested_type_args(path, args, t.span) {
            return self.common.error;
        }
        let binding = self.lookup_path(path);
        if args.is_empty()
            && let Some(Binding::Def(def)) = binding
            && let Some(args) = self.type_args_in_scope(path)
        {
            // a type declared inside a generic struct, named without the struct
            return match self.program.def(def).kind {
                DefKind::Enum => self.types.intern(TyKind::Enum { def, args }),
                _ => self.types.intern(TyKind::Struct { def, args }),
            };
        }
        if let Some(Binding::Def(d)) = binding
            && Some(d) == self.lang.result
            && let [ok, err] = args
        {
            // a stored result (D228): its error type is one as after `!`
            let ok = self.lower_ty(ok);
            let Some(err) = self.lower_error_type(Some(err)) else { return self.common.error };
            return self.types.intern(TyKind::Enum { def: d, args: vec![ok, err] });
        }
        match binding {
            Some(Binding::Def(d)) => match self.program.def(d).kind {
                DefKind::Struct => {
                    let args = self.lower_type_args(d, args, t.span);
                    self.types.intern(TyKind::Struct { def: d, args })
                }
                DefKind::Enum => {
                    let args = self.lower_type_args(d, args, t.span);
                    self.types.intern(TyKind::Enum { def: d, args })
                }
                DefKind::Trait => {
                    self.error_because(
                        t.span,
                        format!("the trait `{}` cannot be used as a type", path_str(path)),
                        "there are no trait objects",
                        "use a type parameter with a bound: `[T: Trait]`",
                    );
                    self.common.error
                }
                DefKind::Extension => {
                    let args = self.lower_type_args(d, args, t.span);
                    self.types.intern(TyKind::Ext { def: d, args })
                }
                DefKind::UnionEnum => {
                    let ty = self.alias_ty(d);
                    self.lower_type_args(d, args, t.span);
                    ty
                }
                DefKind::TypeAlias => {
                    let expansion = self.alias_ty(d);
                    let args = self.lower_type_args(d, args, t.span);
                    self.types.subst(expansion, &args)
                }
                kind => {
                    let name = path_str(path);
                    let label = self.def_label(d, format!("`{name}` is declared here as {}", kind.described()));
                    let d = self.err(t.span, format!("`{}` is not a type", name)).with_label(label).hint("name a type");
                    self.emit(d);
                    self.common.error
                }
            },
            Some(_) => {
                self.error_hint(t.span, format!("`{}` is not a type", path_str(path)), "name a type");
                self.common.error
            }
            None => {
                if let Some(cycle) = self.program.alias_cycle(self.module, path) {
                    self.report_alias_cycle(&cycle);
                    return self.common.error;
                }
                let d = self.err(t.span, format!("cannot find type `{}` in this scope", path_str(path)));
                let d = self.unknown_name_hint(d, path, "declare the type, or import its module with `use`");
                self.emit(d);
                self.common.error
            }
        }
    }

    /// Display form of a type for diagnostics (struct and enum names unqualified).
    pub(super) fn ty_str(&mut self, ty: TyId) -> String {
        let ty = self.resolve(ty);
        self.ty_string(ty, false)
    }

    /// `ty` in source syntax without the names of aliases: what an alias stands for.
    pub(super) fn ty_str_expanded(&self, ty: TyId) -> String {
        render_ty(ty, &mut |t| self.types.kind(t).clone(), &|d| def_name(self.program, d, false))
    }

    /// Display form of a type as produced by `typeof` (struct and enum names qualified with their module).
    pub(super) fn ty_str_qualified(&mut self, ty: TyId) -> String {
        let ty = self.resolve(ty);
        self.ty_string(ty, true)
    }

    /// `ty` in source syntax, under the names of the aliases visible in the current module (unless `qualified`). An open
    /// literal is shown with the type that it takes if nothing else determines it, `L[i32]` for `L(5)`; by itself it is
    /// called what it is.
    fn ty_string(&mut self, ty: TyId, qualified: bool) -> String {
        match self.types.kind(ty) {
            TyKind::IntVar(_) => return "integer literal".into(),
            TyKind::FloatVar(_) => return "float literal".into(),
            _ => {}
        }
        let infer = &mut self.infer;
        let resolve = &mut |types: &mut Types, t: TyId| {
            let v = InferTable::var_of(types, t)?;
            let found = infer.shallow(types, t);
            Some(if InferTable::var_of(types, found).is_some() { infer.default_of(types, v) } else { found })
        };
        let ty = self.types.map_ty(ty, resolve);
        let (types, program, aliases, module) = (&self.types, self.program, &self.aliases, self.module);
        let alias_of = |t: TyId| if qualified { None } else { aliases.name_of(types, module, t) };
        render_ty_aliased(ty, &mut |t| types.kind(t).clone(), &|d| def_name(program, d, qualified), &alias_of)
    }

    /// Whether `name` denotes the built-in `Future` type (not shadowed by an item of the current module).
    pub(super) fn is_builtin_future(&self, name: &str) -> bool {
        name == "Future" && self.program.lookup(self.module, name).is_none()
    }

    /// Whether `name` is `Promise`, the name of `Future` before D232 (not shadowed by an item of the current module).
    /// It is reserved for the results of coroutines (D114), so it is an error that is read as `Future`.
    pub(super) fn is_retired_promise(&self, name: &str) -> bool {
        name == "Promise" && self.program.lookup(self.module, name).is_none()
    }

    /// Reports the retired type name `Promise` at `span`, with the fix to write `Future`.
    pub(super) fn report_promise_renamed(&mut self, span: Span) {
        let d = self
            .err(span, "`Promise` is now called `Future`")
            .local_label(span, "a task gives its result as a `Future[T]`")
            .note("`Promise[T]` is reserved for the results of coroutines (planned); threads give futures")
            .fix(Fix::replace("write `Future`", span, "Future"));
        self.emit(d);
    }

    /// Whether values of the type are copied (rather than moved) on transfer.
    pub(super) fn is_copy(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        match self.types.kind(ty).clone() {
            TyKind::Unit => false,
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) => true,
            // a set holding values is copied if all its members are copy types
            TyKind::EnumSet(set) => {
                set.atoms.iter().all(|a| self.enums.get(a).is_none_or(|e| matches!(e.copying, Copying::Declared(_) | Copying::Where(_))))
                    && set.values.into_iter().all(|v| self.is_copy(v))
            }
            TyKind::Enum { def, args } => {
                let copying = self.enums.get(&def).map_or(Copying::ALWAYS, |e| e.copying.clone());
                self.copies(copying, &args)
            }
            TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { own: false, .. } | TyKind::Fn(_) => true,
            TyKind::Raw { own: true, .. } => false,
            TyKind::Array { elem, .. } => self.is_copy(elem),
            TyKind::Tuple(elems) => elems.into_iter().all(|e| self.is_copy(e)),
            TyKind::Optional(inner) => self.is_copy(inner),
            TyKind::Result { ok, err } => self.is_copy(ok) && self.is_copy(err),
            TyKind::Struct { def, args } => {
                let copying = self.structs.get(&def).map(|s| s.copying.clone());
                copying.is_some_and(|c| self.copies(c, &args))
            }
            TyKind::Ext { .. } => self.ext_repr(ty).is_some_and(|r| self.is_copy(r)),
            // a type parameter bounded by `Copy` or by a numeric marker
            TyKind::Param { index, .. } => {
                self.param_num_class(ty).is_some()
                    || self.lang.copy.is_some_and(|c| {
                        self.generics.params.get(index as usize).is_some_and(|p| p.bounds.contains(&c))
                    })
            }
            TyKind::Owner { .. } | TyKind::Buffer(_) | TyKind::Future(_) | TyKind::Sync { .. } => false,
            TyKind::Never | TyKind::IntVar(_) | TyKind::FloatVar(_) | TyKind::Error => true,
            // const arguments are no types of values
            TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => false,
        }
    }

    /// Whether `copying` holds for the type arguments `args`. (`u0`, the type of the value of a `!u0 E`, does not prevent it.)
    fn copies(&mut self, copying: Copying, args: &[TyId]) -> bool {
        let params = match copying {
            Copying::Declared(_) => return true,
            Copying::Where(params) => params,
            Copying::Parts(_) | Copying::Never(_) => return false,
        };
        params.into_iter().all(|p| {
            let arg = self.types.param_arg(p, args);
            arg == self.common.unit || self.is_copy(arg) && !self.has_handles(arg)
        })
    }

    /// Whether the copy type `ty` has [`Handles`], which its struct is not copied with silently.
    pub(super) fn has_handles(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        if let Some(repr) = self.ext_repr(ty) {
            return self.has_handles(repr);
        }
        if let TyKind::Struct { def, args } | TyKind::Enum { def, args } = self.types.kind(ty).clone() {
            let of_struct = self.structs.get(&def).map(|s| &s.copying);
            let stored = of_struct.or_else(|| self.enums.get(&def).map(|e| &e.copying)).map(|c| c.stored().to_vec());
            return stored.unwrap_or_default().into_iter().any(|p| {
                let arg = self.types.param_arg(p, &args);
                self.has_handles(arg)
            });
        }
        match Handles::of(&self.types, ty) {
            Handles::Itself => true,
            Handles::Parts(parts) => parts.into_iter().any(|p| self.has_handles(p)),
        }
    }

    /// Whether the type is a copy type that stores no links or slices (plain data): destroying a value of it does
    /// nothing. A type parameter may stand for a link, so it never is plain data.
    pub(super) fn is_plain_copy(&mut self, ty: TyId) -> bool {
        self.is_copy(ty) && !self.may_store_links(ty)
    }

    /// Whether a value of the (copy) type may store a link or slice inline.
    fn may_store_links(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        let stored: Vec<TyId> = match self.types.kind(ty).clone() {
            TyKind::Param { .. } => return self.param_num_class(ty).is_none(),
            TyKind::Link { .. } | TyKind::Slice { .. } => return true,
            TyKind::Array { elem: t, .. } | TyKind::Optional(t) | TyKind::Result { ok: t, .. } => vec![t],
            TyKind::Tuple(elems) => elems.to_vec(),
            TyKind::Ext { .. } => self.ext_repr(ty).into_iter().collect(),
            TyKind::Struct { def, args } => {
                let sig = self.structs.get(&def);
                let fields: Vec<TyId> = sig.iter().flat_map(|s| s.fields.iter().map(|f| f.ty)).collect();
                fields.into_iter().map(|t| self.types.subst(t, &args)).collect()
            }
            TyKind::Enum { def, args } => {
                let variants = self.enums.get(&def).into_iter().flat_map(|e| e.variants.iter());
                let payloads: Vec<TyId> = variants.flat_map(|v| v.fields.iter().copied()).collect();
                payloads.into_iter().map(|t| self.types.subst(t, &args)).collect()
            }
            _ => return false,
        };
        stored.into_iter().any(|t| self.may_store_links(t))
    }

    /// Whether the enum `def` is a sum type (has a variant with a payload).
    pub(super) fn is_sum_type(&self, def: DefId) -> bool {
        self.enums.get(&def).is_some_and(|e| e.is_sum_type())
    }

    /// Whether sets with the enum `def` hold values ([`EnumSig::needs_value_in_sets`](crate::datastructures::types::sigs::EnumSig)).
    pub(super) fn needs_value_in_sets(&self, def: DefId) -> bool {
        self.enums.get(&def).is_some_and(|e| e.needs_value_in_sets())
    }

    /// `u0` and types equivalent to it (`[T; 0]`), which cannot be the type of a variable, parameter or field.
    pub(super) fn is_zero_sized_value_ty(&self, ty: TyId) -> bool {
        match self.types.kind(ty) {
            TyKind::Unit => true,
            TyKind::Array { elem, len } => *len == ArrayLen::Known(0) || self.is_zero_sized_value_ty(*elem),
            TyKind::Tuple(elems) => elems.iter().all(|e| self.is_zero_sized_value_ty(*e)),
            _ => false,
        }
    }

    /// Whether values of the type can be passed to and returned from extern functions
    /// (`docs/language-reference/src/items/extern.md`).
    pub(super) fn is_ffi_safe(&self, ty: TyId) -> bool {
        matches!(
            self.types.kind(ty),
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Raw { .. } | TyKind::Error
        )
    }

    /// The kind of the (resolved) type.
    pub(super) fn kind_of(&mut self, ty: TyId) -> TyKind {
        let ty = self.resolve(ty);
        self.types.kind(ty).clone()
    }

    /// Whether the type is an integer type (or an `ext` type of one, whose values the operators accept, D150).
    /// A type parameter bounded by `int`, `signed` or `unsigned` counts as one.
    pub(super) fn is_int(&mut self, ty: TyId) -> bool {
        if let Some(class) = self.param_num_class(ty) {
            return class.is_int();
        }
        let ty = self.primitive_repr(ty).unwrap_or(ty);
        matches!(self.kind_of(ty), TyKind::Int(_) | TyKind::IntVar(_))
    }

    /// Whether the type is a number type (or an `ext` type of one).
    /// A type parameter with a numeric marker bound counts as one.
    pub(super) fn is_numeric(&mut self, ty: TyId) -> bool {
        if self.param_num_class(ty).is_some() {
            return true;
        }
        let ty = self.primitive_repr(ty).unwrap_or(ty);
        matches!(self.kind_of(ty), TyKind::Int(_) | TyKind::IntVar(_) | TyKind::Float(_) | TyKind::FloatVar(_))
    }

    pub(super) fn is_error_or_never(&mut self, ty: TyId) -> bool {
        matches!(self.kind_of(ty), TyKind::Error | TyKind::Never)
    }

    /// `u0`, `never` or the error type: the types of expressions that need not be used.
    pub(super) fn is_unit_like(&mut self, ty: TyId) -> bool {
        matches!(self.kind_of(ty), TyKind::Unit | TyKind::Never | TyKind::Error)
    }

    /// Whether `==` is defined for the type.
    pub(super) fn supports_eq(&mut self, ty: TyId) -> bool {
        implements::has_eq(self, ty)
    }

    /// Whether `<`, `<=`, `>`, `>=` are defined for the type.
    pub(super) fn supports_ord(&mut self, ty: TyId) -> bool {
        implements::has_ord(self, ty)
    }

    /// Whether sequences of elements of type `elem` can be compared with `==`, or with `<` if `ordering`
    /// ([`implements::compares_elements`]).
    pub(super) fn compares_elements(&mut self, elem: TyId, ordering: bool) -> bool {
        implements::compares_elements(self, elem, ordering)
    }

    /// Whether the type (deeply) contains `never` (an uninferable `none` or empty list).
    pub(super) fn contains_never(&self, ty: TyId) -> bool {
        match self.types.kind(ty) {
            TyKind::Never => true,
            TyKind::Optional(t)
            | TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Future(t) => self.contains_never(*t),
            TyKind::Array { elem, .. } | TyKind::Slice { elem, .. } => self.contains_never(*elem),
            TyKind::Tuple(elems) => elems.iter().any(|e| self.contains_never(*e)),
            TyKind::Link { target, .. } | TyKind::Raw { target, .. } => self.contains_never(*target),
            _ => false,
        }
    }
}

/// The lowered target of a link or owner type.
enum Pointee {
    /// shared storage `sync T` (its type carries the capability to write it)
    Sync(TyId),
    /// any other type
    Plain(TyId),
}
