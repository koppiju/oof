//! The values of associated constants (D201) at compile time: `u32::MAX`, `u16::BITS`, `f64::EPSILON`,
//! `Self::LIMIT`. A constant whose value is a number, `char` or `u1` is folded like a constant global: its uses
//! become the value itself, so it may appear in array lengths (`[u8; u16::BITS]`) and in the initializers of
//! constant globals, which are then folded too (`docs/language-reference/src/items/traits.md#associated-constants`).
//!
//! The value is evaluated from the constant's declaration for the type arguments of its impl (`impl T: int` with
//! `T = u16`), so the type queries of `cix.num` (`bits[T]()`) give the values of the concrete type. Constants of
//! other types (`Self::ORIGIN = Point(0, 0)`) and constants used with a type parameter (`T::MAX` in a generic
//! function) stay calls of their functions; monomorphization makes those concrete.
//!
//! The lookup reads the declarations directly (not the function signatures), so it works from the start of type
//! checking, also for the array lengths in the fields of structs.

use super::Checker;
use super::consts::{ConstScope, int_ty_of};
use super::expr::is_builtin_receiver;
use super::types::primitive;
use crate::datastructures::cix::{CixOp, cix_intrinsic};
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

/// The value of a folded constant.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) enum ConstValue {
    /// an integer or `char` (a byte)
    Int(i128),
    Float(f64),
    Bool(bool),
}

impl ConstValue {
    /// The value as a HIR literal of a value of type `ty` (integers in two's complement, as the type checker
    /// stores literals).
    pub(super) fn literal(self, ty: &TyKind) -> hir::Lit {
        match (self, ty) {
            (ConstValue::Int(v), TyKind::Char) => hir::Lit::Char(v as u8),
            (ConstValue::Int(v), _) => hir::Lit::Int(v as u128),
            (ConstValue::Float(v), _) => hir::Lit::Float(v),
            (ConstValue::Bool(b), _) => hir::Lit::Bool(b),
        }
    }
}

impl Checker<'_> {
    /// The associated constant that `path` with the type arguments `explicit` names in the current context (`u32::MAX`,
    /// `T::BITS`, `Self::LIMIT`, `Point::ORIGIN`, `Pair[u8]::ZERO`) and the type arguments of its impl, if it names one.
    pub(super) fn assoc_constant_of_path(&mut self, path: &ast::Path, explicit: &[TyId]) -> Option<(DefId, Vec<TyId>)> {
        if let [ty, name] = path.segments.as_slice()
            && let Some(ty) = self.builtin_type_named(ty)
        {
            return self.builtin_constant(ty, &name.name);
        }
        let fs = match (path.segments.as_slice(), self.self_def) {
            ([ty, name], Some(def)) if ty.name == "Self" => self.program.assoc_fns(def, &name.name),
            _ => match self.program.resolve_path(self.module, path) {
                Some(Binding::Fns(fs)) => fs,
                _ => return None,
            },
        };
        let known = self.args_of_path(path, &fs, explicit);
        self.covering_constant(&fs, &known)
    }

    /// The error of naming the constant `hidden`, private to its module, as `name` at the place `at` in another module.
    pub(super) fn private_constant(&self, hidden: DefId, name: &str, at: (ModuleId, Span)) -> Diag {
        let d = Diag::error(at.0, at.1, format!("constant `{name}` is private"))
            .with_label(self.def_label(hidden, format!("`{name}` is declared here without `pub`")))
            .note("a constant without `pub` can only be used in the module that declares it")
            .hint(format!("declare the constant `pub` to use it in other modules: `pub .. {name} = ..`"));
        match self.sut_hint(hidden) {
            Some(h) => d.hint(h),
            None => d,
        }
    }

    /// The one of the associated constants `fs` (of one name and type) whose impl covers the type with the arguments
    /// `known`, with the type arguments of the impl: of `impl Pair[u8]` and `impl Pair[u16]` the second one for
    /// `Pair[u16]`. Without `known` the type arguments are left open; a value that does not depend on them exists then.
    pub(super) fn covering_constant(&mut self, fs: &[DefId], known: &[TyId]) -> Option<(DefId, Vec<TyId>)> {
        let constants: Vec<DefId> = fs.iter().copied().filter(|f| self.is_assoc_constant(*f)).collect();
        if known.is_empty() {
            return match constants.as_slice() {
                [f] => Some((*f, Vec::new())),
                _ => None,
            };
        }
        let mut covering = constants.into_iter().filter_map(|f| {
            let instance = match self.kind_of(self.fn_items.get(&f)?.self_ty?) {
                TyKind::Struct { def, args } if args.len() == known.len() => TyKind::Struct { def, args: known.to_vec() },
                TyKind::Enum { def, args } if args.len() == known.len() => TyKind::Enum { def, args: known.to_vec() },
                _ => return None,
            };
            let instance = self.types.intern(instance);
            Some((f, self.constant_impl_args(f, instance)?))
        });
        let found = covering.next()?;
        covering.next().is_none().then_some(found)
    }

    /// The built-in type a path names before `::` (`u32`, a type parameter, `Self` in an impl of a built-in type).
    fn builtin_type_named(&mut self, ty: &ast::Ident) -> Option<TyId> {
        match (ty.name.as_str(), self.self_ty) {
            ("Self", Some(st)) if is_builtin_receiver(&self.kind_of(st)) => Some(st),
            ("Self", _) => None,
            (name, _) => match primitive(name) {
                Some(kind) => Some(self.types.intern(kind)),
                None => self.lookup_param(ty).or_else(|| self.builtin_type_alias(ty)),
            },
        }
    }

    /// The associated constant `name` that the standard library declares for the built-in type `ty`, and the type
    /// arguments of its impl: the first impl whose self type matches and whose bounds `ty` satisfies.
    fn builtin_constant(&mut self, ty: TyId, name: &str) -> Option<(DefId, Vec<TyId>)> {
        let candidates: Vec<DefId> = self
            .builtin_methods
            .iter()
            .copied()
            .filter(|f| self.is_assoc_constant(*f) && self.program.def(*f).name == name)
            .collect();
        candidates.into_iter().find_map(|f| Some((f, self.constant_impl_args(f, ty)?)))
    }

    /// The type arguments of the impl of the constant `f` for the type `ty`, if the impl covers it.
    pub(super) fn constant_impl_args(&mut self, f: DefId, ty: TyId) -> Option<Vec<TyId>> {
        let pattern = self.fn_items.get(&f)?.self_ty?;
        let generics = self.generics_of(f);
        let args = self.instance_args(pattern, ty, generics.inherited)?;
        let bounds: Vec<(TyId, DefId)> = generics.params[..generics.inherited]
            .iter()
            .zip(&args)
            .flat_map(|(p, a)| p.bounds.iter().map(move |b| (*a, *b)))
            .collect();
        bounds.into_iter().all(|(a, b)| self.implements(a, b)).then_some(args)
    }

    /// The declared type of the constant `f` with the impl's type arguments `args`.
    pub(super) fn assoc_constant_ty(&mut self, f: DefId, args: &[TyId]) -> TyId {
        let saved = self.save_context();
        self.enter_fn(f);
        let ty = self.lower_ty(&self.fn_items[&f].f.sig.ret);
        self.restore_context(saved);
        self.types.subst(ty, args)
    }

    /// The folded value of the constant `f` with the impl's type arguments `args`, if it is a number, `char` or
    /// `u1` that can be computed at compile time (memoized; `None` for a constant that reads itself).
    pub(super) fn assoc_constant_folded(&mut self, f: DefId, args: &[TyId]) -> Option<ConstValue> {
        if args.iter().any(|a| self.types.has_params(*a)) {
            return None;
        }
        let key = (f, args.to_vec());
        if let Some(v) = self.assoc_const_cache.get(&key) {
            return *v;
        }
        if self.const_evaluating.contains(&f) {
            return None;
        }
        self.const_evaluating.push(f);
        let saved = self.save_context();
        self.enter_fn(f);
        let info = &self.fn_items[&f];
        let (value, ret) = (info.f.body.as_ref().and_then(|b| b.tail.as_deref()), &info.f.sig.ret);
        let ty = self.lower_ty(ret);
        let ty = self.types.subst(ty, args);
        let expected = self.arithmetic_ty(ty);
        let v = value.and_then(|e| self.eval_constant(e, args, expected));
        let v = v.and_then(|v| self.fit_constant(v, ty));
        self.restore_context(saved);
        self.const_evaluating.pop();
        self.assoc_const_cache.insert(key, v);
        v
    }

    /// The literal of the folded constant `f` with the impl's type arguments `args`, if it folds.
    pub(super) fn folded_constant_expr(
        &mut self,
        f: DefId,
        args: &[TyId],
        span: Span,
        origin: ast::NodeId,
    ) -> Option<hir::ExprId> {
        let v = self.assoc_constant_folded(f, args)?;
        let ty = self.fns.get(&f)?.ret;
        let ty = self.types.subst(ty, args);
        let lit = v.literal(&self.kind_of(ty));
        let e = self.add_expr(hir::ExprKind::Lit(lit), ty, span, origin);
        self.b.folded_constants.push((e, f));
        Some(e)
    }

    /// Evaluates the value `e` of a constant in its declaration's context; `args` are the impl's type arguments,
    /// `ty` is the type of the constant if that is an integer type. An integer expression is a constant expression
    /// like any other; what remains here are floats, `u1` values and the conversions to floats.
    fn eval_constant(&mut self, e: &ast::Expr, args: &[TyId], ty: Option<IntTy>) -> Option<ConstValue> {
        use ast::ExprKind as K;
        use ConstValue::*;
        let scope = ConstScope { module: self.module, args };
        if let Ok(v) = self.const_int_in(scope, e, ty) {
            return Some(Int(v));
        }
        Some(match &e.kind {
            K::Lit(ast::Lit::Float { value, .. }) => Float(*value),
            K::Lit(ast::Lit::Bool(b)) => Bool(*b),
            K::Paren(inner) => self.eval_constant(inner, args, None)?,
            K::Block(b) if b.stmts.is_empty() => self.eval_constant(b.tail.as_deref()?, args, None)?,
            K::Unary { op, operand } => match (op, self.eval_constant(operand, args, None)?) {
                (ast::UnOp::Neg, Float(v)) => Float(-v),
                (ast::UnOp::Not, Bool(b)) => Bool(!b),
                _ => return None,
            },
            K::Binary { op, lhs, rhs } => {
                binary(*op, self.eval_constant(lhs, args, None)?, self.eval_constant(rhs, args, None)?)?
            }
            K::Cast { expr, ty } => {
                let ty = self.lower_ty_in(scope, ty);
                let TyKind::Float(f) = self.kind_of(ty) else { return None };
                match self.eval_constant(expr, args, None)? {
                    Int(v) => Float(f.round(v as f64)),
                    Float(v) => Float(f.round(v)),
                    Bool(_) => return None,
                }
            }
            K::Path { path, type_args } => {
                let (f, inner) = self.assoc_constant_in(scope, path, type_args)?;
                self.assoc_constant_folded(f, &inner)?
            }
            K::Call { callee, args: call_args }
                if let Some((_, x)) = self.converted_value(scope.module, callee, call_args) =>
            {
                self.eval_constant(x, args, None)?
            }
            K::Call { callee, args: call_args } if call_args.is_empty() => {
                let (op, ty) = self.type_query(scope, callee)?;
                Bool((op == CixOp::IsSigned).then(|| ty.is_signed())?)
            }
            _ => return None,
        })
    }

    /// The associated constant that `path` with the type arguments `type_args` names in `scope`, with the type arguments
    /// of its impl. (What is wrong with the type arguments is reported where the expression is checked.)
    pub(super) fn assoc_constant_in(
        &mut self,
        scope: ConstScope<'_>,
        path: &ast::Path,
        type_args: &[ast::Type],
    ) -> Option<(DefId, Vec<TyId>)> {
        let saved = std::mem::replace(&mut self.module, scope.module);
        let explicit: Vec<TyId> = self.silently(|this| this.leading_args(path, type_args));
        let found = self.assoc_constant_of_path(path, &explicit);
        self.module = saved;
        let (f, inner) = found?;
        Some((f, inner.into_iter().map(|t| self.types.subst(t, scope.args)).collect()))
    }

    /// The type query of `cix.num` that the callee `bits[T]` of a call in `scope` names, with the integer type it is
    /// asked for.
    fn type_query(&mut self, scope: ConstScope<'_>, callee: &ast::Expr) -> Option<(CixOp, IntTy)> {
        let (path, ty_arg) = generic_callee(callee)?;
        let op = self.type_query_named(scope.module, path)?;
        let ty = self.lower_ty_in(scope, &ty_arg);
        Some((op, int_ty_of(&self.types, ty)?))
    }

    /// The value and the type of the call of the type query `callee` (`bits[T]()`, `min_value[T]()`,
    /// `max_value[T]()`) in `scope`, if it is one that gives an integer.
    pub(super) fn type_query_int(&mut self, scope: ConstScope<'_>, callee: &ast::Expr) -> Option<(i128, IntTy)> {
        let (op, ty) = self.type_query(scope, callee)?;
        match op {
            CixOp::Bits => Some((i128::from(ty.bits()), IntTy::U32)),
            CixOp::MinValue => Some((ty.range().0, ty)),
            CixOp::MaxValue => Some((ty.range().1, ty)),
            _ => None,
        }
    }

    /// The type query of `cix.num` (`bits`, `min_value`, `max_value`, `is_signed`) that `path` names.
    fn type_query_named(&mut self, module: ModuleId, path: &ast::Path) -> Option<CixOp> {
        let Some(Binding::Fns(fs)) = self.program.resolve_path(module, path) else { return None };
        let [f] = fs.as_slice() else { return None };
        let op = match self.cix.get(f) {
            Some(op) => *op,
            None => {
                let item = self.fn_items.get(f)?.item;
                let attr = item.attrs.iter().find(|a| a.name.name == "intrinsic")?;
                let [ast::Expr { kind: ast::ExprKind::Lit(ast::Lit::Str(name)), .. }] = attr.args.as_slice() else {
                    return None;
                };
                cix_intrinsic(&String::from_utf8_lossy(name))?.op
            }
        };
        op.is_type_query().then_some(op)
    }

    /// The value `v` as a value of the constant's type `ty`, if it is one: an integer in the type's range, a
    /// `char`, a float (rounded to `f32`), a `u1`.
    fn fit_constant(&mut self, v: ConstValue, ty: TyId) -> Option<ConstValue> {
        match (v, self.kind_of(ty)) {
            (ConstValue::Int(v), TyKind::Int(it)) => {
                let (lo, hi) = it.range();
                (lo..=hi).contains(&v).then_some(ConstValue::Int(v))
            }
            (ConstValue::Int(v), TyKind::Char) => (0..=u8::MAX as i128).contains(&v).then_some(ConstValue::Int(v)),
            (ConstValue::Int(v), TyKind::Float(f)) => Some(ConstValue::Float(f.round(v as f64))),
            (ConstValue::Float(v), TyKind::Float(f)) => Some(ConstValue::Float(f.round(v))),
            (ConstValue::Bool(b), TyKind::Bool) => Some(ConstValue::Bool(b)),
            _ => None,
        }
    }
}

/// The function and the one type argument of a callee `f[T]` (written as brackets after a path, or with the
/// type arguments of the path).
fn generic_callee(callee: &ast::Expr) -> Option<(&ast::Path, ast::Type)> {
    match &callee.kind {
        ast::ExprKind::Path { path, type_args } => match type_args.as_slice() {
            [t] => Some((path, t.clone())),
            _ => None,
        },
        ast::ExprKind::Index { base, index } => match &base.kind {
            ast::ExprKind::Path { path, type_args } if type_args.is_empty() => Some((path, index.as_type()?)),
            _ => None,
        },
        _ => None,
    }
}

/// A binary operator on constants that are no integers: the arithmetic of floats and the logic of `u1`.
fn binary(op: ast::BinOp, a: ConstValue, b: ConstValue) -> Option<ConstValue> {
    use ast::BinOp::*;
    use ConstValue::*;
    Some(match (a, b) {
        (Float(a), Float(b)) => Float(match op {
            Add => a + b,
            Sub => a - b,
            Mul => a * b,
            Div => a / b,
            _ => return None,
        }),
        (Bool(a), Bool(b)) => Bool(match op {
            And => a && b,
            Or => a || b,
            _ => return None,
        }),
        _ => return None,
    })
}
