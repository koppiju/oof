//! Constant expressions: evaluation of integer constants (array lengths, repetition counts, enum
//! discriminants, the values of constant globals) and the rules for the initializers of global variables
//! (`docs/language-reference/src/items/globals.md`).
//!
//! The evaluation reads the syntax tree, because lengths and discriminants are needed before any expression is
//! checked. It finds the types of the operands itself ([`Checker::shown_int_ty`]) and leaves the arithmetic in a
//! type to `lints::constants::evaluate`, which the checks of function bodies use as well: a constant has one value,
//! whoever computes it. Why an expression has none: `const_errors.rs`.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, HashSet, VecDeque};

use super::coerce::int_widens;
use super::conditions;
use super::const_errors::{self, ConstError};
use super::const_scalars::ConstValue;
use super::expr::unparen;
use super::infer::default_int_ty;
use super::types::int_suffix_ty;
use super::{Checker, name_span, path_str};
use crate::datastructures::const_values::{ConstSite, Uncomputed};
use crate::datastructures::cix::CixOp;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind, Types};
use crate::passes::resolver::Binding;

/// The globals read by the initializer of each global (with the span of the read).
pub(super) type InitDeps = BTreeMap<DefId, Vec<(DefId, Span)>>;

/// What [`Checker::scan_const`] finds in the initializer of a global: the globals it reads (with the span of the
/// read) and whether it is a constant expression. An initializer that is not one runs at run time (D103).
pub(super) struct ConstScan {
    pub(super) reads: Vec<(DefId, Span)>,
    pub(super) constant: bool,
    /// the default values around the code being scanned
    within: Vec<DefId>,
}

impl Default for ConstScan {
    fn default() -> Self {
        ConstScan { reads: Vec::new(), constant: true, within: Vec::new() }
    }
}

/// Where a constant expression is written: its names are those of `module`, its type parameters stand for `args` (the
/// type arguments of the impl of an associated constant, else none).
#[derive(Clone, Copy)]
pub(super) struct ConstScope<'a> {
    pub(super) module: ModuleId,
    pub(super) args: &'a [TyId],
}

/// Truncates `v` to the integer type of `bits` bits (two's complement), as `as` does.
pub(super) fn truncate(v: i128, bits: u32, signed: bool) -> i128 {
    let masked = (v as u128) & (u128::MAX >> (128 - bits));
    if signed && masked >> (bits - 1) == 1 { masked as i128 - (1i128 << bits) } else { masked as i128 }
}

/// `ty` as an integer type, if it is one.
pub(super) fn int_ty_of(types: &Types, ty: TyId) -> Option<IntTy> {
    match types.kind(ty) {
        TyKind::Int(it) => Some(*it),
        _ => None,
    }
}

impl<'p> Checker<'p> {
    /// Whether a global variable is mutable (`mut`, `sync` or `@tls`) and thus not a constant.
    pub(super) fn is_mutable_static(item: &ast::Item, s: &ast::StaticItem) -> bool {
        s.modifier != ast::DeclModifier::None || Self::has_attr(&item.attrs, "tls")
    }

    /// Evaluates a length (of an array type or a repetition) in the current module. `None` for one without a value,
    /// which is reported (`negative_msg` for a negative value). A length is a `usize`: a larger value is an error, not
    /// its low 64 bits.
    pub(super) fn const_len(&mut self, e: &ast::Expr, negative_msg: &str) -> Option<u64> {
        match self.const_length(e) {
            Ok(n) if n < 0 => {
                self.error_because(
                    e.span,
                    negative_msg,
                    format!("the value of this length is {n}"),
                    "use a length of 0 or more",
                );
                None
            }
            Ok(n) => {
                let length = u64::try_from(n).ok();
                if length.is_none() {
                    self.error_because(
                        e.span,
                        format!("the length {n} is too large"),
                        format!("a length is a `usize`, which holds 0 to {}", u64::MAX),
                        "use a smaller length",
                    );
                }
                length
            }
            Err(error) => {
                self.report_const_error(
                    e,
                    error,
                    "a length is a `usize` that is computed at compile time",
                    "write an integer literal or an expression of constants",
                );
                None
            }
        }
    }

    /// The value of the length `e` in the current module. Operands that show no type are numbers, so an intermediate
    /// result may leave the range of a `usize` (`5 - 6 + 4`); only an expression that needs a type (`~250 & 7`)
    /// computes in `usize`, the type of a length.
    pub(super) fn const_length(&mut self, e: &ast::Expr) -> Result<i128, ConstError> {
        let number = self.silently(|this| this.const_int(this.module, e));
        number.or_else(|_| self.const_int_as(self.module, e, Some(IntTy::Usize)))
    }

    /// The value of the discriminant `e` of `module`. A discriminant has no declared type: an expression that needs
    /// one (`~0`) computes in the type its literals have by default, as in `x := ~0`.
    pub(super) fn const_discriminant(&mut self, module: ModuleId, e: &ast::Expr) -> Result<i128, ConstError> {
        let default = literal_values(e).map(|literals| default_int_ty(&literals));
        let number = self.silently(|this| this.const_int(module, e));
        number.or_else(|_| self.const_int_as(module, e, default))
    }

    /// What compile-time evaluation computed for the expression at `span` of `module` (D238), if it is one of the
    /// expressions it evaluates.
    pub(super) fn computed_const(&self, module: ModuleId, span: Span) -> Option<ConstSite> {
        self.program.consts.get(&self.program.module(module).name, span)
    }

    /// Whether the constant expression `e` of `module` has no value yet because a later stage of compile-time
    /// evaluation computes it, or a global that it reads. In the final check: whether its computation failed, which
    /// has been reported. Then nothing is reported about `e`.
    pub(super) fn const_pending(&self, module: ModuleId, e: &ast::Expr) -> bool {
        let pending = |m, span| (self.computed_const(m, span) == Some(ConstSite::Pending)).then_some(());
        !self.program.consts.is_empty() && self.find_read(module, e, &mut HashSet::new(), &pending).is_some()
    }

    /// Why compile-time evaluation has no value for the constant expression `e` of `module`, if it tried to compute it or
    /// a global that it reads.
    pub(super) fn uncomputed_reason(&self, module: ModuleId, e: &ast::Expr) -> Option<&'p Uncomputed> {
        let reason = |m, span| self.program.consts.uncomputed_reason(&self.program.module(m).name, span);
        self.find_read(module, e, &mut HashSet::new(), &reason)
    }

    /// Whether an error is reported already in the constant expression `e` of `module` or in the value of a global that
    /// it reads.
    pub(super) fn has_reported_error(&self, module: ModuleId, e: &ast::Expr) -> bool {
        let reported =
            |m, span: Span| self.diags.errors().any(|d| d.module == m && span.contains(d.span)).then_some(());
        self.find_read(module, e, &mut HashSet::new(), &reported).is_some()
    }

    /// The first thing that `find` gives for an operand of the constant expression `e` of `module` or for the value of
    /// a global that it reads; `seen`: the globals visited so far.
    fn find_read<T>(
        &self,
        module: ModuleId,
        e: &ast::Expr,
        seen: &mut HashSet<DefId>,
        find: &impl Fn(ModuleId, Span) -> Option<T>,
    ) -> Option<T> {
        use ast::ExprKind as K;
        if let Some(found) = find(module, e.span) {
            return Some(found);
        }
        // (a value that was computed needs nothing else)
        if self.computed_const(module, e.span).is_some() {
            return None;
        }
        match &e.kind {
            K::Paren(x) | K::Unary { operand: x, .. } | K::Cast { expr: x, .. } => self.find_read(module, x, seen, find),
            K::Block(b) => self.find_read(module, b.tail.as_ref()?, seen, find),
            K::Binary { lhs, rhs, .. } => {
                self.find_read(module, lhs, seen, find).or_else(|| self.find_read(module, rhs, seen, find))
            }
            K::Call { callee, args } => {
                let (_, x) = self.converted_value(module, callee, args)?;
                self.find_read(module, x, seen, find)
            }
            K::Path { path, .. } => match self.program.resolve_path(module, path) {
                Some(Binding::Def(d)) if seen.insert(d) => {
                    let (m, _, s) = self.static_items.get(&d)?;
                    self.find_read(*m, &s.value, seen, find)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Evaluates an integer constant expression of `module` that nothing gives a type (const arguments; lengths and
    /// discriminants: [`Self::const_length`], [`Self::const_discriminant`]). An expression that compile-time
    /// evaluation computes has its value; one without a value yet is no constant (the types that use one are the
    /// error type, see `passes::const_stages`).
    ///
    /// Operands that show a type compute in it ([`Self::const_int_as`]). The others are numbers: their operators
    /// have the result of the mathematical operation, which is that of every integer type the operands and the
    /// result fit, and `~` has none.
    pub(super) fn const_int(&mut self, module: ModuleId, e: &ast::Expr) -> Result<i128, ConstError> {
        self.const_int_as(module, e, None)
    }

    /// [`Self::const_int`] of an expression whose context gives it the type `expected` (the declared type of the
    /// global it initializes, the type of the bound of a loop).
    pub(super) fn const_int_as(
        &mut self,
        module: ModuleId,
        e: &ast::Expr,
        expected: Option<IntTy>,
    ) -> Result<i128, ConstError> {
        self.const_int_in(ConstScope { module, args: &[] }, e, expected)
    }

    /// [`Self::const_int_as`] of an expression of `scope`.
    ///
    /// The value is the one the program computes, or there is none. Every operator computes in the type of its
    /// operands, as [`constants::evaluate`] says for all of the compiler: the type its operands show
    /// ([`Self::shown_int_ty`]), else `expected`. A result outside of the type and a literal that does not fit it
    /// are errors, never wrapped values.
    pub(super) fn const_int_in(
        &mut self,
        scope: ConstScope<'_>,
        e: &ast::Expr,
        expected: Option<IntTy>,
    ) -> Result<i128, ConstError> {
        use ast::ExprKind as K;
        let at = (scope.module, e.span);
        let not_constant = || ConstError::not_constant(at.0, at.1);
        match self.computed_const(scope.module, e.span) {
            Some(ConstSite::Value(v)) => return Ok(v),
            Some(ConstSite::Pending) => return Err(ConstError::not_constant(at.0, at.1)),
            None => {}
        }
        match &e.kind {
            K::Lit(ast::Lit::Int { value, suffix }) => literal(at, *value as i128, suffix.map(int_suffix_ty).or(expected)),
            K::Lit(ast::Lit::Char(c)) => Ok(*c as i128),
            K::Paren(inner) => self.const_int_in(scope, inner, expected),
            K::Block(b) if b.stmts.is_empty() && b.tail.is_some() => {
                self.const_int_in(scope, b.tail.as_ref().unwrap(), expected)
            }
            // a literal with its sign is one number: `-128i8`
            K::Unary { op: ast::UnOp::Neg, operand }
                if let K::Lit(ast::Lit::Int { value, suffix }) = &unparen(operand).kind =>
            {
                literal(at, -(*value as i128), suffix.map(int_suffix_ty).or(expected))
            }
            K::Unary { op: op @ (ast::UnOp::Neg | ast::UnOp::BitNot), operand } => {
                let ty = self.shown_int_ty(scope, operand).or(expected);
                let v = self.const_int_in(scope, operand, ty)?;
                match (op, ty) {
                    (ast::UnOp::Neg, _) => match (const_errors::negation(at, v, ty), ty) {
                        (Err(error), Some(it)) => {
                            let operands = [(&**operand, self.shown_int_ty(scope, operand))];
                            Err(self.explain_operand_type(error, (scope, e), &operands, it, expected))
                        }
                        (r, _) => r,
                    },
                    (_, Some(it)) => Ok(truncate(!v, it.bits(), it.is_signed())),
                    (_, None) => Err(const_errors::untyped_not(at)),
                }
            }
            K::Binary { op, lhs, rhs } => self.const_operation(scope, e, *op, (lhs, rhs), expected),
            K::Cast { expr, ty } => {
                let t = self.lower_ty_in(scope, ty);
                let it = int_ty_of(&self.types, t).ok_or_else(not_constant)?;
                Ok(truncate(self.const_operand(scope, expr, Some(it))?, it.bits(), it.is_signed()))
            }
            K::Sizeof(ty) => {
                let t = self.lower_ty_in(scope, ty);
                match self.types.fixed_size(t) {
                    Some(s) => Ok(s as i128),
                    None => {
                        let t = self.ty_str(t);
                        Err(const_errors::unknown_size(at, &t))
                    }
                }
            }
            K::Path { path, type_args } if let Some((v, _)) = self.assoc_constant_int(scope, path, type_args, e.span) => v,
            K::Call { callee, args } if args.is_empty() => {
                self.type_query_int(scope, callee).map(|(v, _)| v).ok_or_else(not_constant)
            }
            K::Call { callee, args } if let Some((ext, x)) = self.converted_value(scope.module, callee, args) => {
                let original = self.original_int_ty(ext);
                self.const_int_in(scope, x, original)
            }
            K::Path { path, .. } => match self.program.resolve_path(scope.module, path) {
                Some(Binding::Def(d)) => match self.program.def(d).kind {
                    DefKind::Static => self.const_read(d, at),
                    DefKind::Variant => self.variant_discriminant(d).ok_or_else(not_constant),
                    _ => Err(not_constant()),
                },
                _ => Err(const_errors::unknown_name(at, &path_str(path))),
            },
            _ => Err(not_constant()),
        }
    }

    /// The operation `e`, `lhs op rhs`, of [`Self::const_int_as`]: computed in the common type the operands show, else
    /// in `expected`. The amount of a shift has a type of its own.
    fn const_operation(
        &mut self,
        scope: ConstScope<'_>,
        e: &ast::Expr,
        op: ast::BinOp,
        (lhs, rhs): (&ast::Expr, &ast::Expr),
        expected: Option<IntTy>,
    ) -> Result<i128, ConstError> {
        let shift = matches!(op, ast::BinOp::Shl | ast::BinOp::Shr);
        let at = (scope.module, e.span);
        let shown = (self.shown_int_ty(scope, lhs), self.shown_int_ty(scope, rhs));
        let ty = match shown {
            (left, _) if shift => left,
            (Some(l), Some(r)) => match common_int_ty(l, r) {
                Some(ty) => Some(ty),
                None => {
                    let (a, b) = (self.const_int_in(scope, lhs, None)?, self.const_int_in(scope, rhs, None)?);
                    return in_both_types(at, op, (lhs.span, l, a), (rhs.span, r, b));
                }
            },
            (l, r) => l.or(r),
        };
        let ty = ty.or(expected);
        let a = self.const_int_in(scope, lhs, ty)?;
        let b = if shift { self.const_operand(scope, rhs, None)? } else { self.const_int_in(scope, rhs, ty)? };
        match ty {
            // a division by zero has no result in any type
            Some(it) if b == 0 && matches!(op, ast::BinOp::Div | ast::BinOp::Rem) => {
                const_errors::typed_operation(at, op, it, a, b)
            }
            Some(it) => const_errors::typed_operation(at, op, it, a, b).map_err(|error| {
                let operands = [(lhs, shown.0), (rhs, shown.1.filter(|_| !shift))];
                self.explain_operand_type(error, (scope, e), &operands, it, expected)
            }),
            None => const_errors::untyped_operation(at, op, a, b),
        }
    }

    /// The value of an operand that takes no type from the operation it belongs to: the operand of a conversion to
    /// `target`, the amount of a shift. If it shows no type either, its literals have the type they have in a
    /// function (`check_cast`): `target` if the operand is plain arithmetic on literals that all fit it, else their
    /// default type.
    fn const_operand(
        &mut self,
        scope: ConstScope<'_>,
        e: &ast::Expr,
        target: Option<IntTy>,
    ) -> Result<i128, ConstError> {
        if let Some(literals) = literal_values(e)
            && self.shown_int_ty(scope, e).is_none()
        {
            let fitting = target.filter(|_| conditions::is_constant(e));
            let fitting = fitting.filter(|it| literals.iter().all(|v| fits(*v, Some(*it))));
            let ty = fitting.unwrap_or_else(|| default_int_ty(&literals));
            let value = self.const_int_in(scope, e, Some(ty));
            return value.map_err(|error| self.explain_default_type(error, (scope, e), ty, target));
        }
        self.const_int_in(scope, e, None)
    }

    /// The integer type that the constant expression `e` of `scope` shows, if any: that of a literal with a
    /// suffix, of a conversion, of a global or an associated constant of an integer type, of `sizeof`, and of the
    /// operators on them (the common type of the operands, the type of the shifted operand). Reports nothing.
    pub(super) fn shown_int_ty(&mut self, scope: ConstScope<'_>, e: &ast::Expr) -> Option<IntTy> {
        use ast::ExprKind as K;
        if self.computed_const(scope.module, e.span).is_some() {
            return None;
        }
        match &e.kind {
            K::Lit(ast::Lit::Int { suffix, .. }) => suffix.map(int_suffix_ty),
            K::Paren(inner) | K::Unary { op: ast::UnOp::Neg | ast::UnOp::BitNot, operand: inner } => {
                self.shown_int_ty(scope, inner)
            }
            K::Block(b) if b.stmts.is_empty() => self.shown_int_ty(scope, b.tail.as_ref()?),
            K::Binary { op: ast::BinOp::Shl | ast::BinOp::Shr, lhs, .. } => self.shown_int_ty(scope, lhs),
            K::Binary { lhs, rhs, .. } => match (self.shown_int_ty(scope, lhs), self.shown_int_ty(scope, rhs)) {
                (Some(l), Some(r)) => common_int_ty(l, r),
                (l, r) => l.or(r),
            },
            K::Cast { ty, .. } => {
                // the evaluation reports what is wrong with the type
                let t = self.silently(|this| this.lower_ty_in(scope, ty));
                int_ty_of(&self.types, t)
            }
            K::Sizeof(_) => Some(IntTy::Usize),
            K::Path { path, type_args } if let Some((_, ty)) = self.assoc_constant_int(scope, path, type_args, e.span) => ty,
            K::Call { callee, args } if args.is_empty() => self.type_query_int(scope, callee).map(|(_, ty)| ty),
            K::Call { callee, args } => {
                let (ext, _) = self.converted_value(scope.module, callee, args)?;
                self.original_int_ty(ext)
            }
            K::Path { path, .. } => match self.program.resolve_path(scope.module, path) {
                Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Static => self.static_int_ty(d),
                _ => None,
            },
            _ => None,
        }
    }

    /// The type of the global `d` if it is an integer type. A constant can be needed before the types of the
    /// globals are recorded (in a discriminant, in the length of a field): the type is read off its declaration
    /// then, if that names a type without arguments.
    fn static_int_ty(&mut self, d: DefId) -> Option<IntTy> {
        if let Some(ty) = self.static_tys.get(&d).copied() {
            return self.arithmetic_ty(ty);
        }
        let (module, _, s) = self.static_items.get(&d).copied()?;
        if !names_plain_type(&s.ty) {
            return None;
        }
        let ty = self.silently(|this| this.lower_ty_in(ConstScope { module, args: &[] }, &s.ty));
        self.arithmetic_ty(ty)
    }

    /// The integer type that the `ext` type `ext` is made from, if it is made from one.
    fn original_int_ty(&mut self, ext: DefId) -> Option<IntTy> {
        let original = self.exts.get(&ext)?.repr;
        self.arithmetic_ty(original)
    }

    /// The extension type `Name` and the value `x` of the call `callee(args)` in `module` if it is a conversion
    /// `Name(x)` into an extension type, which keeps the value.
    pub(super) fn converted_value<'e>(
        &self,
        module: ModuleId,
        callee: &ast::Expr,
        args: &'e [ast::Arg],
    ) -> Option<(DefId, &'e ast::Expr)> {
        let ([arg], ast::ExprKind::Path { path, .. }) = (args, &callee.kind) else { return None };
        let Some(Binding::Def(d)) = self.program.resolve_path(module, path) else { return None };
        let made = self.program.def(d).kind == DefKind::Extension && self.program.named_target(d).is_none();
        made.then_some((d, &arg.value))
    }

    /// The integer type in which the operators compute on values of type `ty`: `ty` itself, or the representation of
    /// an `ext` type.
    pub(super) fn arithmetic_ty(&mut self, ty: TyId) -> Option<IntTy> {
        let number = self.primitive_repr(ty).unwrap_or(ty);
        int_ty_of(&self.types, number)
    }

    /// The result of `f` without the diagnostics it reports: for a second look at something that is reported when
    /// it is checked.
    pub(super) fn silently<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let reported = self.diags.list.len();
        let r = f(self);
        self.diags.list.truncate(reported);
        r
    }

    /// The value of the associated constant that `path` names in `scope` (`u16::BITS`), if it names one, with
    /// its type if that is an integer type: an error (at the path, `span`) if it is not an integer that folds.
    fn assoc_constant_int(
        &mut self,
        scope: ConstScope<'_>,
        path: &ast::Path,
        type_args: &[ast::Type],
        span: Span,
    ) -> Option<(Result<i128, ConstError>, Option<IntTy>)> {
        let (f, args) = self.assoc_constant_in(scope, path, type_args)?;
        let name = name_span(path);
        if scope.module != self.program.def(f).module && !self.sees_fn(f, name) {
            let error = self.private_constant(f, &path_str(path), (scope.module, name));
            return Some((Err(ConstError::NotConstant(error)), None));
        }
        let value = match self.assoc_constant_folded(f, &args) {
            Some(ConstValue::Int(v)) => Ok(v),
            _ => {
                let declared = self.def_label(f, "this is its value, which must be a constant integer expression");
                Err(const_errors::not_an_integer((scope.module, span), &path_str(path), declared))
            }
        };
        let ty = self.assoc_constant_ty(f, &args);
        Some((value, self.arithmetic_ty(ty)))
    }

    /// Lowers a type of `scope` while evaluating a constant (keeping `Self` of the current context).
    pub(super) fn lower_ty_in(&mut self, scope: ConstScope<'_>, ty: &ast::Type) -> TyId {
        let saved = (self.module, self.self_ty);
        self.module = scope.module;
        let t = self.lower_ty(ty);
        (self.module, self.self_ty) = saved;
        self.types.subst(t, scope.args)
    }

    /// The discriminant of an enum variant whose enum signature is already known.
    fn variant_discriminant(&self, variant: DefId) -> Option<i128> {
        let parent = self.program.def(variant).parent.unwrap();
        let sig = self.enums.get(&parent)?;
        sig.variants.iter().find(|v| v.def == variant).map(|v| v.discriminant)
    }

    /// The value of the global `d`, read at `at` in a constant expression.
    fn const_read(&mut self, d: DefId, at: (ModuleId, Span)) -> Result<i128, ConstError> {
        let Some((module, item, s)) = self.static_items.get(&d) else {
            return Err(ConstError::not_constant(at.0, at.1));
        };
        if Self::is_mutable_static(item, s) {
            return Err(const_errors::mutable_global(at, &s.name, *module));
        }
        // (its computed value is not a number)
        if matches!(&s.ty.kind, ast::TypeKind::Path { path, .. } if path_str(path) == "u1") {
            return Err(ConstError::not_constant(at.0, at.1));
        }
        self.const_static(d).map_err(|error| const_errors::in_global(error, &self.program.def(d).name, at))
    }

    /// The value of the immutable global `d`, or why it has none (memoized, also the reason).
    fn const_static(&mut self, d: DefId) -> Result<i128, ConstError> {
        if let Some(value) = self.const_cache.get(&d) {
            return value.clone();
        }
        let (module, _, s) = self.static_items[&d];
        if !self.static_tys.contains_key(&d) && !names_plain_type(&s.ty) {
            // its type is not known yet, and the value depends on it: no value for now
            return Err(ConstError::not_constant(module, s.value.span));
        }
        if let Some(start) = self.const_evaluating.iter().position(|x| *x == d) {
            let cycle: Vec<&str> =
                self.const_evaluating[start..].iter().map(|x| self.program.def(*x).name.as_str()).collect();
            return Err(ConstError::Failed(const_errors::cycle(module, s.name.span, &cycle)));
        }
        self.const_evaluating.push(d);
        let declared = self.static_int_ty(d);
        let value = self.const_int_as(module, &s.value, declared);
        self.const_evaluating.pop();
        self.const_cache.insert(d, value.clone());
        value
    }

    /// Folds the values of the immutable globals of integer or `char` type whose initializers are integer constant
    /// expressions into `static_consts`. Only values that fit the global's type are folded; an initializer whose
    /// value does not fit is left to the run-time initialization, which reports the overflow.
    /// Skipped after errors (no code is generated then, and evaluating erroneous initializers again would repeat
    /// their diagnostics).
    pub(super) fn fold_static_consts(&mut self) {
        if self.diags.has_errors() {
            return;
        }
        let mut globals: Vec<DefId> = self.static_items.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        globals.sort();
        for d in globals {
            let range = match self.types.kind(self.static_tys[&d]) {
                TyKind::Int(it) => it.range(),
                TyKind::Char => (0, u8::MAX as i128),
                _ => continue,
            };
            let (_, item, s) = self.static_items[&d];
            if Self::is_mutable_static(item, s) {
                continue;
            }
            if let Ok(v) = self.const_static(d)
                && (range.0..=range.1).contains(&v)
            {
                self.static_consts.insert(d, v);
            }
        }
    }

    /// Collects the globals the initializer of a global variable reads and whether it is a constant expression
    /// (`docs/language-reference/src/items/globals.md#constant-expressions`). The names in it are those of `module`.
    pub(super) fn scan_const(&self, module: ModuleId, e: &ast::Expr, scan: &mut ConstScan) {
        use ast::ExprKind as K;
        // computed at compile time (D238): a constant that reads no global any more
        if matches!(self.computed_const(module, e.span), Some(ConstSite::Value(_))) {
            return;
        }
        match &e.kind {
            K::Lit(_) | K::None | K::Sizeof(_) => {}
            K::Some(x) | K::Paren(x) | K::Cast { expr: x, .. } | K::Repeat { elem: x, .. } => self.scan_const(module, x, scan),
            K::Unary { op, operand } => {
                // a dereference needs an object, which exists only at run time
                scan.constant &= *op != ast::UnOp::Deref;
                self.scan_const(module, operand, scan)
            }
            K::Binary { lhs, rhs, .. } => {
                self.scan_const(module, lhs, scan);
                self.scan_const(module, rhs, scan);
            }
            K::List(xs) => xs.iter().for_each(|x| self.scan_const(module, x, scan)),
            K::Block(b) if b.stmts.is_empty() => {
                if let Some(t) = &b.tail {
                    self.scan_const(module, t, scan)
                }
            }
            K::Link { mutable: false, operand } if matches!(operand.kind, K::Path { .. }) => {
                self.scan_const(module, operand, scan)
            }
            K::Path { path, .. } => {
                if let Some(Binding::Def(d)) = self.program.resolve_path(module, path)
                    && self.program.def(d).kind == DefKind::Static
                {
                    // a mutable global may change after the compiler computed the constant
                    let mutable =
                        self.static_items.get(&d).is_some_and(|(_, item, s)| Self::is_mutable_static(item, s));
                    scan.constant &= !mutable;
                    scan.reads.push((d, e.span));
                }
            }
            K::Call { callee, args } if let Some((_, x)) = self.converted_value(module, callee, args) => {
                self.scan_const(module, x, scan)
            }
            K::Call { callee, args } => {
                // only field-wise constructors of structs and payload-carrying enum variants
                let constructed = match &callee.kind {
                    K::Path { path, .. } => self.program.resolve_path(module, path).and_then(|b| match b {
                        Binding::Def(d) => Some(d),
                        _ => None,
                    }),
                    _ => None,
                };
                let constructed = constructed
                    .filter(|d| matches!(self.program.def(*d).kind, DefKind::Struct | DefKind::Variant));
                scan.constant &= constructed.is_some();
                args.iter().for_each(|a| self.scan_const(module, &a.value, scan));
                if let Some(d) = constructed {
                    self.scan_omitted_args(d, args, e.span, scan);
                }
            }
            _ => scan.constant = false,
        }
    }

    /// Scans the default values that the construction of `ctor` (a struct or variant) at `call` with the arguments
    /// `args` contains. Their reads are located at the call: the values may be declared in another module.
    fn scan_omitted_args(&self, ctor: DefId, args: &[ast::Arg], call: Span, scan: &mut ConstScan) {
        for (default, module, value) in self.omitted_defaults(ctor, args) {
            // a default value that contains itself is reported where it is checked
            if scan.within.contains(&default) {
                continue;
            }
            let mut inner = ConstScan { within: [scan.within.as_slice(), &[default]].concat(), ..ConstScan::default() };
            self.scan_const(module, value, &mut inner);
            scan.constant &= inner.constant;
            scan.reads.extend(inner.reads.into_iter().map(|(global, _)| (global, call)));
        }
    }

    /// Whether the function `f` is an associated constant (D201).
    pub(super) fn is_assoc_constant(&self, f: DefId) -> bool {
        self.fn_items.get(&f).is_some_and(|i| i.f.constant)
    }

    /// Reports the value of an associated constant (D201, the body `body`, declared at `span`) unless it is a
    /// constant expression: literals, operators and casts of constants, immutable globals, other associated
    /// constants, constructors of structs and variants, and the type queries of `cix.num` (`num::bits[T]()`), which
    /// are constants once the type arguments are known.
    pub(super) fn check_constant_value(&mut self, body: &hir::Body, span: Span) {
        let hir::ExprKind::Block(b) = &body.expr(body.value).kind else { return };
        let constant = b.stmts.is_empty() && b.tail.is_some_and(|t| self.is_constant_expr(body, t));
        if !constant {
            self.error_because(
                span,
                "the value of an associated constant must be a constant expression",
                "the constant is the same value wherever it is used",
                "use literals, operators, casts, other constants and the type queries of `cix.num` (`num::bits[T]()`)",
            );
        }
    }

    /// Whether the expression `e` of `body` is a constant expression in the sense of [`Self::check_constant_value`].
    pub(super) fn is_constant_expr(&self, body: &hir::Body, e: hir::ExprId) -> bool {
        use hir::ExprKind as K;
        let all = |es: &[hir::ExprId]| es.iter().all(|x| self.is_constant_expr(body, *x));
        match &body.expr(e).kind {
            K::Lit(_) | K::Str(_) | K::Const(_) | K::None | K::SizeOf(_) => true,
            K::Some(x) | K::Cast(x) | K::Coerce { expr: x, .. } | K::Repeat { elem: x, .. } => self.is_constant_expr(body, *x),
            K::Unary { operand, .. } => self.is_constant_expr(body, *operand),
            K::Binary { lhs, rhs, .. } => all(&[*lhs, *rhs]),
            K::List(xs) | K::Tuple(xs) => all(xs),
            K::StructInit { fields, .. } | K::VariantInit { fields, .. } => all(fields),
            K::Static(d) => !self.static_items.get(d).is_some_and(|(_, item, s)| Self::is_mutable_static(item, s)),
            K::Call { callee, args, .. } => {
                let query = matches!(self.cix.get(callee), Some(CixOp::Bits | CixOp::MinValue | CixOp::MaxValue | CixOp::IsSigned));
                (query || self.is_assoc_constant(*callee)) && all(args)
            }
            K::Block(b) => b.stmts.is_empty() && b.tail.is_some_and(|t| self.is_constant_expr(body, t)),
            _ => false,
        }
    }

    /// Reports every cycle of constants of types that need each other's values (`A = Self::B`, `B = Self::A`, also by way
    /// of globals) once. The constants that have values are literals in the checked bodies, so only the uses of those
    /// without one are left there.
    pub(super) fn report_constant_cycles(&mut self) {
        let mut constants: Vec<DefId> = self.bodies.keys().copied().filter(|f| self.is_assoc_constant(*f)).collect();
        constants.sort();
        let mut reported = HashSet::new();
        for start in constants {
            if reported.contains(&start) {
                continue;
            }
            let Some(cycle) = self.constant_cycle(start) else { continue };
            reported.extend(cycle.iter().map(|(d, _)| *d));
            let names: Vec<String> = cycle.iter().map(|(d, _)| self.constant_name(*d)).collect();
            let def = self.program.def(start);
            let mut d = const_errors::constant_cycle(def.module, def.span, &names);
            for (i, (reader, at)) in cycle.iter().enumerate() {
                let read = &names[(i + 1) % names.len()];
                d = d.label(self.program.def(*reader).module, *at, format!("the value of `{read}` is needed here"));
            }
            self.emit(d);
        }
    }

    /// The shortest cycle of constants and globals from the constant `start` back to it, each with the place where it
    /// reads the next one.
    fn constant_cycle(&self, start: DefId) -> Option<Vec<(DefId, Span)>> {
        let mut read_by: BTreeMap<DefId, (DefId, Span)> = BTreeMap::new();
        let mut queue = VecDeque::from([start]);
        while let Some(reader) = queue.pop_front() {
            for (read, at) in self.constants_read(reader) {
                if let Entry::Vacant(first) = read_by.entry(read) {
                    first.insert((reader, at));
                    queue.push_back(read);
                }
            }
        }
        let mut cycle = vec![*read_by.get(&start)?];
        while let Some((reader, _)) = cycle.last().filter(|(d, _)| *d != start) {
            cycle.push(read_by[reader]);
        }
        cycle.reverse();
        Some(cycle)
    }

    /// The constants without a value and the globals that the value of the constant or global `d` reads.
    fn constants_read(&self, d: DefId) -> Vec<(DefId, Span)> {
        let Some(body) = self.bodies.get(&d).or_else(|| self.statics.get(&d).map(|(_, body)| body)) else { return Vec::new() };
        let read = |e: &hir::Expr| match &e.kind {
            hir::ExprKind::Call { callee, .. } if self.is_assoc_constant(*callee) => Some((*callee, e.span)),
            hir::ExprKind::Static(global) => Some((*global, e.span)),
            _ => None,
        };
        body.exprs.iter().filter_map(read).collect()
    }

    /// The constant or global `d` as it is named: a constant with its type (`Point::ORIGIN`).
    fn constant_name(&self, d: DefId) -> String {
        let name = &self.program.def(d).name;
        match self.fn_items.get(&d).and_then(|info| info.self_def) {
            Some(ty) => format!("{}::{name}", self.program.def(ty).name),
            None => name.clone(),
        }
    }

    /// Reports every cycle in the initialization dependencies of the globals once (at the first global of the
    /// cycle, listing its members).
    pub(super) fn report_init_cycles(&mut self, deps: &InitDeps) {
        let mut reported = HashSet::new();
        for &start in deps.keys() {
            // depth-first search with an explicit stack of (global, index of the next dependency)
            let mut stack = vec![(start, 0usize)];
            let mut path = vec![start];
            while let Some((cur, idx)) = stack.pop() {
                let Some(&(n, _)) = deps.get(&cur).and_then(|v| v.get(idx)) else {
                    path.pop();
                    continue;
                };
                stack.push((cur, idx + 1));
                if n == start {
                    let known = |p: &DefId| {
                        let (module, _, s) = self.static_items[p];
                        reported.contains(p) || self.error_reported_at(module, s.name.span)
                    };
                    if !path.iter().any(known) {
                        reported.extend(path.iter().copied());
                        let names: Vec<&str> = path.iter().map(|p| self.program.def(*p).name.as_str()).collect();
                        let (module, _, s) = self.static_items[&start];
                        self.module = module;
                        let mut d = const_errors::cycle(module, s.name.span, &names);
                        for (p, next) in path.iter().zip(path.iter().skip(1).chain([&start])) {
                            let read = deps[p].iter().find(|(n, _)| n == next).map(|(_, s)| *s);
                            let (pm, nn) = (self.static_items[p].0, self.program.def(*next).name.clone());
                            if let Some(at) = read {
                                d = d.label(pm, at, format!("`{nn}` is read here"));
                            }
                        }
                        self.emit(d);
                    }
                } else if !path.contains(&n) && deps.contains_key(&n) {
                    path.push(n);
                    stack.push((n, 0));
                }
            }
        }
    }
}

/// Whether `ty` is the name of a type without arguments (`u8`, `Len`): lowering it needs nothing but the name.
fn names_plain_type(ty: &ast::Type) -> bool {
    matches!(&ty.kind, ast::TypeKind::Path { args, .. } if args.is_empty())
}

/// Whether `v` is a value of the type `ty`; any number is one of no type.
fn fits(v: i128, ty: Option<IntTy>) -> bool {
    ty.is_none_or(|it| (it.range().0..=it.range().1).contains(&v))
}

/// The integer literal `v` (with its sign) at `at`, of the type `ty` if its suffix or its context gives one: no value
/// if it does not fit the type.
fn literal(at: (ModuleId, Span), v: i128, ty: Option<IntTy>) -> Result<i128, ConstError> {
    match ty {
        Some(it) if !fits(v, ty) => Err(const_errors::literal_error(at, v, it)),
        _ => Ok(v),
    }
}

/// The type in which an operator computes whose operands show the types `l` and `r`: the one of them that the
/// other one widens to, if any.
pub(super) fn common_int_ty(l: IntTy, r: IntTy) -> Option<IntTy> {
    if l == r || int_widens(r, l) {
        Some(l)
    } else {
        int_widens(l, r).then_some(r)
    }
}

/// The operation `op` at `at` on operands (their places, types and values) that show types without a common one. The
/// operator of a function rejects them; a length or a discriminant may mix them (`WIDTH * sizeof(T)` with a
/// `u32 WIDTH`) if the result is the same in both types.
fn in_both_types(
    at: (ModuleId, Span),
    op: ast::BinOp,
    lhs: (Span, IntTy, i128),
    rhs: (Span, IntTy, i128),
) -> Result<i128, ConstError> {
    let compute = |ty| const_errors::typed_operation(at, op, ty, lhs.2, rhs.2);
    match (compute(lhs.1), compute(rhs.1)) {
        (Ok(x), Ok(y)) if x == y => Ok(x),
        _ => Err(const_errors::mismatched_operands(at, op, (lhs.0, lhs.1), (rhs.0, rhs.1))),
    }
}

/// The literals (with their signs) whose common type the expression `e` has: those of its operators, without the
/// amounts of shifts. `None` if `e` consists of anything else than literals and operators.
pub(super) fn literal_values(e: &ast::Expr) -> Option<Vec<i128>> {
    use ast::ExprKind as K;
    match &e.kind {
        K::Lit(ast::Lit::Int { value, .. }) => Some(vec![i128::from(*value)]),
        K::Unary { op: ast::UnOp::Neg, operand }
            if let K::Lit(ast::Lit::Int { value, .. }) = &unparen(operand).kind =>
        {
            Some(vec![-i128::from(*value)])
        }
        K::Paren(x) | K::Unary { op: ast::UnOp::Neg | ast::UnOp::BitNot, operand: x } => literal_values(x),
        K::Block(b) if b.stmts.is_empty() => literal_values(b.tail.as_ref()?),
        K::Binary { op: ast::BinOp::Shl | ast::BinOp::Shr, lhs, .. } => literal_values(lhs),
        K::Binary { lhs, rhs, .. } => {
            let mut values = literal_values(lhs)?;
            values.extend(literal_values(rhs)?);
            Some(values)
        }
        _ => None,
    }
}
