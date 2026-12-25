//! Constant expressions: evaluation of integer constants (array lengths, repetition counts, enum
//! discriminants) and the rules for the initializers of global variables (`docs/language-reference/src/items/globals.md`).

use std::collections::{BTreeMap, HashSet};

use super::assoc_consts::ConstValue;
use crate::datastructures::const_values::ConstSite;
use super::{Checker, path_str};
use crate::datastructures::cix::CixOp;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;

const NOT_CONST: &str = "expected a constant integer expression";

/// The globals read by the initializer of each global (with the span of the read).
pub(super) type InitDeps = BTreeMap<DefId, Vec<(DefId, Span)>>;

/// What [`Checker::scan_const`] finds in the initializer of a global: the globals it reads (with the span of the
/// read) and whether it is a constant expression. An initializer that is not one runs at run time (D103).
pub(super) struct ConstScan {
    pub(super) reads: Vec<(DefId, Span)>,
    pub(super) constant: bool,
}

impl Default for ConstScan {
    fn default() -> Self {
        ConstScan { reads: Vec::new(), constant: true }
    }
}

/// Truncates `v` to the integer type of `bits` bits (two's complement), as `as` does.
pub(super) fn truncate(v: i128, bits: u32, signed: bool) -> i128 {
    let masked = (v as u128) & (u128::MAX >> (128 - bits));
    if signed && masked >> (bits - 1) == 1 { masked as i128 - (1i128 << bits) } else { masked as i128 }
}

impl<'p> Checker<'p> {
    /// Whether a global variable is mutable (`mut`, `sync` or `@tls`) and thus not a constant.
    fn is_mutable_static(item: &ast::Item, s: &ast::StaticItem) -> bool {
        s.modifier != ast::DeclModifier::None || Self::has_attr(&item.attrs, "tls")
    }

    /// Evaluates a length (of an array type or a repetition) in the current module. Errors are reported
    /// (`negative_msg` for a negative value) and yield `0`. A length is a `usize`: a larger value is an error, not
    /// its low 64 bits.
    pub(super) fn const_len(&mut self, e: &ast::Expr, negative_msg: &str) -> u64 {
        match self.const_int(self.module, e) {
            Ok(n) if n < 0 => {
                self.error_hint(e.span, negative_msg, "use a length of 0 or more");
                0
            }
            Ok(n) => u64::try_from(n).unwrap_or_else(|_| {
                self.error_because(
                    e.span,
                    format!("the length {n} is too large"),
                    format!("a length is a `usize`, which holds 0 to {}", u64::MAX),
                    "use a smaller length",
                );
                0
            }),
            Err(msg) => {
                self.error_because(
                    e.span,
                    msg,
                    "a length is computed at compile time",
                    "write an integer literal or an expression of constants",
                );
                0
            }
        }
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
        !self.program.consts.is_empty() && self.reads_pending(module, e, &mut HashSet::new())
    }

    /// [`Self::const_pending`]; `seen`: the globals visited so far.
    fn reads_pending(&self, module: ModuleId, e: &ast::Expr, seen: &mut HashSet<DefId>) -> bool {
        use ast::ExprKind as K;
        if let Some(site) = self.computed_const(module, e.span) {
            return site == ConstSite::Pending;
        }
        match &e.kind {
            K::Paren(x) | K::Unary { operand: x, .. } | K::Cast { expr: x, .. } => self.reads_pending(module, x, seen),
            K::Block(b) => b.tail.as_ref().is_some_and(|x| self.reads_pending(module, x, seen)),
            K::Binary { lhs, rhs, .. } => self.reads_pending(module, lhs, seen) || self.reads_pending(module, rhs, seen),
            K::Path { path, .. } => match self.program.resolve_path(module, path) {
                Some(Binding::Def(d)) if seen.insert(d) => {
                    self.static_items.get(&d).is_some_and(|(m, _, s)| self.reads_pending(*m, &s.value, seen))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Evaluates an integer constant expression of `module` (array lengths, discriminants). An expression that
    /// compile-time evaluation computes has its value; one without a value yet is no constant (the types that use
    /// one are the error type, see `passes::const_stages`).
    pub(super) fn const_int(&mut self, module: ModuleId, e: &ast::Expr) -> Result<i128, String> {
        use ast::ExprKind as K;
        match self.computed_const(module, e.span) {
            Some(ConstSite::Value(v)) => return Ok(v),
            Some(ConstSite::Pending) => return Err(NOT_CONST.into()),
            None => {}
        }
        let v = match &e.kind {
            K::Lit(ast::Lit::Int { value, .. }) => *value as i128,
            K::Lit(ast::Lit::Char(c)) => *c as i128,
            K::Paren(inner) => self.const_int(module, inner)?,
            K::Block(b) if b.stmts.is_empty() && b.tail.is_some() => {
                self.const_int(module, b.tail.as_ref().unwrap())?
            }
            K::Unary { op: ast::UnOp::Neg, operand } => {
                self.const_int(module, operand)?.checked_neg().ok_or_else(|| UNDEFINED.to_string())?
            }
            K::Unary { op: ast::UnOp::BitNot, operand } => !self.const_int(module, operand)?,
            K::Binary { op, lhs, rhs } => {
                let (a, b) = (self.const_int(module, lhs)?, self.const_int(module, rhs)?);
                const_binary(*op, a, b)?
            }
            K::Cast { expr, ty } => {
                let v = self.const_int(module, expr)?;
                let t = self.lower_ty_in(module, ty);
                match self.types.kind(t) {
                    TyKind::Int(it) => truncate(v, it.bits(), it.is_signed()),
                    _ => return Err(NOT_CONST.into()),
                }
            }
            K::Sizeof(ty) => {
                let t = self.lower_ty_in(module, ty);
                match self.types.fixed_size(t) {
                    Some(s) => s as i128,
                    None => {
                        let t = self.ty_str(t);
                        return Err(format!(
                            "`sizeof({t})` is not a compile-time constant: the size of `{t}` depends on the layout \
                             the code generator chooses (only scalars, raw and function pointers and non-empty \
                             arrays of them have a fixed size)"
                        ));
                    }
                }
            }
            K::Path { path, .. } if let Some(v) = self.assoc_constant_int(module, path) => v?,
            K::Path { path, .. } => match self.program.resolve_path(module, path) {
                Some(Binding::Def(d)) => match self.program.def(d).kind {
                    DefKind::Static => self.const_static(d)?,
                    DefKind::Variant => self.variant_discriminant(d).ok_or_else(|| NOT_CONST.to_string())?,
                    _ => return Err(NOT_CONST.into()),
                },
                _ => return Err(format!("cannot find constant `{}`", path_str(path))),
            },
            _ => return Err(NOT_CONST.into()),
        };
        Ok(v)
    }

    /// The value of the associated constant that `path` names in `module` (`u16::BITS`), if it names one: an error
    /// if it is not an integer that folds.
    fn assoc_constant_int(&mut self, module: ModuleId, path: &ast::Path) -> Option<Result<i128, String>> {
        let saved = self.module;
        self.module = module;
        let found = self.assoc_constant_of_path(path);
        self.module = saved;
        let (f, args) = found?;
        Some(match self.assoc_constant_folded(f, &args) {
            Some(ConstValue::Int(v)) => Ok(v),
            _ => Err(format!("`{}` is not an integer constant known at compile time", path_str(path))),
        })
    }

    /// Lowers a type of `module` while evaluating a constant (keeping `Self` of the current context).
    fn lower_ty_in(&mut self, module: ModuleId, ty: &ast::Type) -> TyId {
        let saved = (self.module, self.self_ty);
        self.module = module;
        let t = self.lower_ty(ty);
        (self.module, self.self_ty) = saved;
        t
    }

    /// The discriminant of an enum variant whose enum signature is already known.
    fn variant_discriminant(&self, variant: DefId) -> Option<i128> {
        let parent = self.program.def(variant).parent.unwrap();
        let sig = self.enums.get(&parent)?;
        sig.variants.iter().find(|v| v.def == variant).map(|v| v.discriminant)
    }

    /// The value of the immutable global `d` (memoized; cycles are reported as errors).
    pub(super) fn const_static(&mut self, d: DefId) -> Result<i128, String> {
        if let Some(v) = self.const_cache.get(&d) {
            return v.ok_or_else(|| NOT_CONST.to_string());
        }
        let Some((module, item, s)) = self.static_items.get(&d).copied() else {
            return Err(NOT_CONST.into());
        };
        if Self::is_mutable_static(item, s) {
            return Err(format!("`{}` is mutable and cannot be used in a constant expression", s.name.name));
        }
        if !self.const_evaluating.insert(d) {
            return Err(format!("cyclic constant `{}`", s.name.name));
        }
        let r = self.const_int(module, &s.value);
        self.const_evaluating.remove(&d);
        self.const_cache.insert(d, r.as_ref().ok().copied());
        r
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
    /// (`docs/language-reference/src/items/globals.md#constant-expressions`).
    pub(super) fn scan_const(&self, e: &ast::Expr, scan: &mut ConstScan) {
        use ast::ExprKind as K;
        // computed at compile time (D238): a constant that reads no global any more
        if matches!(self.computed_const(self.module, e.span), Some(ConstSite::Value(_))) {
            return;
        }
        match &e.kind {
            K::Lit(_) | K::None | K::Sizeof(_) => {}
            K::Some(x) | K::Paren(x) | K::Cast { expr: x, .. } | K::Repeat { elem: x, .. } => self.scan_const(x, scan),
            K::Unary { op, operand } => {
                // a dereference needs an object, which exists only at run time
                scan.constant &= *op != ast::UnOp::Deref;
                self.scan_const(operand, scan)
            }
            K::Binary { lhs, rhs, .. } => {
                self.scan_const(lhs, scan);
                self.scan_const(rhs, scan);
            }
            K::List(xs) => xs.iter().for_each(|x| self.scan_const(x, scan)),
            K::Block(b) if b.stmts.is_empty() => {
                if let Some(t) = &b.tail {
                    self.scan_const(t, scan)
                }
            }
            K::Link { mutable: false, operand } if matches!(operand.kind, K::Path { .. }) => {
                self.scan_const(operand, scan)
            }
            K::Path { path, .. } => {
                if let Some(Binding::Def(d)) = self.program.resolve_path(self.module, path)
                    && self.program.def(d).kind == DefKind::Static
                {
                    // a mutable global may change after the compiler computed the constant
                    let mutable =
                        self.static_items.get(&d).is_some_and(|(_, item, s)| Self::is_mutable_static(item, s));
                    scan.constant &= !mutable;
                    scan.reads.push((d, e.span));
                }
            }
            K::Call { callee, args } => {
                // only field-wise constructors of structs and payload-carrying enum variants
                scan.constant &= match &callee.kind {
                    K::Path { path, .. } => matches!(
                        self.program.resolve_path(self.module, path),
                        Some(Binding::Def(d)) if matches!(self.program.def(d).kind, DefKind::Struct | DefKind::Variant)
                    ),
                    _ => false,
                };
                args.iter().for_each(|a| self.scan_const(&a.value, scan));
            }
            _ => scan.constant = false,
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
    fn is_constant_expr(&self, body: &hir::Body, e: hir::ExprId) -> bool {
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
                    if path.iter().all(|p| !reported.contains(p)) {
                        reported.extend(path.iter().copied());
                        let names: Vec<String> =
                            path.iter().map(|p| format!("`{}`", self.program.def(*p).name)).collect();
                        let (module, _, s) = self.static_items[&start];
                        self.module = module;
                        let mut d = self.err(s.name.span, format!("cyclic initialization of {}", names.join(", ")));
                        for (p, next) in path.iter().zip(path.iter().skip(1).chain([&start])) {
                            let read = deps[p].iter().find(|(n, _)| n == next).map(|(_, s)| *s);
                            let (pm, nn) = (self.static_items[p].0, self.program.def(*next).name.clone());
                            if let Some(at) = read {
                                d = d.label(pm, at, format!("`{nn}` is read here"));
                            }
                        }
                        let d = d
                            .note("each global of the cycle needs the value of the next one before it has its own")
                            .hint("break the cycle: initialize one of the globals without the others");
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

/// The error of a constant expression without a value.
const UNDEFINED: &str = "overflow or division by zero in constant expression";

/// Evaluates a binary operator on integer constants.
pub(super) fn const_binary(op: ast::BinOp, a: i128, b: i128) -> Result<i128, String> {
    use ast::BinOp::*;
    let r = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div => a.checked_div(b),
        Rem => a.checked_rem(b),
        Shl => u32::try_from(b).ok().and_then(|b| shifted_left(a, b)),
        Shr => u32::try_from(b).ok().and_then(|b| a.checked_shr(b)),
        BitAnd => Some(a & b),
        BitOr => Some(a | b),
        BitXor => Some(a ^ b),
        _ => return Err(NOT_CONST.into()),
    };
    r.ok_or_else(|| UNDEFINED.to_string())
}

/// `a << by` as a number (`a * 2^by`), if it fits `i128`: no bit that is shifted out is lost unnoticed.
fn shifted_left(a: i128, by: u32) -> Option<i128> {
    a.checked_shl(by).filter(|shifted| shifted >> by == a)
}
