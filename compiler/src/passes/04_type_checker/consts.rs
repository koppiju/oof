//! Constant expressions: evaluation of integer constants (array lengths, repetition counts, enum
//! discriminants) and the rules for the initializers of global variables (`docs/language-reference/src/items/globals.md`).

use std::collections::{BTreeMap, HashSet};

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

const NOT_CONST: &str = "expected a constant integer expression";

/// The globals read by the initializer of each global (with the span of the read).
pub(super) type InitDeps = BTreeMap<DefId, Vec<(DefId, Span)>>;

/// What [`Checker::scan_const`] finds in the initializer of a global: the globals it reads (with the span of the
/// read) and why it is not a constant expression (empty if it is one).
#[derive(Default)]
pub(super) struct ConstScan {
    pub(super) reads: Vec<(DefId, Span)>,
    pub(super) problems: Vec<Diag>,
}

impl ConstScan {
    /// Records the non-constant form at `span` (`msg`), with the reason and a fix.
    fn problem(&mut self, cx: &Checker, span: Span, msg: &str, why: &str, hint: &str) {
        self.problems.push(cx.err(span, msg).note(why).hint(hint));
    }
}

/// Truncates `v` to the integer type of `bits` bits (two's complement), as `as` does.
fn truncate(v: i128, bits: u32, signed: bool) -> i128 {
    let masked = (v as u128) & (u128::MAX >> (128 - bits));
    if signed && masked >> (bits - 1) == 1 { masked as i128 - (1i128 << bits) } else { masked as i128 }
}

impl<'p> Checker<'p> {
    /// Whether a global variable is mutable (`mut`, `smu` or `@tls`) and thus not a constant.
    fn is_mutable_static(item: &ast::Item, s: &ast::StaticItem) -> bool {
        s.modifier != ast::DeclModifier::None || Self::has_attr(&item.attrs, "tls")
    }

    /// Evaluates a length (of an array type or a repetition) in the current module. Errors are reported
    /// (`negative_msg` for a negative value) and yield `0`.
    pub(super) fn const_len(&mut self, e: &ast::Expr, negative_msg: &str) -> u64 {
        match self.const_int(self.module, e) {
            Ok(n) if n >= 0 => n as u64,
            Ok(_) => {
                self.error_hint(e.span, negative_msg, "use a length of 0 or more");
                0
            }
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

    /// Evaluates an integer constant expression of `module` (array lengths, discriminants).
    pub(super) fn const_int(&mut self, module: ModuleId, e: &ast::Expr) -> Result<i128, String> {
        use ast::ExprKind as K;
        let v = match &e.kind {
            K::Lit(ast::Lit::Int { value, .. }) => *value as i128,
            K::Lit(ast::Lit::Char(c)) => *c as i128,
            K::Paren(inner) => self.const_int(module, inner)?,
            K::Block(b) if b.stmts.is_empty() && b.tail.is_some() => {
                self.const_int(module, b.tail.as_ref().unwrap())?
            }
            K::Unary { op: ast::UnOp::Neg, operand } => -self.const_int(module, operand)?,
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
                match self.primitive_size(t) {
                    Some(s) => s as i128,
                    None => return Err("`sizeof` of this type is not supported in constant expressions yet".into()),
                }
            }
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
    fn const_static(&mut self, d: DefId) -> Result<i128, String> {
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
        let globals: Vec<DefId> = self.static_items.keys().copied().collect();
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

    /// Collects the non-constant forms in the initializer of a global variable and the globals it reads.
    pub(super) fn scan_const(&mut self, e: &ast::Expr, scan: &mut ConstScan) {
        use ast::ExprKind as K;
        match &e.kind {
            K::Lit(_) | K::None | K::Sizeof(_) => {}
            K::Some(x) | K::Paren(x) => self.scan_const(x, scan),
            K::Unary { op, operand } => {
                if *op == ast::UnOp::Deref {
                    scan.problem(
                        self,
                        e.span,
                        "dereferencing is not allowed in a constant expression",
                        "a constant is computed before the program runs, when no object exists",
                        "compute the value in a function at run time",
                    );
                }
                self.scan_const(operand, scan)
            }
            K::Binary { lhs, rhs, .. } => {
                self.scan_const(lhs, scan);
                self.scan_const(rhs, scan);
            }
            K::Cast { expr, .. } => self.scan_const(expr, scan),
            K::List(xs) => xs.iter().for_each(|x| self.scan_const(x, scan)),
            K::Repeat { elem, .. } => self.scan_const(elem, scan),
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
                    if let Some((_, item, s)) = self.static_items.get(&d)
                        && Self::is_mutable_static(item, s)
                    {
                        let label = self.def_label(d, "the global variable is declared mutable here");
                        let diag = self
                            .err(e.span, "a mutable global variable cannot be read in a constant expression")
                            .with_label(label)
                            .note("a constant is computed before the program runs; a mutable global may change later")
                            .hint(
                                "read an immutable global, or declare this global `smu` to initialize it at run time",
                            );
                        scan.problems.push(diag);
                    }
                    scan.reads.push((d, e.span));
                }
            }
            K::Call { callee, args } => {
                // only field-wise constructors of structs and payload-carrying enum variants
                let is_ctor = match &callee.kind {
                    K::Path { path, .. } => matches!(
                        self.program.resolve_path(self.module, path),
                        Some(Binding::Def(d)) if matches!(self.program.def(d).kind, DefKind::Struct | DefKind::Variant)
                    ),
                    _ => false,
                };
                if !is_ctor {
                    scan.problem(
                        self,
                        e.span,
                        "function calls are not constant expressions",
                        "the initializers of globals are computed at compile time; only constructors may be called",
                        "declare the global `smu` to compute its value before `main` runs, or compute it in `main`",
                    );
                }
                args.iter().for_each(|a| self.scan_const(&a.value, scan));
            }
            _ => scan.problem(
                self,
                e.span,
                "the initializer of a global variable must be a constant expression",
                "globals are initialized before the program runs",
                "use literals, other immutable globals, operators and constructors, or declare the global `smu` to \
                 initialize it at run time",
            ),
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

/// Evaluates a binary operator on integer constants.
fn const_binary(op: ast::BinOp, a: i128, b: i128) -> Result<i128, String> {
    use ast::BinOp::*;
    let r = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div => a.checked_div(b),
        Rem => a.checked_rem(b),
        Shl => u32::try_from(b).ok().and_then(|b| a.checked_shl(b)),
        Shr => u32::try_from(b).ok().and_then(|b| a.checked_shr(b)),
        BitAnd => Some(a & b),
        BitOr => Some(a | b),
        BitXor => Some(a ^ b),
        _ => return Err(NOT_CONST.into()),
    };
    r.ok_or_else(|| "overflow or division by zero in constant expression".to_string())
}
