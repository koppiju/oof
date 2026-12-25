//! `@intrinsic("name")` declarations and their calls (`docs/language-reference/src/stdlib/cix.md`).
//!
//! A function declared `@intrinsic("name")` has no body: the compiler implements it ([`crate::datastructures::cix`]).
//! The declaration rules:
//!
//! - only modules under the `cix` root may declare intrinsics (they are the compiler's vocabulary, not a way to call
//!   arbitrary LLVM intrinsics),
//! - the name must be in the table, and the declaration must have the table's number of parameters,
//! - every type parameter must be bounded by a numeric marker, so that each call has one concrete machine type.
//!
//! At a call, the arguments of the ordering parameters of atomic intrinsics must be constants
//! (`Ordering::SeqCst`), allowed for the operation. An intrinsic cannot be used as a function value.

use super::Checker;
use crate::datastructures::cix::{CIX, CixOp, CixSpec, cix_intrinsic, constant_ordering};
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::types::def::DefId;
use crate::utils::suggest::closest;

/// The attribute that declares an intrinsic.
const INTRINSIC: &str = "intrinsic";

/// The path root of the modules that may declare intrinsics.
const CIX_ROOT: &str = "cix";

impl Checker<'_> {
    /// Checks the declaration of the function `def` if it is declared `@intrinsic(..)` and records its operation;
    /// returns whether it is one (it then needs no body).
    pub(super) fn check_intrinsic_decl(&mut self, def: DefId, item: &ast::Item, f: &ast::FnItem) -> bool {
        let Some(attr) = item.attrs.iter().find(|a| a.name.name == INTRINSIC) else { return false };
        let module = self.program.module(self.module).name.clone();
        if module.split('.').next() != Some(CIX_ROOT) {
            let d = self
                .err(attr.span, "`@intrinsic` is only allowed in modules of `cix`")
                .local_label(f.sig.name.span, format!("`{}` is declared in `{module}`", f.sig.name.name))
                .note("intrinsics are the operations the compiler implements itself; `cix` declares all of them")
                .hint("call the intrinsic from its `cix` module (`use cix.bits`), or give the function a body")
                .fix(self.removal("remove `@intrinsic`", attr.span));
            self.emit(d);
            return true;
        }
        let Some(spec) = self.intrinsic_spec(attr) else { return true };
        if let Some(body) = &f.body {
            let d = self
                .err(body.span, format!("the intrinsic `{}` cannot have a body", f.sig.name.name))
                .local_label(attr.span, format!("`{}` is implemented by the compiler", spec.name))
                .hint("remove the body");
            self.emit(d);
        }
        if f.sig.params.len() != spec.arity {
            let d = self
                .err(
                    f.sig.span,
                    format!(
                        "`{}` takes {}, but `{}` declares {}",
                        spec.name,
                        parameters(spec.arity),
                        f.sig.name.name,
                        f.sig.params.len()
                    ),
                )
                .local_label(attr.span, format!("`{}`: {}", spec.name, spec.doc))
                .hint(format!("declare {}", parameters(spec.arity)));
            self.emit(d);
        }
        self.check_intrinsic_generics(f);
        self.cix.insert(def, spec.op);
        true
    }

    /// The table entry named by the argument of `@intrinsic(..)`, or `None` after reporting a malformed argument.
    fn intrinsic_spec(&mut self, attr: &ast::Attribute) -> Option<&'static CixSpec> {
        let name = match attr.args.as_slice() {
            [ast::Expr { kind: ast::ExprKind::Lit(ast::Lit::Str(bytes)), .. }] => {
                String::from_utf8_lossy(bytes).into_owned()
            }
            _ => {
                let d = self
                    .err(attr.span, "`@intrinsic` takes the name of the intrinsic as a string")
                    .hint("write e.g. `@intrinsic(\"llvm.ctpop\")`");
                self.emit(d);
                return None;
            }
        };
        if let Some(spec) = cix_intrinsic(&name) {
            return Some(spec);
        }
        let mut d = self
            .err(attr.args[0].span, format!("unknown intrinsic `{name}`"))
            .note("`@intrinsic` names an operation the compiler implements; the standard library reference \
                   lists them under `cix`");
        d = match closest(&name, CIX.iter().map(|s| s.name)) {
            Some(near) => d.hint(format!("did you mean `{near}`?")),
            None => d.hint("name an intrinsic of the compiler's table"),
        };
        self.emit(d);
        None
    }

    /// Every type parameter of an intrinsic must be bounded by a numeric marker.
    fn check_intrinsic_generics(&mut self, f: &ast::FnItem) {
        for p in &f.sig.generics {
            let index = self.generics.params.iter().position(|g| g.name == p.name.name);
            let bounded = index.is_some_and(|i| self.lang.num.strongest(&self.generics.params[i].bounds).is_some());
            if !bounded {
                let d = self
                    .err(
                        p.name.span,
                        format!("the type parameter `{}` of an intrinsic needs a numeric bound", p.name.name),
                    )
                    .note(
                        "an intrinsic is lowered to one machine operation per number type, which only the bounds \
                           `num`, `int`, `signed`, `unsigned` and `float` guarantee",
                    )
                    .hint(format!("bound it, e.g. `{}: int`", p.name.name));
                self.emit(d);
            }
        }
    }

    /// Checks the uses of intrinsics in `body`: constant, allowed orderings, and no intrinsic as a function value.
    pub(super) fn check_intrinsic_uses(&mut self, body: &hir::Body) {
        for e in &body.exprs {
            match &e.kind {
                hir::ExprKind::Call { callee, args, .. } => {
                    if let Some(op) = self.cix.get(callee).copied() {
                        self.check_orderings(body, op, args);
                    }
                }
                hir::ExprKind::FnRef { def, .. } if self.cix.contains_key(def) => {
                    let name = self.program.def(*def).name.clone();
                    let label = self.def_label(*def, format!("`{name}` is declared `@intrinsic` here"));
                    let d = self
                        .err(e.span, format!("the intrinsic `{name}` cannot be used as a function value"))
                        .with_label(label)
                        .note("an intrinsic has no machine code of its own: each call becomes the operation itself")
                        .hint(format!("wrap it in a function or a lambda: `(x) => {name}(x)`"));
                    self.emit(d);
                }
                _ => {}
            }
        }
    }

    /// The ordering arguments of a call of the atomic intrinsic `op` must be constants allowed for it.
    fn check_orderings(&mut self, body: &hir::Body, op: CixOp, args: &[hir::ExprId]) {
        let mut success = None;
        for &param in op.spec().orderings {
            let Some(&arg) = args.get(param) else { continue };
            let Some(ordering) = constant_ordering(&self.program.defs, &body.expr(arg).kind) else {
                let d = self
                    .err(body.expr(arg).span, "the memory ordering of an atomic operation must be a constant")
                    .note(
                        "the processor instructions differ per ordering, so it must be known when compiling; \
                           choosing at run time would hide a branch in every atomic access",
                    )
                    .hint("write the ordering itself, e.g. `Ordering::SeqCst`");
                self.emit(d);
                continue;
            };
            if let Some(why) = op.ordering_error(param, ordering, success) {
                let d = self
                    .err(body.expr(arg).span, why)
                    .hint("use `SeqCst` if unsure, or see `cix.atomic` for the orderings each operation allows");
                self.emit(d);
            }
            success.get_or_insert(ordering);
        }
    }
}

/// "1 parameter", "2 parameters".
fn parameters(n: usize) -> String {
    format!("{n} parameter{}", if n == 1 { "" } else { "s" })
}
