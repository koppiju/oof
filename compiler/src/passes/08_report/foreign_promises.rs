//! The promises of foreign functions that an `unsafe` context relies on, for its entry in the report. The compiler
//! takes `@noescape` on trust (book: `items/extern.md`): it assumes that C keeps none of the pointers the function is
//! given, and passes none on as a number. Nothing would detect a false promise, so the report names it where the program depends on it.

use crate::datastructures::ir::hir::{self, Expr, ExprId, ExprKind, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::items::{def_module, item_path};

/// The longest argument that is quoted.
const MAX_ARGUMENT: usize = 40;

/// What the calls of `@noescape` functions in the code `context` of the function `def` assume, one sentence for each
/// function that is given a pointer.
pub(super) fn assumed_in(
    program: &Program,
    typed: &Typed,
    (def, body): (DefId, &hir::Body),
    context: Span,
) -> Vec<String> {
    let source = program.modules.get(def_module(program, def).0 as usize).map_or("", |m| m.source.as_str());
    let mut out = Vec::new();
    for e in body.exprs.iter().filter(|e| context.lo <= e.span.lo && e.span.hi <= context.hi) {
        let ExprKind::Call { callee, args, .. } = &e.kind else { continue };
        if !typed.fns.get(callee).is_some_and(|f| f.noescape) {
            continue;
        }
        let pointers: Vec<String> =
            args.iter().filter_map(|a| pointer(typed, body, *a)).map(|a| quoted(source, a.span)).collect();
        if !pointers.is_empty() {
            let function = item_path(program, *callee);
            let sentence = format!(
                "`{function}` is declared `@noescape`: C is assumed not to keep {}, nor to pass it on as a number.",
                pointers.join(", ")
            );
            if !out.contains(&sentence) {
                out.push(sentence);
            }
        }
    }
    out
}

/// The expression that the pointer passed as `argument` was converted from; `None` if the argument is no pointer, or
/// null.
fn pointer<'b>(typed: &Typed, body: &'b hir::Body, argument: ExprId) -> Option<&'b Expr> {
    let is_pointer = |e: &Expr| matches!(typed.types.kind(e.ty), TyKind::Raw { .. });
    let mut e = body.expr(argument);
    let mut found = is_pointer(e);
    while let ExprKind::Cast(inner) | ExprKind::Coerce { expr: inner, .. } = &e.kind {
        e = body.expr(*inner);
        found |= is_pointer(e);
    }
    (found && !matches!(e.kind, ExprKind::Lit(Lit::Int(0)))).then_some(e)
}

/// The code at `span` for a sentence.
fn quoted(source: &str, span: Span) -> String {
    match source.get(span.lo..span.hi).map(str::trim) {
        Some(code) if !code.contains('\n') && code.chars().count() <= MAX_ARGUMENT => format!("`{code}`"),
        _ => "the pointer it is given".into(),
    }
}
