//! Templates `code { .. $(e) .. }` of generators (D239, `docs/language-reference/src/items/annotations.md#templates`).
//!
//! A template is checked where the library is compiled: its content must be code with the holes in place
//! (`parser::template_syntax`), and each hole a `std.meta::Code`. Its value is the call
//! `std.meta::splice(parts, holes)`: the text of the content between the holes, and the holes' codes in between.

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::parser::template_syntax;
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;

/// The module declaring `Code`.
const META: &str = "std.meta";

impl<'p> Checker<'p> {
    /// The template with the content `content` and the holes `holes`.
    pub(super) fn check_template(
        &mut self,
        content: Span,
        holes: &[ast::TemplateHole],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let Some(splice) = self.meta_splice() else {
            let d = self
                .err(span, "a template needs `std.meta`")
                .note("the value of `code { .. }` is a `std.meta::Code`, the code a generator returns")
                .hint("import it: `use std.meta::Code`");
            self.emit(d);
            for h in holes {
                self.check_expr(&h.expr, Expect::None);
            }
            return self.error_expr(span, origin);
        };
        let program = self.program;
        let source = &program.module(self.module).source;
        let hole_spans: Vec<Span> = holes.iter().map(|h| h.span).collect();
        if let Err(errors) = template_syntax(source, content, &hole_spans)
            && let Some(first) = errors.into_iter().next()
        {
            let d = first.labels.into_iter().fold(self.err(first.span, first.msg), |d, (s, m)| d.local_label(s, m));
            let d = first.notes.into_iter().fold(d, |d, n| d.note(n));
            let d = d.local_label(Span::new(span.lo, content.lo), "in this template").note(
                "a template holds items, members of an impl or statements; a hole on a line of its own stands for \
                 any number of them, any other hole for a name, a type or an expression",
            );
            self.emit(d);
        }
        let expr = |kind| ast::Expr { id: origin, kind, span };
        let parts = text_parts(source, content, &hole_spans);
        let parts = parts.into_iter().map(|p| expr(ast::ExprKind::Lit(ast::Lit::Str(p.into_bytes())))).collect();
        let holes = holes.iter().map(|h| h.expr.clone()).collect();
        let args = [ast::ExprKind::List(parts), ast::ExprKind::List(holes)].map(|kind| ast::Arg { name: None, value: expr(kind) });
        self.call_fns("splice", &[splice], &[], &args, ex, span, origin)
    }

    /// The function `std.meta::splice`, if the program loads `std.meta`.
    fn meta_splice(&self) -> Option<DefId> {
        let meta = self.program.module_named(META)?;
        match self.program.module(meta).names.get("splice") {
            Some(Binding::Fns(fs)) => fs.first().copied(),
            Some(Binding::Def(d)) => Some(*d),
            _ => None,
        }
    }
}

/// The text of a template's content between its holes: one part more than holes (`impl Fmt for `, ` { .. }`).
fn text_parts(source: &str, content: Span, holes: &[Span]) -> Vec<String> {
    let mut parts = Vec::new();
    let mut at = content.lo;
    for h in holes {
        parts.push(source[at..h.lo].to_string());
        at = h.hi;
    }
    parts.push(source[at..content.hi].to_string());
    parts
}
