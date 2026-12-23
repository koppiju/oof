//! Templates `code { .. $(e) .. }` of generators (D239, `docs/language-reference/src/items/annotations.md#templates`).
//!
//! A template is checked where the library is compiled: its content must be code with the holes in place
//! (`parser::template_syntax`), and each hole a `std.meta::Code`. Its value is `Code::Template(text, holes)`: the
//! content with the holes numbered `$0`, `$1`, .. and the values of the holes, which the expansion splices in.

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
        let Some(variant) = self.template_variant() else {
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
        let text = numbered_text(source, content, &hole_spans);
        let arg = |kind| ast::Arg { name: None, value: ast::Expr { id: origin, kind, span } };
        let elems = holes.iter().map(|h| h.expr.clone()).collect();
        let text = ast::ExprKind::FStr(vec![ast::FStrPart::Text(text.into_bytes())]);
        let args = [arg(text), arg(ast::ExprKind::List(elems))];
        self.call_variant(variant, "Template", vec![], &args, ex, span, origin)
    }

    /// The variant `std.meta::Code::Template`, if the program loads `std.meta`.
    fn template_variant(&self) -> Option<DefId> {
        let meta = self.program.module_named(META)?;
        let Some(Binding::Def(code)) = self.program.module(meta).names.get("Code") else { return None };
        self.program.children(*code).iter().copied().find(|v| self.program.def(*v).name == "Template")
    }
}

/// The content of a template with its holes numbered: `impl Fmt for $0 { .. }`.
fn numbered_text(source: &str, content: Span, holes: &[Span]) -> String {
    let mut text = String::new();
    let mut at = content.lo;
    for (i, h) in holes.iter().enumerate() {
        text.push_str(&source[at..h.lo]);
        text.push_str(&format!("${i}"));
        at = h.hi;
    }
    text.push_str(&source[at..content.hi]);
    text
}
