//! The calls of `@implicit` constructors (D224, book: `types/conversions.md`, "Implicit constructors"): a converted
//! value gets inlay hints that spell out the call around it (`Set[u8](` before `[1, 2]`, `)` after it) and a hover
//! section naming the constructor, so the hidden call is visible in the editor. They are read from the typed
//! bodies, where the type checker marks each such call with a [`Coercion::ImplicitInit`] node.

use lsp_types::{InlayHint, InlayHintKind, InlayHintLabel, InlayHintTooltip, Range};

use crate::datastructures::ir::hir::{Body, Coercion, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;

use super::FileView;

/// An implicit constructor call in this file.
struct ImplicitCall {
    /// the converted value
    span: Span,
    /// the constructed type
    ty: TyId,
    /// the constructor
    init: DefId,
}

impl FileView<'_> {
    /// The inlay hints of the implicit constructor calls of this file that lie in `range`: the type and `(` before
    /// the converted value, `)` after it.
    pub(super) fn implicit_call_hints(&self, range: Range) -> Vec<InlayHint> {
        let mut hints = Vec::new();
        for call in self.implicit_calls() {
            let Some(at) = self.range(call.span) else { continue };
            if at.end < range.start || range.end < at.start {
                continue;
            }
            let tooltip = self.implicit_call_text(&call);
            let hint = |position, label: String| InlayHint {
                position,
                label: InlayHintLabel::String(label),
                kind: None::<InlayHintKind>,
                text_edits: None,
                tooltip: Some(InlayHintTooltip::String(tooltip.clone())),
                padding_left: None,
                padding_right: None,
                data: None,
            };
            hints.push(hint(at.start, format!("{}(", self.ty_text(call.ty))));
            hints.push(hint(at.end, ")".into()));
        }
        hints
    }

    /// The hover section of the innermost implicit constructor call whose converted value contains `offset`, with
    /// the span of the value.
    pub(super) fn implicit_call_at(&self, offset: usize) -> Option<(String, Span)> {
        let calls = self.implicit_calls().into_iter().filter(|c| c.span.lo <= offset && offset <= c.span.hi);
        let call = calls.min_by_key(|c| c.span.hi - c.span.lo)?;
        Some((self.implicit_call_text(&call), call.span))
    }

    /// What the implicit call does: the constructor called and the explicit form.
    fn implicit_call_text(&self, call: &ImplicitCall) -> String {
        let ty = self.ty_text(call.ty);
        let params = self.analysis.typed.as_ref().and_then(|t| t.fns.get(&call.init)).map(|sig| {
            let params: Vec<String> = sig.params.iter().map(|p| format!("{} {}", self.ty_text(p.ty), p.name)).collect();
            params.join(", ")
        });
        format!(
            "**implicit conversion**: calls `{ty}({})` (`@implicit init`); the explicit form is `{ty}(..)`",
            params.unwrap_or_default()
        )
    }

    /// The implicit constructor calls in the bodies of this file, in source order.
    fn implicit_calls(&self) -> Vec<ImplicitCall> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let program = &self.analysis.program;
        let statics = typed.statics.iter().map(|(d, (_, b))| (d, b));
        let bodies = typed.bodies.iter().chain(typed.generic.bodies.iter()).chain(statics);
        let mut calls: Vec<ImplicitCall> = bodies
            .filter(|(owner, _)| program.def(**owner).module == self.module)
            .flat_map(|(_, body)| calls_in(body))
            .collect();
        calls.sort_by_key(|c| (c.span.lo, c.span.hi));
        calls.dedup_by_key(|c| (c.span.lo, c.span.hi));
        calls
    }
}

/// The implicit constructor calls in `body`.
fn calls_in(body: &Body) -> impl Iterator<Item = ImplicitCall> + '_ {
    body.exprs.iter().filter_map(|e| {
        let ExprKind::Coerce { kind: Coercion::ImplicitInit, expr } = e.kind else { return None };
        let ExprKind::Call { callee, .. } = body.expr(expr).kind else { return None };
        Some(ImplicitCall { span: e.span, ty: e.ty, init: callee })
    })
}
