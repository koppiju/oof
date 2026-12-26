//! The calls of `@implicit` constructors (D224, book: `types/conversions.md`, "Implicit constructors"): hovering a
//! converted value, or the name and `=` of the declaration it initializes, shows which constructor converts it and
//! links to the constructor, so the hidden call is visible in the editor. If the client enables
//! `oof.inlayHints.implicitConversions`, inlay hints also spell out the call around the value (`Set[u8](` before
//! `[1, 2]`, `)` after it); they are off by default, as they clutter a converted multi-line `for`. The calls are read
//! from the typed bodies, where the type checker marks each one with a [`Coercion::ImplicitInit`] node.

use std::collections::HashMap;

use lsp_types::{InlayHint, InlayHintKind, InlayHintLabel, InlayHintTooltip, Range};

use crate::datastructures::ir::hir::{Body, Coercion, ExprId, ExprKind, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

use super::FileView;

/// An implicit constructor call in this file.
struct ImplicitCall {
    /// the converted value
    span: Span,
    /// the name and `=` of the variable declaration that the value initializes, if it does (up to the value)
    declaration: Option<Span>,
    /// the constructed type
    ty: TyId,
    /// the constructor
    init: DefId,
}

impl ImplicitCall {
    /// Whether hovering `offset` shows the call: it lies in the converted value or before it in its declaration.
    fn covers(&self, offset: usize) -> bool {
        let within = |s: Span| s.lo <= offset && offset <= s.hi;
        within(self.span) || self.declaration.is_some_and(within)
    }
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

    /// The hover section of the innermost implicit constructor call shown at `offset` (in the converted value or the
    /// declaration it initializes), with the span of the value.
    pub(super) fn implicit_call_at(&self, offset: usize) -> Option<(String, Span)> {
        let calls = self.implicit_calls().into_iter().filter(|c| c.covers(offset));
        let call = calls.min_by_key(|c| c.span.hi - c.span.lo)?;
        Some((self.implicit_call_text(&call), call.span))
    }

    /// What the implicit call does: "converted to `Map[usize, [char]]` by `@implicit init([(K, V)])` of `Map`",
    /// the constructor linked to its declaration.
    fn implicit_call_text(&self, call: &ImplicitCall) -> String {
        let Some(typed) = self.analysis.typed.as_ref() else { return String::new() };
        let program = &self.analysis.program;
        let sig = typed.fns.get(&call.init).or_else(|| typed.generic.fns.get(&call.init));
        let params = sig.map(|sig| {
            let params: Vec<String> = sig.params.iter().map(|p| self.ty_text(p.ty)).collect();
            params.join(", ")
        });
        let init = format!("`@implicit init({})`", params.unwrap_or_default());
        let decl = program.def(call.init);
        let init = match self.files.location(decl.module, decl.span) {
            Some(l) => format!("[{init}]({}#L{},{})", l.uri, l.range.start.line + 1, l.range.start.character + 1),
            None => init,
        };
        let owner = match typed.types.kind(call.ty) {
            TyKind::Struct { def, .. } => format!(" of `{}`", program.def(*def).name),
            _ => String::new(),
        };
        format!("**implicit conversion**: converted to `{}` by {init}{owner}", self.ty_text(call.ty))
    }

    /// The implicit constructor calls in the bodies of this file, in source order.
    fn implicit_calls(&self) -> Vec<ImplicitCall> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let program = &self.analysis.program;
        let statics = typed.statics.iter().map(|(d, (_, b))| (d, b));
        let bodies = typed.bodies.iter().chain(&typed.generic.bodies).chain(&typed.defaults.bodies).chain(statics);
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
fn calls_in(body: &Body) -> Vec<ImplicitCall> {
    let declarations = initialized_declarations(body);
    let calls = body.written_exprs().filter_map(|(id, e)| {
        let ExprKind::Coerce { kind: Coercion::ImplicitInit, expr } = e.kind else { return None };
        let ExprKind::Call { callee, .. } = body.expr(expr).kind else { return None };
        let declaration = declarations.get(&id).copied();
        Some(ImplicitCall { span: e.span, declaration, ty: e.ty, init: callee })
    });
    calls.collect()
}

/// The initializers of the variable declarations in `body`, each with the span from the variable's name up to the
/// initializer (the name, the `=` and the space between).
fn initialized_declarations(body: &Body) -> HashMap<ExprId, Span> {
    let stmts = body.exprs.iter().flat_map(|e| match &e.kind {
        ExprKind::Block(b) => b.stmts.as_slice(),
        _ => &[],
    });
    stmts
        .filter_map(|s| {
            let Stmt::Local { local, init: Some(init) } = s else { return None };
            let name = body.locals[local.0 as usize].span;
            let value = body.expr(*init).span;
            (name.lo <= value.lo).then(|| (*init, Span::new(name.lo, value.lo)))
        })
        .collect()
}
