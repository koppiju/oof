//! Structured contexts (`docs/language-reference/src/concurrency.md`, "Context blocks"), checked on the HIR after
//! context lifting: a context that uses locals of the enclosing function by link must be joined (or cancelled)
//! while those locals live. Its promise is therefore consumed directly (`Promise::join(context { .. })`), or stored
//! in a local variable declared in the scope of every such local (or a scope nested in it), and that variable is
//! used only as the argument of `Promise::join` / `Promise::cancel`. Since promises are linear, the variable is
//! consumed before its scope ends, hence before the linked locals are destroyed.
//!
//! A context that copies a link (to shared-mutable storage, the only links it may copy) is structured as well: the
//! link may point to a local of this or a calling function (rule (S5) of the structured-contexts model).

use std::collections::HashMap;

use crate::datastructures::ir::hir::{Body, CaptureMode, ExprId, ExprKind, Intrinsic, LocalId, Stmt};
use crate::datastructures::span::Span;
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

const WHY_STRUCTURED: &str = "a context that uses local variables by link, or copies links, must finish while they \
                              live";
const HINT_STRUCTURED: &str = "consume its promise with `Promise::join` or `Promise::cancel` in their scope, \
                               directly or through a local variable declared there";

/// A violation of the structured-context rule: the location, the message and the related locations.
struct Unstructured {
    span: Span,
    msg: String,
    labels: Vec<(Span, String)>,
}

/// The structured-context rule for the spawns of one body.
pub(super) fn check(tcx: &TyCx, body: &Body) -> Vec<Diag> {
    let module = def_module(tcx.program, body.owner);
    let tree = Tree::new(body);
    let mut out = Vec::new();
    for (i, e) in body.exprs.iter().enumerate() {
        let ExprKind::Spawn { captures, .. } = &e.kind else { continue };
        // a copied link (to shared-mutable storage, the only links a context may copy) may point to a local of
        // this or a calling function, so it ties the context to the scope of the link like a capture by link
        let linked: Vec<Linked> = captures
            .iter()
            .filter_map(|c| match c.mode {
                m if m.by_link() => Some(Linked { local: c.local, copied_link: false }),
                CaptureMode::Copy if tcx.has_link(body.local(c.local).ty) => {
                    Some(Linked { local: c.local, copied_link: true })
                }
                _ => None,
            })
            .collect();
        if linked.is_empty() {
            continue;
        }
        if let Err(u) = tree.consumed_in_scope(body, ExprId(i as u32), &linked) {
            let d = u.labels.into_iter().fold(Diag::error(module, u.span, u.msg), |d, (s, m)| d.local_label(s, m));
            out.push(d.note(WHY_STRUCTURED).hint(HINT_STRUCTURED));
        }
    }
    out
}

/// A local that ties a context to its scope: used by link, or a link the context copies.
#[derive(Clone, Copy)]
struct Linked {
    local: LocalId,
    copied_link: bool,
}

impl Linked {
    /// How the context uses the local, e.g. "`x` by link" or "a copy of the link `l`".
    fn describe(&self, body: &Body) -> String {
        let name = &body.local(self.local).name;
        if self.copied_link { format!("a copy of the link `{name}`") } else { format!("`{name}` by link") }
    }

    /// A label at the declaration of the local saying how the context uses it.
    fn label(&self, body: &Body) -> (Span, String) {
        let decl = body.local(self.local);
        let how = if self.copied_link { "the context copies this link" } else { "the context uses it by link" };
        (decl.span, format!("`{}` is declared here; {how}", decl.name))
    }
}

/// The parent of every expression and the scope (declaring expression) of every local of a body.
struct Tree {
    parent: HashMap<ExprId, ExprId>,
    /// the expression declaring the local (a block, or the expression whose pattern binds it); parameters have none
    scope: HashMap<LocalId, ExprId>,
}

impl Tree {
    fn new(body: &Body) -> Tree {
        let mut t = Tree { parent: HashMap::new(), scope: HashMap::new() };
        let mut stack = vec![body.value];
        while let Some(e) = stack.pop() {
            let kind = &body.expr(e).kind;
            for l in kind.declared_locals() {
                t.scope.insert(l, e);
            }
            let (es, ps) = kind.children();
            let mut pats = ps;
            while let Some(p) = pats.pop() {
                let mut k = body.pat(p).kind.clone();
                if let Some(l) = k.bound_local() {
                    t.scope.insert(l, e);
                }
                k.visit_ids_mut(&mut |q| pats.push(*q));
            }
            for x in es {
                t.parent.insert(x, e);
                stack.push(x);
            }
        }
        t
    }

    /// Whether the expression `inner` lies in `outer` (or is it).
    fn within(&self, mut inner: ExprId, outer: ExprId) -> bool {
        loop {
            if inner == outer {
                return true;
            }
            match self.parent.get(&inner) {
                Some(p) => inner = *p,
                None => return false,
            }
        }
    }

    /// The parent of `e`, skipping conversions (a promise converted to its own type).
    fn consumer(&self, body: &Body, mut e: ExprId) -> Option<ExprId> {
        loop {
            let p = *self.parent.get(&e)?;
            match body.expr(p).kind {
                ExprKind::Coerce { .. } => e = p,
                _ => return Some(p),
            }
        }
    }

    /// Whether `e` is the argument of `Promise::join` or `Promise::cancel`.
    fn joined(&self, body: &Body, e: ExprId) -> bool {
        self.consumer(body, e).is_some_and(|p| {
            matches!(body.expr(p).kind, ExprKind::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. })
        })
    }

    /// Checks that the promise of the spawn `spawn`, whose context uses the locals `linked` by link, is consumed in
    /// their scope (see the module documentation).
    fn consumed_in_scope(&self, body: &Body, spawn: ExprId, linked: &[Linked]) -> Result<(), Unstructured> {
        let span = body.expr(spawn).span;
        let uses: Vec<String> = linked.iter().map(|l| l.describe(body)).collect();
        let uses = uses.join(", ");
        if self.joined(body, spawn) {
            return Ok(());
        }
        let holder = self.consumer(body, spawn).and_then(|p| match &body.expr(p).kind {
            ExprKind::Block(b) => b.stmts.iter().find_map(|s| match s {
                Stmt::Local { local, init: Some(i) } if self.within(spawn, *i) => Some(*local),
                _ => None,
            }),
            ExprKind::Assign { op: None, place, .. } => match body.expr(*place).kind {
                ExprKind::Local(l) => Some(l),
                _ => None,
            },
            _ => None,
        });
        let Some(p) = holder else {
            let msg = format!("the promise of a context that uses {uses} must be stored in a local variable or \
                               joined right away");
            return Err(Unstructured { span, msg, labels: linked.iter().map(|l| l.label(body)).collect() });
        };
        let pname = &body.local(p).name;
        let holder = (body.local(p).span, format!("the promise is stored in `{pname}`, declared here"));
        for l in linked {
            let fits = match (self.scope.get(&p), self.scope.get(&l.local)) {
                (_, None) => true,
                (Some(ps), Some(ls)) => self.within(*ps, *ls),
                (None, Some(_)) => false,
            };
            if !fits {
                let name = &body.local(l.local).name;
                let why = if l.copied_link { "a link its context copies" } else { "which its context uses by link" };
                let msg = format!("the promise `{pname}` may outlive `{name}`, {why}");
                let mut outlived = l.label(body);
                outlived.1 = format!("`{name}` is declared here, in a scope that ends before the one of `{pname}`");
                return Err(Unstructured { span, msg, labels: vec![holder, outlived] });
            }
        }
        for (i, e) in body.exprs.iter().enumerate() {
            if matches!(e.kind, ExprKind::Local(x) if x == p) && !self.joined(body, ExprId(i as u32)) {
                let msg = format!(
                    "the promise `{pname}` of a context that uses {uses} can only be joined or cancelled"
                );
                let started = (span, "the context is started here".to_string());
                return Err(Unstructured { span: e.span, msg, labels: vec![started, holder] });
            }
        }
        Ok(())
    }
}
