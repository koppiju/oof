//! Structured contexts (`docs/language-reference/src/concurrency.md`, "Context blocks"), checked on the HIR after
//! context lifting: a context that uses locals of the enclosing function by link must be joined (or cancelled)
//! while those locals live. Its promise is therefore consumed in their scope by a *visible join* (D149):
//!
//! - `Promise::join` / `Promise::cancel`, or
//! - a call that passes it to a parameter its callee joins ([`joined_params`]),
//!
//! directly (`Promise::join(context { .. })`) or through a local variable declared in the scope of every such local
//! (or a scope nested in it) that is used only in these ways. Since promises are linear, the variable is consumed
//! before its scope ends, hence before the linked locals are destroyed.
//!
//! A context that copies a link (to shared-mutable storage, the only links it may copy) is structured as well: the
//! link may point to a local of this or a calling function (rule (S5) of the structured-contexts model).

use std::collections::HashMap;

use crate::datastructures::ir::hir::{Body, CaptureMode, ExprId, ExprKind, Intrinsic, LocalId, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::{JoinedParams, Typed};
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

const WHY_STRUCTURED: &str = "a context that uses local variables by link, or copies links, must finish while they \
                              live";
const HINT_STRUCTURED: &str = "consume its promise with `Promise::join` or `Promise::cancel` in their scope, \
                               directly, through a local variable declared there, or by passing it to a function \
                               that joins it";

/// A parameter of a function: the function and the position.
type Param = (DefId, usize);

/// The promise parameters every function joins ([`JoinedParams`]): the greatest fixpoint over the call graph.
/// A parameter that is joined on some paths and passed on to the function itself on the others is joined: when
/// such a call returns, the promise has been joined (by induction on the depth of the calls).
pub(super) fn joined_params(typed: &Typed) -> JoinedParams {
    let mut defs: Vec<DefId> = typed.bodies.keys().copied().collect();
    defs.sort();
    let mut out: JoinedParams = HashMap::new();
    // per promise parameter whose uses are all joins or calls: the parameters of the calls it is passed to
    let mut passed: Vec<(Param, Vec<Param>)> = Vec::new();
    for def in defs {
        let body = &typed.bodies[&def];
        out.insert(def, vec![false; body.params.len()]);
        let tree = Tree::new(body);
        for (i, p) in body.params.iter().enumerate() {
            if !matches!(typed.types.kind(body.local(*p).ty), TyKind::Promise(_)) {
                continue;
            }
            // a promise moved into a context is joined (if at all) by that context, which may outlive the call
            let captured = body.exprs.iter().any(|x| {
                matches!(&x.kind, ExprKind::Spawn { captures, .. } if captures.iter().any(|c| c.local == *p))
            });
            if !captured && let Some(calls) = tree.joining_uses(body, *p) {
                out.get_mut(&def).expect("just inserted")[i] = true;
                passed.push(((def, i), calls));
            }
        }
    }
    loop {
        let mut changed = false;
        for ((f, i), calls) in &passed {
            let joins = |(g, j): &Param| out.get(g).and_then(|v| v.get(*j)).copied().unwrap_or(false);
            if out[f][*i] && !calls.iter().all(joins) {
                out.get_mut(f).expect("summary of a function with a body")[*i] = false;
                changed = true;
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The expressions of a body that use the local `l`.
fn uses_of(body: &Body, l: LocalId) -> impl Iterator<Item = ExprId> + '_ {
    let uses = body.exprs.iter().enumerate();
    uses.filter(move |(_, e)| matches!(e.kind, ExprKind::Local(x) if x == l)).map(|(i, _)| ExprId(i as u32))
}

/// A violation of the structured-context rule: the location, the message and the related locations.
struct Unstructured {
    span: Span,
    msg: String,
    labels: Vec<(ModuleId, Span, String)>,
}

/// The structured-context rule for the spawns of one body (`joined`: the promise parameters functions join).
pub(super) fn check(tcx: &TyCx, body: &Body, joined: &JoinedParams) -> Vec<Diag> {
    let module = def_module(tcx.program, body.owner);
    let rule = Rule { tcx, body, module, tree: Tree::new(body), joined };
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
        if let Err(u) = rule.consumed_in_scope(ExprId(i as u32), &linked) {
            let d = u.labels.into_iter().fold(Diag::error(module, u.span, u.msg), |d, (m, s, l)| d.label(m, s, l));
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

    /// The callee and the position of `e` among the arguments of its consumer, if that is a call.
    fn argument(&self, body: &Body, e: ExprId) -> Option<Param> {
        match &body.expr(self.consumer(body, e)?).kind {
            ExprKind::Call { callee, args, .. } => Some((*callee, args.iter().position(|a| self.within(e, *a))?)),
            _ => None,
        }
    }

    /// Whether `e` is the argument of `Promise::join` or `Promise::cancel`.
    fn joined(&self, body: &Body, e: ExprId) -> bool {
        self.consumer(body, e).is_some_and(|p| {
            matches!(body.expr(p).kind, ExprKind::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. })
        })
    }

    /// If every use of the local `p` is a join, a cancel or the argument of a call: the parameters of those calls.
    fn joining_uses(&self, body: &Body, p: LocalId) -> Option<Vec<Param>> {
        let mut calls = Vec::new();
        for e in uses_of(body, p) {
            if !self.joined(body, e) {
                calls.push(self.argument(body, e)?);
            }
        }
        Some(calls)
    }
}

/// What consumes the value of a promise expression.
enum Consumer {
    /// a join, a cancel, or a call that joins it
    Joined,
    /// it is stored in a local variable
    Stored(LocalId),
    /// it is passed to parameter `param` of `callee`, which does not join it
    NotJoinedBy { callee: DefId, param: usize },
    Other,
}

/// The structured-context rule applied to one body.
struct Rule<'a> {
    tcx: &'a TyCx<'a>,
    body: &'a Body,
    module: ModuleId,
    tree: Tree,
    joined: &'a JoinedParams,
}

impl Rule<'_> {
    /// What consumes the value of the promise expression `e`.
    fn consumer(&self, e: ExprId) -> Consumer {
        let (body, tree) = (self.body, &self.tree);
        if tree.joined(body, e) {
            return Consumer::Joined;
        }
        if let Some((callee, param)) = tree.argument(body, e) {
            let joins = self.joined.get(&callee).and_then(|v| v.get(param)).copied().unwrap_or(false);
            return if joins { Consumer::Joined } else { Consumer::NotJoinedBy { callee, param } };
        }
        let Some(c) = tree.consumer(body, e) else { return Consumer::Other };
        match &body.expr(c).kind {
            ExprKind::Block(b) => b
                .stmts
                .iter()
                .find_map(|s| match s {
                    Stmt::Local { local, init: Some(i) } if tree.within(e, *i) => Some(Consumer::Stored(*local)),
                    _ => None,
                })
                .unwrap_or(Consumer::Other),
            ExprKind::Assign { op: None, place, .. } => match body.expr(*place).kind {
                ExprKind::Local(l) => Consumer::Stored(l),
                _ => Consumer::Other,
            },
            _ => Consumer::Other,
        }
    }

    /// A label at the parameter `param` of `callee` saying that it does not join the promise.
    fn not_joined_label(&self, callee: DefId, param: usize) -> Option<(ModuleId, Span, String)> {
        let body = self.tcx.typed.bodies.get(&callee)?;
        let decl = body.local(*body.params.get(param)?);
        let name = &self.tcx.program.def(callee).name;
        let msg = format!("`{name}` does not only join or cancel `{}`", decl.name);
        Some((def_module(self.tcx.program, callee), decl.span, msg))
    }

    /// A label in the body.
    fn here(&self, (span, msg): (Span, String)) -> (ModuleId, Span, String) {
        (self.module, span, msg)
    }

    /// Checks that the promise of the spawn `spawn`, whose context uses the locals `linked` by link, is consumed in
    /// their scope (see the module documentation).
    fn consumed_in_scope(&self, spawn: ExprId, linked: &[Linked]) -> Result<(), Unstructured> {
        let body = self.body;
        let span = body.expr(spawn).span;
        let uses: Vec<String> = linked.iter().map(|l| l.describe(body)).collect();
        let uses = uses.join(", ");
        let p = match self.consumer(spawn) {
            Consumer::Joined => return Ok(()),
            Consumer::Stored(p) => p,
            c => {
                let msg = format!(
                    "the promise of a context that uses {uses} must be stored in a local variable or joined right away"
                );
                let mut labels: Vec<_> = linked.iter().map(|l| self.here(l.label(body))).collect();
                if let Consumer::NotJoinedBy { callee, param } = c {
                    labels.extend(self.not_joined_label(callee, param));
                }
                return Err(Unstructured { span, msg, labels });
            }
        };
        let pname = &body.local(p).name;
        let holder = (body.local(p).span, format!("the promise is stored in `{pname}`, declared here"));
        for l in linked {
            let fits = match (self.tree.scope.get(&p), self.tree.scope.get(&l.local)) {
                (_, None) => true,
                (Some(ps), Some(ls)) => self.tree.within(*ps, *ls),
                (None, Some(_)) => false,
            };
            if !fits {
                let name = &body.local(l.local).name;
                let why = if l.copied_link { "a link its context copies" } else { "which its context uses by link" };
                let msg = format!("the promise `{pname}` may outlive `{name}`, {why}");
                let mut outlived = l.label(body);
                outlived.1 = format!("`{name}` is declared here, in a scope that ends before the one of `{pname}`");
                return Err(Unstructured { span, msg, labels: vec![self.here(holder), self.here(outlived)] });
            }
        }
        for e in uses_of(body, p) {
            let c = self.consumer(e);
            if matches!(c, Consumer::Joined) {
                continue;
            }
            let msg = format!(
                "the promise `{pname}` of a context that uses {uses} can only be joined or cancelled, or passed to a \
                 function that joins it"
            );
            let started = (span, "the context is started here".to_string());
            let mut labels = vec![self.here(started), self.here(holder.clone())];
            if let Consumer::NotJoinedBy { callee, param } = c {
                labels.extend(self.not_joined_label(callee, param));
            }
            return Err(Unstructured { span: body.expr(e).span, msg, labels });
        }
        Ok(())
    }
}
