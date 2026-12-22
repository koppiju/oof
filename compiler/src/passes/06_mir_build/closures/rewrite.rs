//! The rewriting of one body (see [`super`]): bindings of closures to locals are removed, calls of closures become
//! direct calls, calls passing closures call instances, and every other use of a closure is reported.

use std::collections::{HashMap, HashSet};

use super::escapes::{self, Escape, NestedCapture};
use super::{Bound, Cap, MAX_CAPTURES, MAX_DEPTH, Origin, Specializer, Take};
use crate::datastructures::ir::hir::{Block, Body, Expr, ExprId, ExprKind, Lit, LocalId, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::Program;
use crate::utils::items::def_module;

/// Rewrites the body of `def`, in which the locals `bound` (parameters of an instance) are bound to closures.
pub(super) fn rewrite(
    sp: &mut Specializer,
    program: &mut Program,
    typed: &mut Typed,
    def: DefId,
    body: &mut Body,
    bound: HashMap<LocalId, Bound>,
) {
    let module = def_module(program, def);
    let bound = bound.into_iter().map(|(l, b)| (l, (b, 0))).collect();
    let mut r = Rewriter { sp, program, typed, body, module, bound, too_large: HashSet::new(), spawn_depth: 0 };
    let value = r.body.value;
    r.visit_operand(value, Escape::Returned);
}

/// An argument of a call being rewritten.
enum Arg {
    /// an expression that is not a closure
    Expr(ExprId),
    /// a closure
    Closure(Bound),
}

struct Rewriter<'r> {
    sp: &'r mut Specializer,
    program: &'r mut Program,
    typed: &'r mut Typed,
    body: &'r mut Body,
    /// the module of the body
    module: ModuleId,
    /// the locals bound to closures, with the number of `thread::spawn` blocks around their binding
    bound: HashMap<LocalId, (Bound, u32)>,
    /// the locals that would have been bound to closures with too many captures (reported): closures using them are
    /// dropped without another error
    too_large: HashSet<LocalId>,
    /// the number of `thread::spawn` blocks around the expression being rewritten
    spawn_depth: u32,
}

impl Rewriter<'_> {
    /// Rewrites the expression `e`, whose value its parent uses as `escape` says if it is a closure.
    fn visit_operand(&mut self, e: ExprId, escape: Escape) {
        match self.closure_value(e) {
            Some(b) => self.escape(e, &b, escape),
            None => self.visit(e),
        }
    }

    /// Rewrites the expression `e`, which is not a closure.
    fn visit(&mut self, e: ExprId) {
        let kind = self.body.expr(e).kind.clone();
        match kind {
            ExprKind::Block(b) => self.visit_block(e, b),
            ExprKind::CallIndirect { callee, args } => match self.closure_value(callee) {
                Some(b) => self.call_closure(e, b, &args),
                None => {
                    self.visit(callee);
                    args.iter().for_each(|a| self.visit_operand(*a, Escape::UnknownCallee));
                }
            },
            ExprKind::Call { callee, args, .. } => self.call(e, callee, &args),
            ExprKind::Assign { place, value, .. } => {
                self.visit_operand(place, Escape::Linked);
                self.visit_operand(value, Escape::Stored);
            }
            ExprKind::Context { .. } => {
                self.spawn_depth += 1;
                self.visit_children(&kind);
                self.spawn_depth -= 1;
            }
            _ => self.visit_children(&kind),
        }
    }

    /// Rewrites the operands of an expression of kind `kind` that does nothing special with closures.
    fn visit_children(&mut self, kind: &ExprKind) {
        let escape = Escape::of_parent(kind);
        for c in kind.children().0 {
            self.visit_operand(c, escape);
        }
    }

    /// Rewrites the block `e` (`b`): a closure bound to an immutable local binds it, and the declaration is removed.
    fn visit_block(&mut self, e: ExprId, b: Block) {
        let mut stmts = Vec::with_capacity(b.stmts.len());
        for st in b.stmts {
            match &st {
                Stmt::Local { local, init: Some(init) } => match self.closure_value(*init) {
                    Some(c) if !self.body.local(*local).mutable => {
                        self.bound.insert(*local, (c, self.spawn_depth));
                        continue;
                    }
                    Some(c) => self.escape(*init, &c, Escape::MutVariable),
                    // (a closure with too many captures, reported and replaced by an error expression)
                    None if matches!(self.body.expr(*init).kind, ExprKind::Error) => {
                        self.too_large.insert(*local);
                    }
                    None => self.visit(*init),
                },
                Stmt::Local { init: None, .. } => {}
                Stmt::Unpack { value, .. } => self.visit_operand(*value, Escape::Stored),
                Stmt::Expr(x) => self.visit_operand(*x, Escape::Unused),
            }
            stmts.push(st);
        }
        if let Some(t) = b.tail {
            let escape = if e == self.body.value { Escape::Returned } else { Escape::BlockValue };
            self.visit_operand(t, escape);
        }
        self.body.exprs[e.0 as usize].kind = ExprKind::Block(Block { stmts, tail: b.tail });
    }

    /// Rewrites the direct call `e` of `callee` with the arguments `args`.
    fn call(&mut self, e: ExprId, callee: DefId, args: &[ExprId]) {
        let args: Vec<Arg> = args.iter().map(|a| self.arg(*a)).collect();
        if args.iter().any(|a| matches!(a, Arg::Closure(_))) {
            self.emit_call(e, callee, args, false);
        }
    }

    /// Rewrites the call `e` of the closure `b` with the arguments `args`: a direct call of its lifted function with
    /// the arguments and then its captures.
    fn call_closure(&mut self, e: ExprId, b: Bound, args: &[ExprId]) {
        let mut all: Vec<Arg> = args.iter().map(|a| self.arg(*a)).collect();
        for cap in b.caps {
            all.push(match cap {
                Cap::Leaf { local, take } => Arg::Expr(self.take(local, take, e)),
                Cap::Nested(n) => Arg::Closure(n),
            });
        }
        self.emit_call(e, b.func, all, true);
    }

    /// The argument `a` of a call, rewritten unless it is a closure.
    fn arg(&mut self, a: ExprId) -> Arg {
        match self.closure_value(a) {
            Some(b) => Arg::Closure(b),
            None => {
                self.visit(a);
                Arg::Expr(a)
            }
        }
    }

    /// Makes `e` the direct call of `callee` with `args`: of the instance of `callee` for the closures among them,
    /// whose captures are passed at the end. `closure_call`: `callee` is the lifted function of a closure called by
    /// `e`, and the closures among `args` are the ones it captures.
    fn emit_call(&mut self, e: ExprId, callee: DefId, args: Vec<Arg>, closure_call: bool) {
        let mut exprs = Vec::with_capacity(args.len());
        let mut leaves = Vec::new();
        let mut bindings = Vec::new();
        let mut origins = Vec::new();
        for (i, a) in args.into_iter().enumerate() {
            match a {
                Arg::Expr(x) => exprs.push(x),
                Arg::Closure(b) => {
                    if !self.passable(e, callee, &b, closure_call) {
                        return;
                    }
                    exprs.push(self.add(e, ExprKind::Lit(Lit::Unit), self.typed.common.unit));
                    for (local, take) in b.leaves() {
                        leaves.push(self.take(local, take, e));
                    }
                    bindings.push((i, b.shape()));
                    let mut origin = b.origin;
                    origin.passed.push((self.module, self.body.expr(e).span, callee));
                    origins.push(origin);
                }
            }
        }
        let callee = match bindings.is_empty() {
            true => callee,
            false => match self.sp.instance(self.program, self.typed, callee, bindings, origins.clone()) {
                Some(instance) => instance,
                None => return self.too_many_instances(e, callee, &origins[0]),
            },
        };
        exprs.extend(leaves);
        self.body.exprs[e.0 as usize].kind = ExprKind::Call { callee, ty_args: vec![], args: exprs };
    }

    /// Reports (once per program) that the call `e` would need another instance of `callee`, for the closure written
    /// at `origin`, beyond [`MAX_INSTANCES`].
    fn too_many_instances(&mut self, e: ExprId, callee: DefId, origin: &Origin) {
        if std::mem::replace(&mut self.sp.capped, true) {
            return;
        }
        let span = self.body.expr(e).span;
        let d = Escape::TooManyInstances(callee).diag(self.program, self.module, span, origin);
        self.sp.diags.push(d);
    }

    /// Whether the closure `b` can be passed to `callee` by the call `e` (reported if not): `callee` has a body to
    /// specialize, the closure is not nested too deeply and it moves no captured value — unless it is captured by the
    /// closure `e` calls (`closure_call`): that call takes the moved value like a direct call, and the moves in the
    /// instance of `callee` are checked like any moves.
    fn passable(&mut self, e: ExprId, callee: DefId, b: &Bound, closure_call: bool) -> bool {
        let escape = if !self.sp.sources.contains_key(&callee) {
            Escape::External(callee)
        } else if b.moves() && !closure_call {
            Escape::MovingPassed(callee)
        } else if b.shape().depth() > MAX_DEPTH {
            Escape::TooDeep(callee)
        } else {
            return true;
        };
        self.escape(e, b, escape);
        false
    }

    /// A new expression taking the capture `local` as `take` says, for the call `e`.
    fn take(&mut self, local: LocalId, take: Take, e: ExprId) -> ExprId {
        let ty = self.body.local(local).ty;
        let value = self.add(e, ExprKind::Local(local), ty);
        match take {
            Take::Copy | Take::Move => value,
            Take::Link { mutable } => {
                let link = self.typed.types.link(mutable, ty);
                self.add(e, ExprKind::Link { mutable, place: value }, link)
            }
        }
    }

    /// Adds the expression `kind` of type `ty` with the span and origin of the expression `at`.
    fn add(&mut self, at: ExprId, kind: ExprKind, ty: TyId) -> ExprId {
        let Expr { span, origin, .. } = *self.body.expr(at);
        self.body.exprs.push(Expr { kind, ty, span, origin });
        ExprId(self.body.exprs.len() as u32 - 1)
    }

    /// The closure `e` is, if it is one: a closure expression or a local bound to a closure. A local bound outside
    /// of a `thread::spawn` block around `e` is reported (a closure is not sent to another thread) and left alone.
    fn closure_value(&mut self, e: ExprId) -> Option<Bound> {
        let expr = self.body.expr(e);
        let span = expr.span;
        match expr.kind.clone() {
            ExprKind::Closure { func, captures } => {
                if !self.fits(e, &captures) {
                    self.body.exprs[e.0 as usize].kind = ExprKind::Error;
                    return None;
                }
                let caps: Vec<Cap> = captures.iter().map(|c| self.capture(*c)).collect();
                let first = captures.first().expect("a closure captures something");
                let capture = self.capture_label(*first);
                let origin = Origin { module: self.module, span, capture, passed: Vec::new() };
                Some(Bound::new(func, caps, origin))
            }
            ExprKind::Local(l) => {
                let (b, depth) = self.bound.get(&l)?.clone();
                if depth < self.spawn_depth {
                    self.escape(e, &b, Escape::Spawned);
                    return None;
                }
                Some(b)
            }
            _ => None,
        }
    }

    /// Whether the closure `e` with the capture expressions `captures` takes at most [`MAX_CAPTURES`] values, counted
    /// before its captures are collected, so that no larger closure is ever built. Reports it if not, unless it uses a
    /// closure that was too large itself (reported already).
    fn fits(&mut self, e: ExprId, captures: &[ExprId]) -> bool {
        let mut size = 0;
        let mut nested = Vec::new();
        for c in captures {
            let ExprKind::Local(local) = self.body.expr(*c).kind else {
                size += 1;
                continue;
            };
            if self.too_large.contains(&local) {
                return false;
            }
            match self.bound.get(&local) {
                Some((b, _)) => {
                    let name = self.body.local(local).name.clone();
                    nested.push(NestedCapture { name, span: self.body.expr(*c).span, size: b.size });
                    size += b.size;
                }
                None => size += 1,
            }
        }
        if size <= MAX_CAPTURES {
            return true;
        }
        let d = escapes::too_many_captures(self.module, self.body.expr(e).span, size, &nested);
        self.sp.diags.push(d);
        false
    }

    /// The capture whose value a closure expression passes as `e` (see `lambdas::capture_value`).
    fn capture(&mut self, e: ExprId) -> Cap {
        if let Some(b) = self.closure_value(e) {
            return Cap::Nested(b);
        }
        match self.body.expr(e).kind {
            ExprKind::Link { mutable, place } => {
                // a lambda that links to (or assigns) a variable holding a closure: the closure would be reached
                // through the link, which specialization cannot follow
                if let Some(b) = self.closure_value(place) {
                    self.escape(e, &b, Escape::Linked);
                }
                Cap::Leaf { local: self.local_of(place), take: Take::Link { mutable } }
            }
            ExprKind::Local(local) => {
                let copy = self.typed.is_copy_assuming(self.body.local(local).ty, false);
                Cap::Leaf { local, take: if copy { Take::Copy } else { Take::Move } }
            }
            _ => unreachable!("a capture is a local or a link to one"),
        }
    }

    /// The local that the capture expression `e` names.
    fn local_of(&self, e: ExprId) -> LocalId {
        match self.body.expr(e).kind {
            ExprKind::Local(l) => l,
            _ => unreachable!("a capture links to a local"),
        }
    }

    /// The name of the variable the capture expression `e` takes, and the span of the use that captures it.
    fn capture_label(&self, e: ExprId) -> (String, Span) {
        let expr = self.body.expr(e);
        let place = match expr.kind {
            ExprKind::Link { place, .. } => place,
            _ => e,
        };
        (self.body.local(self.local_of(place)).name.clone(), expr.span)
    }

    /// Reports the use `e` of the closure `b` that `escape` describes.
    fn escape(&mut self, e: ExprId, b: &Bound, escape: Escape) {
        let span = self.body.expr(e).span;
        let d = escape.diag(self.program, self.module, span, &b.origin);
        self.sp.diags.push(d);
    }
}
